module

public import ProjectiveTwistorEinsteinGerms.Curvature.SelectedWaveReadouts
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import ProjectiveTwistorEinsteinGerms.Curvature.NativeJetVariation
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualConformalScalarCurvatureComplete
public import ProjectiveTwistorEinsteinGerms.Analysis.CKScalarMajorant
public import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualTTConstraintSeed
public import ProjectiveTwistorEinsteinGerms.Curvature.GaussianCoordinateRicci
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualGaussianConstraintBridge
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinSolder
public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinLorentz
public import Mathlib.Analysis.Calculus.FDeriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Algebra.Star.Prod

/-!
# The actual averaged finite wave map has an invertible real Jacobian

The derivative is obtained from analyticity of the actual nonlinear readout
map and its proved restrictions to every standard real coordinate axis.
The linear inverse is the selected coherent basis in the original literal
record space. No norm is introduced on the original tensor input space.
This is a wave-family result, not a nonlinear Einstein-family realization.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.SelectedWaveJacobian

open Module FixedTangent PlaneWaves Spinor SelectedCoherentBasis SelectedLorentzPrefix
open SelectedWaveFamily SelectedWaveAxes SelectedWaveReadouts ComplexConjugate
open scoped BigOperators

def recordSynthesis (N : ℕ) : Parameters N ≃ₗ[ℝ] Records N :=
  (regroup N).trans (LinearEquiv.piCongrRight (fun r =>
    (SelectedRealParameters.coefficients N r).trans
      ((recordBasis N r).equivFun.symm.restrictScalars ℝ)))

theorem recordBasis_coherent (N : ℕ) (r : Fin (N + 1)) (i : BasisIndex N r) :
    recordBasis N r i = mixedRecordLinearEquiv ℂ (r.val + 4) r.val
      (coherentPlus r.val (point N r i)) := by
  have h := congrArg (mixedRecordLinearEquiv ℂ (r.val + 4) r.val) (basis_eq_coherent N r i)
  rw [complexBasis, Basis.map_apply, LinearEquiv.apply_symm_apply] at h
  exact h

theorem recordSynthesis_original (N : ℕ) (c : Parameters N) (r : Fin (N + 1)) :
    recordSynthesis N c r = mixedRecordLinearEquiv ℂ (r.val + 4) r.val
      (SelectedLorentzPrefix.synthesis N c r).val.1 := by
  change (recordBasis N r).equivFun.symm (SelectedRealParameters.coefficients N r (regroup N c r)) =
    mixedRecordLinearEquiv ℂ (r.val + 4) r.val (SelectedRealParameters.synthesis N r (regroup N c r))
  rw [Basis.equivFun_symm_apply, SelectedRealParameters.synthesis_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, recordBasis_coherent]

theorem recordSynthesis_axis (N : ℕ) (j : RealIndex N) (r : Fin (N + 1))
    (q : Fin (r.val + 5) × Fin (r.val + 1)) :
    recordSynthesis N (axis N j 1) r q =
      (if r.val = j.1.1.val then unitAmplitude j.2 else 0) *
        ((point N j.1.1 j.1.2) ^ q.1.val * (conj (point N j.1.1 j.1.2)) ^ q.2.val) := by
  classical
  change ((recordBasis N r).equivFun.symm
    (SelectedRealParameters.coefficients N r (regroup N (axis N j 1) r))) q = _
  rw [Basis.equivFun_symm_apply]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hc (i : BasisIndex N r) :
      SelectedRealParameters.coefficients N r (regroup N (axis N j 1) r) i =
        if (⟨r, i⟩ : ComplexIndex N) = j.1 then unitAmplitude j.2 else 0 := by
    rw [← coefficient_eq_selected N (axis N j 1) (⟨r, i⟩, 0), coefficient_axis]
    simp
  simp_rw [hc]
  rcases j with ⟨⟨s, i⟩, a⟩
  by_cases h : r = s
  · subst r
    have hs (k : BasisIndex N s) : (⟨s, k⟩ : ComplexIndex N) = ⟨s, i⟩ ↔ k = i := by simp
    simp_rw [hs]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [recordBasis_coherent]
    simp only [coherentPlus, mixedRecord_coherentRealMixed]
  · have hs (k : BasisIndex N r) : (⟨r, k⟩ : ComplexIndex N) ≠ ⟨s, i⟩ := by
      intro he
      exact h (congrArg Sigma.fst he)
    simp only [hs, ite_false, zero_mul, Finset.sum_const_zero]
    have hv : r.val ≠ s.val := fun he => h (Fin.ext he)
    simp [hv]

theorem fderiv_plusRecords_axis (N : ℕ) (j : RealIndex N) :
    fderiv ℝ (plusRecords N) 0 (axis N j 1) = recordSynthesis N (axis N j 1) := by
  funext r q
  have h := (analyticAt_plusRecords N 0 (zero_mem_domain N 0)).differentiableAt.hasFDerivAt
  have hq := (hasFDerivAt_pi'.mp ((hasFDerivAt_pi'.mp h) r)) q
  have hd := hq.comp_hasDerivAt_of_eq 0 (hasDerivAt_axis N j) (axis_zero N j).symm
  have he := hd.unique (hasDerivAt_plusRecords_axis N j r q)
  exact he.trans (recordSynthesis_axis N j r q).symm

theorem fderiv_plusRecords (N : ℕ) :
    fderiv ℝ (plusRecords N) 0 = (recordSynthesis N).toContinuousLinearEquiv.toContinuousLinearMap := by
  classical
  apply ContinuousLinearMap.ext
  intro c
  have he : ∑ j : RealIndex N, c j • axis N j 1 = c := by
    funext k
    simp [axis, Pi.single_apply]
  rw [← he, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, map_smul, fderiv_plusRecords_axis]
  rfl

theorem hasFDerivAt_plusRecords (N : ℕ) :
    HasFDerivAt (plusRecords N)
      (recordSynthesis N).toContinuousLinearEquiv.toContinuousLinearMap 0 := by
  rw [← fderiv_plusRecords]
  exact (analyticAt_plusRecords N 0 (zero_mem_domain N 0)).differentiableAt.hasFDerivAt

theorem bijective_fderiv_plusRecords (N : ℕ) :
    Function.Bijective (fderiv ℝ (plusRecords N) 0) := by
  rw [fderiv_plusRecords]
  exact (recordSynthesis N).bijective

def parameterMap (N : ℕ) (c : Parameters N) : Parameters N :=
  (recordSynthesis N).symm (plusRecords N c)

theorem analyticAt_parameterMap (N : ℕ) (c : Parameters N) (hc : (c, 0) ∈ domain N) :
    AnalyticAt ℝ (parameterMap N) c :=
  ((recordSynthesis N).toContinuousLinearEquiv.symm.analyticAt (plusRecords N c)).comp
    (analyticAt_plusRecords N c hc)

theorem hasFDerivAt_parameterMap (N : ℕ) :
    HasFDerivAt (parameterMap N) (ContinuousLinearMap.id ℝ (Parameters N)) 0 := by
  have h := (recordSynthesis N).toContinuousLinearEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp 0
    (hasFDerivAt_plusRecords N)
  have he : (recordSynthesis N).toContinuousLinearEquiv.symm.toContinuousLinearMap.comp
      (recordSynthesis N).toContinuousLinearEquiv.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (Parameters N) := by
    apply ContinuousLinearMap.ext
    intro c
    exact (recordSynthesis N).symm_apply_apply c
  rw [he] at h
  change HasFDerivAt (parameterMap N) (ContinuousLinearMap.id ℝ (Parameters N)) 0 at h
  exact h

theorem fderiv_parameterMap (N : ℕ) :
    fderiv ℝ (parameterMap N) 0 = ContinuousLinearMap.id ℝ (Parameters N) :=
  (hasFDerivAt_parameterMap N).fderiv

end ProjectiveTwistorEinsteinGerms.SelectedWaveJacobian


namespace ProjectiveTwistorEinsteinGerms.NativeJetVariationGerm

set_option autoImplicit false

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
open JointPartials NativeJetVariation
open scoped BigOperators Topology
open Filter

private theorem coordPartial_congr {f h : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] h) (a : Index) : coordPartial a f x = coordPartial a h x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [shift_zero] using
      (show ContinuousAt (shift x a) (0 : ℂ) from
        (continuous_shift x a).continuousAt).tendsto
  exact (he.comp_tendsto ht).deriv_eq

private theorem regularity_near (g inverse : ℂ → MetricField) (x0 : Point)
    (hW : ∀ v, AnalyticAt ℂ
      (fun z : Joint => weylField (g z.1) (inverse z.1) z.2 v) (0, x0))
    (hΓ : ∀ a b m, AnalyticAt ℂ
      (fun z : Joint => connection (g z.1) (inverse z.1) z.2 a b m) (0, x0)) :
    ∀ᶠ x in 𝓝 x0,
      (∀ v, AnalyticAt ℂ
        (fun z : Joint => weylField (g z.1) (inverse z.1) z.2 v) (0, x)) ∧
      (∀ a b m, AnalyticAt ℂ
        (fun z : Joint => connection (g z.1) (inverse z.1) z.2 a b m) (0, x)) := by
  classical
  have ht : Tendsto (fun x : Point => ((0 : ℂ), x)) (𝓝 x0) (𝓝 ((0 : ℂ), x0)) :=
    (show AnalyticAt ℂ (fun x : Point => ((0 : ℂ), x)) x0 from
      analyticAt_const.prod analyticAt_id).continuousAt.tendsto
  have hWN : ∀ᶠ x in 𝓝 x0, ∀ v, AnalyticAt ℂ
      (fun z : Joint => weylField (g z.1) (inverse z.1) z.2 v) (0, x) :=
    Filter.eventually_all.mpr (fun v => ht.eventually (hW v).eventually_analyticAt)
  have hΓN : ∀ᶠ x in 𝓝 x0, ∀ a b m, AnalyticAt ℂ
      (fun z : Joint => connection (g z.1) (inverse z.1) z.2 a b m) (0, x) :=
    Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (fun b =>
      Filter.eventually_all.mpr (fun m => ht.eventually (hΓ a b m).eventually_analyticAt)))
  exact hWN.and hΓN

/-- Background native jets vanish as germs from the actual Weyl germ alone.
No global field-zero extension or regularity/connection witness is needed. -/
theorem nativeJet_zero_of_weyl_zero_germ (g inverse : MetricField) (x0 : Point)
    (hW0 : ∀ᶠ x in 𝓝 x0, ∀ a b c d,
      WaveMetricGeometry.weyl g inverse x a b c d = 0) (r : ℕ) :
    nativeJet g inverse r =ᶠ[𝓝 x0] (0 : Field r) := by
  induction r with
  | zero =>
      filter_upwards [hW0] with x hx
      funext v
      exact hx _ _ _ _
  | succ r ih =>
      filter_upwards [ih, ih.eventuallyEq_nhds] with x hx hNear
      funext v
      have hScalar : (fun y => nativeJet g inverse r y (tail v)) =ᶠ[𝓝 x]
          (fun _ => (0 : ℂ)) :=
        hNear.mono (fun y hy => congrFun hy (tail v))
      have hD : coordPartial (v (.inl 0))
          (fun y => nativeJet g inverse r y (tail v)) x = 0 := by
        rw [coordPartial_congr hScalar (v (.inl 0))]
        simp only [coordPartial, deriv_const]
      have hAt (w : Slots r → Index) : nativeJet g inverse r x w = 0 :=
        congrFun hx w
      change coordPartial (v (.inl 0)) (fun y => nativeJet g inverse r y (tail v)) x -
        (∑ s : Slots r, ∑ m : Index,
          connection g inverse x (v (.inl 0)) (tail v s) m *
            nativeJet g inverse r x (Function.update (tail v) s m)) = 0
      simp only [hD, hAt, mul_zero, Finset.sum_const_zero, sub_zero]

/-- Germ-local version of NativeJetVariation.deriv_nativeJet_zero.
Only joint seed analyticity and Point-neighbourhood background identities
are inputs. The conclusion retains EVERY ordered derivative/curvature slot. -/
theorem deriv_nativeJet_zero_germ (g inverse : ℂ → MetricField) (x0 : Point)
    (hW : ∀ v, AnalyticAt ℂ
      (fun z : Joint => weylField (g z.1) (inverse z.1) z.2 v) (0, x0))
    (hΓ : ∀ a b m, AnalyticAt ℂ
      (fun z : Joint => connection (g z.1) (inverse z.1) z.2 a b m) (0, x0))
    (hW0 : ∀ᶠ x in 𝓝 x0, ∀ a b c d,
      WaveMetricGeometry.weyl (g 0) (inverse 0) x a b c d = 0)
    (hΓ0 : ∀ᶠ x in 𝓝 x0, ∀ a b m,
      connection (g 0) (inverse 0) x a b m = 0) (r : ℕ) :
    (fun x : Point => fun v : Slots r → Index =>
      deriv (fun t : ℂ => nativeJet (g t) (inverse t) r x v) 0) =ᶠ[𝓝 x0]
      partialJet (fun y w => deriv (fun t : ℂ => weylField (g t) (inverse t) y w) 0) r := by
  have hNear := regularity_near g inverse x0 hW hΓ
  induction r with
  | zero => exact Filter.Eventually.of_forall (fun _ => rfl)
  | succ r ih =>
      have hZero := nativeJet_zero_of_weyl_zero_germ (g 0) (inverse 0) x0 hW0 r
      filter_upwards [hNear, hZero, hΓ0, ih.eventuallyEq_nhds] with x hA hZ hG hIH
      funext v
      calc
        deriv (fun t : ℂ => nativeJet (g t) (inverse t) (r + 1) x v) 0 =
            coordPartial (v (.inl 0))
              (fun y => deriv (fun t : ℂ => nativeJet (g t) (inverse t) r y (tail v)) 0) x := by
          change deriv (fun t : ℂ => step (g t) (inverse t)
            (nativeJet (g t) (inverse t) r) x v) 0 = _
          exact deriv_step_zero g inverse (fun t => nativeJet (g t) (inverse t) r) x
            (analyticAt_nativeJet g inverse hA.1 hA.2 r) hA.2
            (fun w => congrFun hZ w) hG v
        _ = coordPartial (v (.inl 0))
            (fun y => partialJet
              (fun z w => deriv (fun t : ℂ => weylField (g t) (inverse t) z w) 0)
              r y (tail v)) x := by
          apply coordPartial_congr (a := v (.inl 0))
          exact hIH.mono (fun y hy => congrFun hy (tail v))
        _ = partialJet
            (fun y w => deriv (fun t : ℂ => weylField (g t) (inverse t) y w) 0)
            (r + 1) x v := rfl

/-- The original point-value formula, with the same nativeJet/partialJet,
under genuinely local hypotheses. Set x0=0 for the selected-family caller. -/
theorem deriv_nativeJet_zero_at_of_germ (g inverse : ℂ → MetricField) (x0 : Point)
    (hW : ∀ v, AnalyticAt ℂ
      (fun z : Joint => weylField (g z.1) (inverse z.1) z.2 v) (0, x0))
    (hΓ : ∀ a b m, AnalyticAt ℂ
      (fun z : Joint => connection (g z.1) (inverse z.1) z.2 a b m) (0, x0))
    (hW0 : ∀ᶠ x in 𝓝 x0, ∀ a b c d,
      WaveMetricGeometry.weyl (g 0) (inverse 0) x a b c d = 0)
    (hΓ0 : ∀ᶠ x in 𝓝 x0, ∀ a b m,
      connection (g 0) (inverse 0) x a b m = 0)
    (r : ℕ) (v : Slots r → Index) :
    deriv (fun t : ℂ => nativeJet (g t) (inverse t) r x0 v) 0 =
      partialJet (fun y w => deriv (fun t : ℂ => weylField (g t) (inverse t) y w) 0)
        r x0 v := by
  have h := deriv_nativeJet_zero_germ g inverse x0 hW hΓ hW0 hΓ0 r
  exact congrFun h.eq_of_nhds v

end ProjectiveTwistorEinsteinGerms.NativeJetVariationGerm


namespace ProjectiveTwistorEinsteinGerms.ActualSelectedInitialDataAmplitudeVariation

set_option autoImplicit false

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianSpatialEvolution
open ActualConstraintPrincipal ActualConstraintJets ActualScalarConstraintNormal
open ActualConstraintFirstOrderIntegrability ActualGaussianHolonomicity
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private abbrev Param (N : Nat) := ActualFiniteWaveConstraintData.FiniteParameters N × ℂ

/-- Literally the G0 in SelectedContract, with the SAME chosen VC. -/
def initialMetric (N : Nat)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : ActualGaussianFiniteCKAdapter.Parameter
      (ActualFiniteWaveConstraintData.parameterCount N)) (x : Point) (i j : SpatialIndex) : ℂ :=
  let UC := ActualConstraintJointLambdaSolution.jointState
    (ActualFiniteWaveConstraintData.parameterCount N) 0 0 VC
  recoveredPhi UC p x ^ 4 * ActualFiniteWaveConstraintData.Mbar N p.1 x i j

/-- Literally the K0 in SelectedContract; this is initial data, not a new
definition of the actual extrinsic tensor of the evolved metric. -/
def initialExtrinsic (N : Nat)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : ActualGaussianFiniteCKAdapter.Parameter
      (ActualFiniteWaveConstraintData.parameterCount N)) (x : Point) (i j : SpatialIndex) : ℂ :=
  let UC := ActualConstraintJointLambdaSolution.jointState
    (ActualFiniteWaveConstraintData.parameterCount N) 0 0 VC
  (recoveredPhi UC p x ^ 2)⁻¹ *
    (ActualFiniteWaveConstraintData.selectedSigma N p.1 x i j +
      conformalKilling (ActualFiniteWaveConstraintData.Mbar N p.1)
        (recoveredX UC p) x i j)

private def amplitudeCLM (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    ℂ →L[ℂ] ActualFiniteWaveConstraintData.FiniteParameters N :=
  ContinuousLinearMap.pi (fun j => w j • ContinuousLinearMap.id ℂ ℂ)

private theorem amplitude_apply (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (s : ℂ) :
    amplitudeCLM N w s = s • w := by
  funext j
  simp [amplitudeCLM, smul_eq_mul, mul_comm]

private def selectedCLM (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    CoefficientBase ℂ →L[ℂ] CoefficientBase (Param N) :=
  (((amplitudeCLM N w).comp (ContinuousLinearMap.fst ℂ ℂ Point)).prod
    (0 : CoefficientBase ℂ →L[ℂ] ℂ)).prod (ContinuousLinearMap.snd ℂ ℂ Point)

private theorem selected_apply (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (v : CoefficientBase ℂ) :
    selectedCLM N w v = ((v.1 • w, 0), v.2) := by
  change ((amplitudeCLM N w v.1, (0 : ℂ)), v.2) = _
  rw [amplitude_apply]

private theorem amplitude_line (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (s : ℂ) :
    ActualFiniteWaveConstraintData.amplitudeIsometry N (s • w) =
      ActualTTConstraintSeed.amplitudeLine N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N w) s := by
  rw [map_smul]
  rfl

private def gammaLine (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    ℂ → SpatialField := fun s => ActualFiniteWaveConstraintData.Mbar N (s • w)

private theorem gamma_analytic (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (x : Point) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase ℂ => gammaLine N w v.1 v.2 i j) (0, x) := by
  simpa only [gammaLine, ActualFiniteWaveConstraintData.Mbar, amplitude_line] using
    TTScalarCurvatureVariation.analyticAt_line_metric N
      (ActualFiniteWaveConstraintData.amplitudeIsometry N w) (0, x) i j

private theorem seed_derivatives (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (x : Point) (i j : SpatialIndex) :
    HasDerivAt (fun s : ℂ => ActualFiniteWaveConstraintData.Mbar N (s • w) x i j)
      (ActualTTConstraintSeed.aVariation N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x i j) 0 ∧
    HasDerivAt (fun s : ℂ => ActualFiniteWaveConstraintData.selectedSigma N (s • w) x i j)
      (ActualTTConstraintSeed.bVariation N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x i j) 0 := by
  constructor
  · simpa only [ActualFiniteWaveConstraintData.Mbar, amplitude_line] using
      ActualTTConstraintSeed.barGamma_hasDerivAt_line N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x i j
  · simpa only [ActualFiniteWaveConstraintData.selectedSigma, amplitude_line] using
      ActualTTConstraintSeed.Sigma_hasDerivAt_line N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x i j

/-- A plane germ is differentiated only along an actual plane-preserving
spatial line. There is no ambient Gaussian-time differentiation here. -/
private theorem slice_partial_const {f : Point → ℂ} {y : SpatialPoint} {c : ℂ}
    (h : (fun z => f (slicePoint 0 z)) =ᶠ[𝓝 y] (fun _ => c)) (a : SpatialIndex) :
    spatialPartial a f (slicePoint 0 y) = 0 := by
  let L : ℂ → SpatialPoint := fun t j => y j + if j = a then t else 0
  have hL : Tendsto L (𝓝 (0 : ℂ)) (𝓝 y) := by
    have hCont : Continuous L := by
      apply continuous_pi
      intro j
      by_cases hj : j = a
      · have hc : Continuous (fun t : ℂ => y j + t) := continuous_const.add continuous_id
        simpa only [L, hj, ite_true] using hc
      · have hc : Continuous (fun _t : ℂ => y j) := continuous_const
        simpa only [L, ite_eq_right hj, add_zero] using hc
    have hz : L 0 = y := by funext j; simp [L]
    simpa only [hz] using (hCont.continuousAt (x := (0 : ℂ))).tendsto
  have hLine := h.comp_tendsto hL
  have he : (fun t : ℂ => f (shift (slicePoint 0 y) (chartIndex a.succ) t)) =ᶠ[𝓝 0]
      (fun _ => c) := by
    filter_upwards [hLine] with t ht
    change f (slicePoint 0 (L t)) = c at ht
    simpa only [L, slicePoint_spatial_shift] using ht
  exact he.deriv_eq.trans (deriv_const 0 c)

/-- The missing derivative-of-spatial-derivative step is proved from the
actual joint analytic function and an actual variation germ on the slice. -/
private theorem mixed_spatial_variation_zero {F : CoefficientBase ℂ → ℂ}
    {y : SpatialPoint} (hF : AnalyticAt ℂ F (0, slicePoint 0 y))
    (hV : (fun z : SpatialPoint => deriv (fun s : ℂ => F (s, slicePoint 0 z)) 0)
      =ᶠ[𝓝 y] (fun _ => (0 : ℂ))) (a : SpatialIndex) :
    HasDerivAt (fun s : ℂ => spatialPartial a (fun x => F (s, x)) (slicePoint 0 y)) 0 0 := by
  have hA : AnalyticAt ℂ
      (fun s : ℂ => spatialPartial a (fun x => F (s, x)) (slicePoint 0 y)) 0 :=
    (analyticAt_joint_spatialPartial hF a).comp
      (f := fun s : ℂ => (s, slicePoint 0 y)) (analyticAt_id.prod analyticAt_const)
  have hcomm :
      deriv (fun s : ℂ => spatialPartial a (fun x => F (s, x)) (slicePoint 0 y)) 0 =
        spatialPartial a (fun x => deriv (fun s : ℂ => F (s, x)) 0) (slicePoint 0 y) := by
    simpa only [OrderedWaveJets.orderedPartial, spatialPartial, chartPartial] using
      JointPartials.deriv_orderedPartial [chartIndex a.succ] hF
  apply hA.differentiableAt.hasDerivAt.congr_deriv
  rw [hcomm]
  exact slice_partial_const hV a

/-- Both product-rule terms are retained. Coefficient variations are NOT
assumed zero; they multiply the actual zero background X or spatial jet. -/
private theorem killing_variation_zero (gamma : ℂ → SpatialField)
    (X : ℂ → VectorField) (y : SpatialPoint)
    (hgamma : ∀ i j, AnalyticAt ℂ
      (fun v : CoefficientBase ℂ => gamma v.1 v.2 i j) (0, slicePoint 0 y))
    (hdet : (gamma 0 (slicePoint 0 y)).det ≠ 0)
    (hX : ∀ k, AnalyticAt ℂ
      (fun v : CoefficientBase ℂ => X v.1 v.2 k) (0, slicePoint 0 y))
    (hB : (fun z : SpatialPoint => X 0 (slicePoint 0 z)) =ᶠ[𝓝 y]
      (fun _ => (0 : SpatialVector)))
    (hV : (fun z : SpatialPoint =>
      (fun k : SpatialIndex => deriv (fun s : ℂ => X s (slicePoint 0 z) k) 0))
        =ᶠ[𝓝 y] (fun _ => (0 : SpatialVector))) (i j : SpatialIndex) :
    HasDerivAt (fun s : ℂ => conformalKilling (gamma s) (X s) (slicePoint 0 y) i j) 0 0 := by
  let x := slicePoint 0 y
  have hXValue (k : SpatialIndex) : X 0 x k = 0 :=
    congrFun hB.eq_of_nhds k
  have hDXValue (a k : SpatialIndex) : spatialPartial a (fun z => X 0 z k) x = 0 :=
    slice_partial_const (hB.mono (fun z hz => congrFun hz k)) a
  have hDX (k : SpatialIndex) : HasDerivAt (fun s : ℂ => X s x k) 0 0 := by
    have hA : AnalyticAt ℂ (fun s : ℂ => X s x k) 0 :=
      (hX k).comp (f := fun s : ℂ => (s, x)) (analyticAt_id.prod analyticAt_const)
    exact hA.differentiableAt.hasDerivAt.congr_deriv
      (congrFun hV.eq_of_nhds k)
  have hDDX (a k : SpatialIndex) :
      HasDerivAt (fun s : ℂ => spatialPartial a (fun z => X s z k) x) 0 0 :=
    mixed_spatial_variation_zero (hX k)
      (hV.mono (fun z hz => congrFun hz k)) a
  have hT : Tendsto (fun s : ℂ => (s, x)) (𝓝 0) (𝓝 (0, x)) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hGN : ∀ᶠ s : ℂ in 𝓝 0, ∀ a b,
      AnalyticAt ℂ (fun v : CoefficientBase ℂ => gamma v.1 v.2 a b) (s, x) :=
    Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr
      (fun b => hT.eventually (hgamma a b).eventually_analyticAt))
  have hXN : ∀ᶠ s : ℂ in 𝓝 0, ∀ k,
      AnalyticAt ℂ (fun v : CoefficientBase ℂ => X v.1 v.2 k) (s, x) :=
    Filter.eventually_all.mpr (fun k => hT.eventually (hX k).eventually_analyticAt)
  have hFormula :
      (fun s : ℂ => conformalKilling (gamma s) (X s) x i j) =ᶠ[𝓝 0]
      (fun s : ℂ => (∑ k : SpatialIndex, L0 (gamma s) x i j k * X s x k) +
        ∑ a : SpatialIndex, ∑ k : SpatialIndex,
          (L1 (gamma s) x i j a k * spatialPartial a (fun z => X s z k) x)) := by
    filter_upwards [hGN, hXN] with s hgs hxs
    exact conformalKilling_eq_coefficients (gamma s) (X s) x
      (fun a b => (hgs a b).comp (analyticAt_const.prod analyticAt_id))
      (fun k => (hxs k).comp (analyticAt_const.prod analyticAt_id)) i j
  have hTerm0 (k : SpatialIndex) :
      HasDerivAt (fun s : ℂ => L0 (gamma s) x i j k * X s x k) 0 0 := by
    have hA : AnalyticAt ℂ (fun s : ℂ => L0 (gamma s) x i j k) 0 :=
      (analyticAt_joint_L0 gamma hgamma hdet i j k).comp
        (f := fun s : ℂ => (s, x)) (analyticAt_id.prod analyticAt_const)
    simpa only [hXValue k, mul_zero, zero_mul, add_zero] using
      hA.differentiableAt.hasDerivAt.fun_mul (hDX k)
  have hTerm1 (a k : SpatialIndex) :
      HasDerivAt (fun s : ℂ => L1 (gamma s) x i j a k *
        spatialPartial a (fun z => X s z k) x) 0 0 := by
    have hA : AnalyticAt ℂ (fun s : ℂ => L1 (gamma s) x i j a k) 0 :=
      (analyticAt_joint_L1 gamma hgamma i j a k).comp
        (f := fun s : ℂ => (s, x)) (analyticAt_id.prod analyticAt_const)
    simpa only [hDXValue a k, mul_zero, zero_mul, add_zero] using
      hA.differentiableAt.hasDerivAt.fun_mul (hDDX a k)
  have hSum0 : HasDerivAt
      (fun s : ℂ => ∑ k : SpatialIndex, L0 (gamma s) x i j k * X s x k) 0 0 := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hTerm0 k)
  have hInner (a : SpatialIndex) : HasDerivAt
      (fun s : ℂ => ∑ k : SpatialIndex,
        L1 (gamma s) x i j a k * spatialPartial a (fun z => X s z k) x) 0 0 := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hTerm1 a k)
  have hSum1 : HasDerivAt
      (fun s : ℂ => ∑ a : SpatialIndex, ∑ k : SpatialIndex,
        L1 (gamma s) x i j a k * spatialPartial a (fun z => X s z k) x) 0 0 := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hInner a)
  have hSum := hSum0.fun_add hSum1
  simpa only [add_zero] using hSum.congr_of_eventuallyEq hFormula

/-- Differentiate the analytic scalar inverse by the unit identity and
the product rule,using the existing analytic inverse API. -/
private theorem inverse_derivative_zero {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hd : HasDerivAt f 0 0) (h0 : f 0 ≠ 0) :
    HasDerivAt (fun s : ℂ => (f s)⁻¹) 0 0 := by
  have hi := (hf.fun_inv h0).differentiableAt.hasDerivAt
  have hn : ∀ᶠ s in 𝓝 (0 : ℂ), f s ≠ 0 :=
    hf.continuousAt.tendsto.eventually (eventually_ne_nhds h0)
  have he : (fun s : ℂ => (f s)⁻¹ * f s) =ᶠ[𝓝 0] (fun _ => (1 : ℂ)) := by
    filter_upwards [hn] with s hs
    exact inv_mul_cancel₀ hs
  have hz : HasDerivAt (fun s : ℂ => (f s)⁻¹ * f s) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (1 : ℂ)).congr_of_eventuallyEq he
  have hmul : deriv (fun s : ℂ => (f s)⁻¹) 0 * f 0 = 0 := by
    simpa only [mul_zero, add_zero] using (hi.fun_mul hd).unique hz
  exact hi.congr_deriv ((mul_eq_zero.mp hmul).resolve_right h0)

/-- For ANY SAME selected VC/VG contract,the actual G0/K0 have the original
selected auxiliary TT amplitude derivatives. Each fixed w has a spatial
germ on the Gaussian time0 plane;Lambda is held exactly zero. -/
theorem same_selected_initial_data_variation (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → ActualGaussianFiniteCKAdapter.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    ∀ᶠ y : SpatialPoint in 𝓝 0,
      (∀ i j : SpatialIndex,
        HasDerivAt (fun s : ℂ => initialMetric N VC (s • w, 0) (slicePoint 0 y) i j)
          (ActualTTConstraintSeed.aVariation N
            (ActualFiniteWaveConstraintData.amplitudeIsometry N w) (slicePoint 0 y) i j) 0) ∧
      (∀ i j : SpatialIndex,
        HasDerivAt (fun s : ℂ => initialExtrinsic N VC (s • w, 0) (slicePoint 0 y) i j)
          (ActualTTConstraintSeed.bVariation N
            (ActualFiniteWaveConstraintData.amplitudeIsometry N w) (slicePoint 0 y) i j) 0) := by
  let UC := ActualConstraintJointLambdaSolution.jointState
    (ActualFiniteWaveConstraintData.parameterCount N) 0 0 VC
  let X := recoveredX UC
  let phi := recoveredPhi UC
  let c : CoefficientBase (Param N) := ((0, 0), 0)
  have hContract0 := hContract
  obtain ⟨_hUC, hX, hp, _hFlow, _hData, _hRows, _hSpatial, _hGPlane, _hCPlane⟩ := hContract0
  have hZero := ActualGaussianSelectedZeroAmplitudeConstraint.zero_slice_of_same_selected_contract
    N rB VC r VG hr hContract
  have hB : (fun y : SpatialPoint => (X (0, 0) (slicePoint 0 y),
      phi (0, 0) (slicePoint 0 y))) =ᶠ[𝓝 0]
        (fun _ => ((0 : SpatialVector), (1 : ℂ))) := hZero.1
  have hV : (fun y : SpatialPoint =>
      ((fun k : SpatialIndex => deriv (fun s : ℂ => X (s • w, 0) (slicePoint 0 y) k) 0),
        deriv (fun s : ℂ => phi (s • w, 0) (slicePoint 0 y)) 0)) =ᶠ[𝓝 0]
        (fun _ => ((0 : SpatialVector), (0 : ℂ))) :=
    ActualSelectedConstraintAmplitudeVariation.same_selected_constraint_variation_zero
      N rB VC r VG hr hContract w
  obtain ⟨epsilon, hepsilon, _hle, hDomain⟩ := hZero.2
  have hDN : ∀ᶠ y : SpatialPoint in 𝓝 0,
      ((0, 0), slicePoint 0 y) ∈ Metric.ball c r :=
    Filter.Eventually.mono (Metric.ball_mem_nhds (0 : SpatialPoint) hepsilon)
      (fun y hy => (hDomain y hy).1)
  filter_upwards [hB.eventuallyEq_nhds, hV.eventuallyEq_nhds, hDN] with y hb hv hy
  let x := slicePoint 0 y
  have hpx : phi (0, 0) x = 1 := congrArg Prod.snd hb.eq_of_nhds
  have hXLine (k : SpatialIndex) : AnalyticAt ℂ
      (fun v : CoefficientBase ℂ => X (v.1 • w, 0) v.2 k) (0, x) := by
    have hA : AnalyticAt ℂ
        (fun v : CoefficientBase (Param N) => X v.1 v.2 k) ((0, 0), x) :=
      ((ContinuousLinearMap.proj k : SpatialVector →L[ℂ] ℂ).analyticAt _).comp
        (f := fun v : CoefficientBase (Param N) => X v.1 v.2) (hX _ hy)
    have he : selectedCLM N w (0, x) = ((0, 0), x) := by
      simp only [selected_apply, zero_smul]
    simpa only [Function.comp_def, selected_apply] using
      hA.comp_of_eq ((selectedCLM N w).analyticAt (0, x)) he
  have hpLine : AnalyticAt ℂ
      (fun v : CoefficientBase ℂ => phi (v.1 • w, 0) v.2) (0, x) := by
    have he : selectedCLM N w (0, x) = ((0, 0), x) := by
      simp only [selected_apply, zero_smul]
    simpa only [Function.comp_def, selected_apply] using
      (hp _ hy).comp_of_eq ((selectedCLM N w).analyticAt (0, x)) he
  have hp0 : HasDerivAt (fun s : ℂ => phi (s • w, 0) x) 0 0 := by
    have hA : AnalyticAt ℂ (fun s : ℂ => phi (s • w, 0) x) 0 :=
      hpLine.comp (f := fun s : ℂ => (s, x)) (analyticAt_id.prod analyticAt_const)
    exact hA.differentiableAt.hasDerivAt.congr_deriv
      (congrArg Prod.snd hv.eq_of_nhds)
  have hdet : (gammaLine N w 0 x).det ≠ 0 := by
    simp [gammaLine, ActualFiniteWaveConstraintData.Mbar,
      ActualTTConstraintSeed.barGamma_zero]
  have hL (i j : SpatialIndex) : HasDerivAt
      (fun s : ℂ => conformalKilling (ActualFiniteWaveConstraintData.Mbar N (s • w))
        (X (s • w, 0)) x i j) 0 0 := by
    apply killing_variation_zero (gammaLine N w) (fun s => X (s • w, 0)) y
      (gamma_analytic N w x) hdet hXLine
    · filter_upwards [hb] with z hz
      simpa only [zero_smul] using congrArg Prod.fst hz
    · exact hv.mono (fun z hz => congrArg Prod.fst hz)
  constructor
  · intro i j
    change HasDerivAt (fun s : ℂ => phi (s • w, 0) x ^ 4 *
      ActualFiniteWaveConstraintData.Mbar N (s • w) x i j)
        (ActualTTConstraintSeed.aVariation N
          (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x i j) 0
    have hPow : HasDerivAt (fun s : ℂ => phi (s • w, 0) x ^ 4) 0 0 := by
      have h2 : HasDerivAt (fun s : ℂ => phi (s • w, 0) x ^ 2) 0 0 := by
        simpa only [pow_two, zero_mul, mul_zero, add_zero] using hp0.fun_mul hp0
      simpa only [← pow_add, zero_mul, mul_zero, add_zero] using h2.fun_mul h2
    have hG := hPow.fun_mul (seed_derivatives N w x i j).1
    simpa only [zero_smul, hpx, one_pow, zero_mul, one_mul, zero_add] using hG
  · intro i j
    change HasDerivAt (fun s : ℂ => (phi (s • w, 0) x ^ 2)⁻¹ *
      (ActualFiniteWaveConstraintData.selectedSigma N (s • w) x i j +
        conformalKilling (ActualFiniteWaveConstraintData.Mbar N (s • w))
          (X (s • w, 0)) x i j))
        (ActualTTConstraintSeed.bVariation N
          (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x i j) 0
    have hPow : HasDerivAt (fun s : ℂ => phi (s • w, 0) x ^ 2) 0 0 := by
      simpa only [pow_two, zero_mul, mul_zero, add_zero] using hp0.fun_mul hp0
    have hUnit : phi ((0 : ℂ) • w, 0) x ^ 2 ≠ 0 := by
      simpa only [zero_smul, hpx, one_pow] using (one_ne_zero : (1 : ℂ) ≠ 0)
    have hInv : HasDerivAt (fun s : ℂ => (phi (s • w, 0) x ^ 2)⁻¹) 0 0 := by
      have hpA : AnalyticAt ℂ (fun s : ℂ => phi (s • w, 0) x ^ 2) 0 :=
        (hpLine.comp (f := fun s : ℂ => (s, x))
          (analyticAt_id.prod analyticAt_const)).fun_pow 2
      exact inverse_derivative_zero hpA hPow hUnit
    have hK := hInv.fun_mul ((seed_derivatives N w x i j).2.fun_add (hL i j))
    simpa only [zero_smul, hpx,
      one_pow, inv_one, zero_mul, one_mul, zero_add, add_zero] using hK

end ProjectiveTwistorEinsteinGerms.ActualSelectedInitialDataAmplitudeVariation


namespace ProjectiveTwistorEinsteinGerms.CKParameterFirstVariation

set_option autoImplicit false

open CKMajorizedSeriesAnalyticReconstruction CKActualQuasilinearPDEGerm
open ActualQuasilinearInitialProfile DirectionalDerivatives
open scoped BigOperators Topology
open Filter

abbrev FullPoint (d : Nat) := ActualQuasilinearInitialProfile.Point 1 d
abbrev SmallPoint (d : Nat) := ActualQuasilinearInitialProfile.Point 0 d
abbrev FullSource (d m : Nat) := ActualQuasilinearInitialProfile.Source 1 d m
abbrev SmallSource (d m : Nat) := ActualQuasilinearInitialProfile.Source 0 d m

variable {d m : Nat}

def parameterDirection : FullPoint d :=
  Pi.single ((jointIndexEquiv 1 d).symm (some (.inl (0 : Fin 1)))) (1 : ℂ)

def embed : SmallPoint d →L[ℂ] FullPoint d :=
  ContinuousLinearMap.pi (fun j => match jointIndexEquiv 1 d j with
    | none => ContinuousLinearMap.proj (normalIndex 0 d)
    | some (.inl _) => 0
    | some (.inr a) => ContinuousLinearMap.proj (tangentIndex 0 d a))

/-- Original source with amplitude=0 and correction state=0. -/
def baseSourceCLM : SmallPoint d →L[ℂ] FullSource d m :=
  ContinuousLinearMap.pi (fun k => match k with
    | .inl none => ContinuousLinearMap.proj (normalIndex 0 d)
    | .inl (some (.inl _)) => 0
    | .inl (some (.inr a)) => ContinuousLinearMap.proj (tangentIndex 0 d a)
    | .inr _ => 0)

def variation (U : Fin m → FullPoint d → ℂ) (i : Fin m) (y : SmallPoint d) : ℂ :=
  directional parameterDirection (U i) (embed y)

def linearizedF0 (F0 : Fin m → FullSource d m → ℂ) (i : Fin m) (s : SmallSource d m) : ℂ :=
  ∑ j : Fin m, fderiv ℂ (F0 i)
    (baseSourceCLM (domainProjection 0 d m s)) (Pi.single (.inr j) (1 : ℂ)) * s (.inr j)

def linearizedA
    (A : Fin m → Fin m → Fin d → FullSource d m → ℂ)
    (i j : Fin m) (a : Fin d) (s : SmallSource d m) : ℂ :=
  A i j a (baseSourceCLM (domainProjection 0 d m s))

private theorem embed_normal (y : SmallPoint d) :
    embed y (normalIndex 1 d) = y (normalIndex 0 d) := by
  simp [embed, normalIndex]

private theorem embed_normal_direction :
    embed (Pi.single (normalIndex 0 d) (1 : ℂ)) =
      Pi.single (normalIndex 1 d) (1 : ℂ) := by
  classical
  funext k
  obtain ⟨c, rfl⟩ := (jointIndexEquiv 1 d).symm.surjective k
  cases c with
  | none => simp [embed, normalIndex]
  | some c => cases c with
    | inl b => simp [embed, normalIndex, (jointIndexEquiv 1 d).symm.injective.eq_iff]
    | inr a => simp [embed, normalIndex, tangentIndex,
        (jointIndexEquiv 0 d).symm.injective.eq_iff,
        (jointIndexEquiv 1 d).symm.injective.eq_iff]

private theorem embed_tangent_direction (a : Fin d) :
    embed (Pi.single (tangentIndex 0 d a) (1 : ℂ)) =
      Pi.single (tangentIndex 1 d a) (1 : ℂ) := by
  classical
  funext k
  obtain ⟨c, rfl⟩ := (jointIndexEquiv 1 d).symm.surjective k
  cases c with
  | none => simp [embed, normalIndex, tangentIndex,
      (jointIndexEquiv 0 d).symm.injective.eq_iff]
  | some c => cases c with
    | inl b => simp [embed, tangentIndex, (jointIndexEquiv 1 d).symm.injective.eq_iff]
    | inr b => simp [embed, tangentIndex, Pi.single_apply,
        (jointIndexEquiv 0 d).symm.injective.eq_iff,
        (jointIndexEquiv 1 d).symm.injective.eq_iff]

private theorem parameter_normal_zero : parameterDirection (normalIndex 1 d) = 0 := by
  simp [parameterDirection, normalIndex, (jointIndexEquiv 1 d).symm.injective.eq_iff]

private theorem source_background (U : Fin m → FullPoint d → ℂ) (y : SmallPoint d)
    (hU0 : ∀ i, U i (embed y) = 0) :
    sourceTuple 1 d m U (embed y) = baseSourceCLM y := by
  funext k
  cases k with
  | inl c => cases c with
    | none => simp [sourceTuple, embed, baseSourceCLM, normalIndex]
    | some c => cases c with
      | inl b => simp [sourceTuple, embed, baseSourceCLM]
      | inr a => simp [sourceTuple, embed, baseSourceCLM, tangentIndex]
  | inr i => exact hU0 i

private theorem domainProjection_tuple (V : Fin m → SmallPoint d → ℂ) (y : SmallPoint d) :
    domainProjection 0 d m (sourceTuple 0 d m V y) = y := by
  funext k
  simp [domainProjection, sourceTuple]

private def line (y : SmallPoint d) (t : ℂ) : FullPoint d := embed y + t • parameterDirection

private theorem line_zero (y : SmallPoint d) : line y 0 = embed y := by
  simp only [line, zero_smul, add_zero]

private theorem line_derivative (y : SmallPoint d) : HasDerivAt (line y) parameterDirection 0 :=
  hasDerivAt_affine_line (embed y) parameterDirection

private def sourceLineVector (v : Fin m → ℂ) : FullSource d m
  | .inl none => 0
  | .inl (some (.inl _)) => 1
  | .inl (some (.inr _)) => 0
  | .inr i => v i

private theorem parameter_source_component (v : Fin m → ℂ)
    (c : Option (Fin 1 ⊕ Fin d)) :
    parameterDirection ((jointIndexEquiv 1 d).symm c) = sourceLineVector v (.inl c) := by
  classical
  cases c with
  | none => simp [parameterDirection, sourceLineVector,
      (jointIndexEquiv 1 d).symm.injective.eq_iff]
  | some c => cases c with
    | inl b =>
      have hb : b = (0 : Fin 1) := Subsingleton.elim _ _
      subst b
      simp [parameterDirection, sourceLineVector]
    | inr a => simp [parameterDirection, sourceLineVector,
        (jointIndexEquiv 1 d).symm.injective.eq_iff]

private theorem sourceLineVector_eq (v : Fin m → ℂ) :
    sourceLineVector (d := d) v =
      Pi.single (.inl (some (.inl (0 : Fin 1)))) (1 : ℂ) +
        ∑ j : Fin m, v j • Pi.single (.inr j) (1 : ℂ) := by
  classical
  funext k
  cases k with
  | inl c => cases c with
    | none => simp [sourceLineVector]
    | some c => cases c with
      | inl b =>
        have hb : b = (0 : Fin 1) := Subsingleton.elim _ _
        subst b
        simp [sourceLineVector]
      | inr a => simp [sourceLineVector]
  | inr i => simp [sourceLineVector, Pi.single_apply, smul_eq_mul, eq_comm]

private theorem source_line_derivative (U : Fin m → FullPoint d → ℂ) (y : SmallPoint d)
    (hU : ∀ i, AnalyticAt ℂ (U i) (embed y)) :
    HasDerivAt (fun t : ℂ => sourceTuple 1 d m U (line y t))
      (sourceLineVector (fun i => variation U i y)) 0 := by
  change HasFDerivAt (fun t : ℂ => sourceTuple 1 d m U (line y t))
    (ContinuousLinearMap.toSpanSingleton ℂ (sourceLineVector (fun i => variation U i y))) 0
  apply hasFDerivAt_pi'.mpr
  intro k
  change HasDerivAt (fun t : ℂ => sourceTuple 1 d m U (line y t) k)
    (sourceLineVector (fun i => variation U i y) k) 0
  cases k with
  | inl c =>
    have h := (ContinuousLinearMap.proj ((jointIndexEquiv 1 d).symm c) :
        FullPoint d →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt 0 (line_derivative y)
    have he := parameter_source_component (d := d) (m := m)
      (fun i : Fin m => variation U i y) c
    simpa only [Function.comp_def, sourceTuple, ContinuousLinearMap.proj_apply, he] using h
  | inr i =>
    have h := (hU i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (line_derivative y) (line_zero y).symm
    simpa only [Function.comp_def, sourceTuple, sourceLineVector, variation, directional] using h

private theorem variation_derivative (U : Fin m → FullPoint d → ℂ) (y : SmallPoint d)
    (i : Fin m) (hU : AnalyticAt ℂ (U i) (embed y)) (e : SmallPoint d) :
    fderiv ℂ (variation U i) y e =
      directional (embed e) (directional parameterDirection (U i)) (embed y) := by
  have h := (analyticAt_directional hU parameterDirection).differentiableAt.hasFDerivAt.comp
    y embed.hasFDerivAt
  exact congrArg (fun D : SmallPoint d →L[ℂ] ℂ => D e) h.fderiv

private theorem mixed_line_derivative (U : Fin m → FullPoint d → ℂ) (y : SmallPoint d)
    (i : Fin m) (hU : AnalyticAt ℂ (U i) (embed y)) (e : SmallPoint d) :
    HasDerivAt (fun t : ℂ => directional (embed e) (U i) (line y t))
      (fderiv ℂ (variation U i) y e) 0 := by
  have h := (analyticAt_directional hU (embed e)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_derivative y) (line_zero y).symm
  apply h.congr_deriv
  change directional parameterDirection (directional (embed e) (U i)) (embed y) = _
  rw [directional_commute hU parameterDirection (embed e)]
  exact (variation_derivative U y i hU e).symm

private theorem background_direction_zero (f : FullPoint d → ℂ) (y : SmallPoint d)
    (hf : AnalyticAt ℂ f (embed y))
    (h0 : (fun z : SmallPoint d => f (embed z)) =ᶠ[𝓝 y] (fun _ => (0 : ℂ)))
    (e : SmallPoint d) : directional (embed e) f (embed y) = 0 := by
  have hc : HasFDerivAt (fun z : SmallPoint d => f (embed z))
      ((fderiv ℂ f (embed y)).comp embed) y :=
    hf.differentiableAt.hasFDerivAt.comp y (embed.hasFDerivAt (x := y))
  have he := congrArg (fun D : SmallPoint d →L[ℂ] ℂ => D e) (h0.fderiv_eq (𝕜 := ℂ))
  rw [hc.fderiv, fderiv_const_apply] at he
  change directional (embed e) f (embed y) = 0 at he
  exact he

/-- The computed linear coefficients are analytic at EVERY zero-base
source, including arbitrary nonzero state. This is needed for initialized
comparison with a specified wave; only original F0/A analyticity is input. -/
theorem linearized_coefficients_analytic
    (F0 : Fin m → FullSource d m → ℂ)
    (A : Fin m → Fin m → Fin d → FullSource d m → ℂ)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) 0) (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0)
    (s : SmallSource d m) (hs : domainProjection 0 d m s = 0) :
    (∀ i, AnalyticAt ℂ (linearizedF0 F0 i) s) ∧
      ∀ i j a, AnalyticAt ℂ (linearizedA A i j a) s := by
  let Q : SmallSource d m →L[ℂ] FullSource d m :=
    baseSourceCLM.comp (domainProjection 0 d m)
  have hQ : Q s = 0 := by
    change baseSourceCLM (domainProjection 0 d m s) = 0
    rw [hs, map_zero]
  constructor
  · intro i
    apply Finset.analyticAt_fun_sum Finset.univ
    intro j _
    have hD : AnalyticAt ℂ
        (directional (Pi.single (.inr j) (1 : ℂ)) (F0 i)) (Q s) := by
      simpa only [hQ] using analyticAt_directional (hF0 i) (Pi.single (.inr j) (1 : ℂ))
    have hP : AnalyticAt ℂ (fun v : SmallSource d m => v (.inr j)) s := by
      have h := (ContinuousLinearMap.proj (R := ℂ) (.inr j) :
        SmallSource d m →L[ℂ] ℂ).analyticAt s
      apply h.congr
      filter_upwards [] with v
      rfl
    exact (hD.comp (f := Q) (Q.analyticAt s)).fun_mul hP
  · intro i j a
    have h : AnalyticAt ℂ (A i j a) (Q s) := by simpa only [hQ] using hA i j a
    exact h.comp (f := Q) (Q.analyticAt s)

private theorem point_linearized_equation
    (F0 : Fin m → FullSource d m → ℂ)
    (A : Fin m → Fin m → Fin d → FullSource d m → ℂ)
    (U : Fin m → FullPoint d → ℂ) (y : SmallPoint d)
    (hU : ∀ i, AnalyticAt ℂ (U i) (embed y))
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) (baseSourceCLM y))
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) (baseSourceCLM y))
    (hBackground : ∀ᶠ z in 𝓝 y, ∀ i, U i (embed z) = 0)
    (hEquation : ∀ᶠ x in 𝓝 (embed y), Equation 1 d m F0 A U x)
    (hForce : ∀ i, fderiv ℂ (F0 i) (baseSourceCLM y)
      (Pi.single (.inl (some (.inl (0 : Fin 1)))) (1 : ℂ)) = 0) :
    Equation 0 d m (linearizedF0 F0) (linearizedA A) (variation U) y := by
  have hB : ∀ i, U i (embed y) = 0 := hBackground.self_of_nhds
  have hS := source_background U y hB
  have hSL : baseSourceCLM y = sourceTuple 1 d m U (line y 0) := by
    simpa only [line_zero] using hS.symm
  have hSrc := source_line_derivative U y hU
  have hProj := domainProjection_tuple (variation U) y
  have hF (i : Fin m) : HasDerivAt
      (fun t : ℂ => F0 i (sourceTuple 1 d m U (line y t)))
      (linearizedF0 F0 i (sourceTuple 0 d m (variation U) y)) 0 := by
    have h := (hF0 i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hSrc hSL
    apply h.congr_deriv
    rw [sourceLineVector_eq, map_add, map_sum]
    simp only [map_smul, smul_eq_mul, hForce i, zero_add, linearizedF0, hProj,
      sourceTuple]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have hTerm (i j : Fin m) (a : Fin d) : HasDerivAt
      (fun t : ℂ => A i j a (sourceTuple 1 d m U (line y t)) *
        directional (Pi.single (tangentIndex 1 d a) (1 : ℂ)) (U j) (line y t))
      (linearizedA A i j a (sourceTuple 0 d m (variation U) y) *
        fderiv ℂ (variation U j) y (Pi.single (tangentIndex 0 d a) (1 : ℂ))) 0 := by
    have hAl := (hA i j a).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hSrc hSL
    have hT := mixed_line_derivative U y j (hU j)
      (Pi.single (tangentIndex 0 d a) (1 : ℂ))
    rw [embed_tangent_direction] at hT
    have h0 := background_direction_zero (U j) y (hU j)
      (hBackground.mono (fun z hz => hz j)) (Pi.single (tangentIndex 0 d a) (1 : ℂ))
    rw [embed_tangent_direction] at h0
    simpa only [Function.comp_def, line_zero, hS, h0, mul_zero, zero_add,
      linearizedA, hProj] using hAl.fun_mul hT
  have hLt : Tendsto (line y) (𝓝 (0 : ℂ)) (𝓝 (embed y)) := by
    simpa only [line_zero] using (line_derivative y).continuousAt.tendsto
  intro i
  have hN := mixed_line_derivative U y i (hU i)
    (Pi.single (normalIndex 0 d) (1 : ℂ))
  rw [embed_normal_direction] at hN
  have hR := (hF i).fun_add
    (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => hTerm i j a)))
  have he : (fun t : ℂ => directional (Pi.single (normalIndex 1 d) (1 : ℂ)) (U i) (line y t))
      =ᶠ[𝓝 0] (fun t : ℂ => F0 i (sourceTuple 1 d m U (line y t)) +
        ∑ j : Fin m, ∑ a : Fin d,
          A i j a (sourceTuple 1 d m U (line y t)) *
            directional (Pi.single (tangentIndex 1 d a) (1 : ℂ)) (U j) (line y t)) := by
    filter_upwards [hLt.eventually hEquation] with t ht
    exact ht i
  exact hN.unique (hR.congr_of_eventuallyEq he)

private theorem variation_plane_zero
    (U : Fin m → FullPoint d → ℂ) (y : SmallPoint d)
    (hU : ∀ i, AnalyticAt ℂ (U i) (embed y))
    (hPlane : ∀ᶠ x in 𝓝 (embed y), x (normalIndex 1 d) = 0 → ∀ i, U i x = 0)
    (hy : y (normalIndex 0 d) = 0) (i : Fin m) : variation U i y = 0 := by
  have hLt : Tendsto (line y) (𝓝 (0 : ℂ)) (𝓝 (embed y)) := by
    simpa only [line_zero] using (line_derivative y).continuousAt.tendsto
  have hz : (fun t : ℂ => U i (line y t)) =ᶠ[𝓝 0] (fun _ => (0 : ℂ)) := by
    filter_upwards [hLt.eventually hPlane] with t ht
    apply ht ?_ i
    simpa only [line, Pi.add_apply, Pi.smul_apply, smul_eq_mul, parameter_normal_zero,
      mul_zero, add_zero, embed_normal] using hy
  have h := (hU i).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_derivative y) (line_zero y).symm
  have he : deriv (fun t : ℂ => U i (line y t)) 0 = 0 :=
    hz.deriv_eq.trans (deriv_const 0 (0 : ℂ))
  exact h.deriv.symm.trans he

/-- Derive the SAME actual variation and its computed homogeneous linear
Equation. NO whole normal-plane zero condition is required here, so a
specified nonzero initial wave may subsequently be compared by initialized
analytic uniqueness. The source parameter-forcing-zero condition is explicit. -/
theorem variation_equation
    (F0 : Fin m → FullSource d m → ℂ)
    (A : Fin m → Fin m → Fin d → FullSource d m → ℂ)
    (U : Fin m → FullPoint d → ℂ)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) 0)
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0)
    (hU : ∀ i, AnalyticAt ℂ (U i) 0)
    (hBackground : ∀ᶠ y in 𝓝 (0 : SmallPoint d), ∀ i, U i (embed y) = 0)
    (hEquation : ∀ᶠ x in 𝓝 (0 : FullPoint d), Equation 1 d m F0 A U x)
    (hForce : ∀ᶠ y in 𝓝 (0 : SmallPoint d), ∀ i,
      fderiv ℂ (F0 i) (baseSourceCLM y)
        (Pi.single (.inl (some (.inl (0 : Fin 1)))) (1 : ℂ)) = 0) :
    (∀ i, AnalyticAt ℂ (variation U i) 0) ∧
    (∀ᶠ y in 𝓝 (0 : SmallPoint d),
      Equation 0 d m (linearizedF0 F0) (linearizedA A) (variation U) y) := by
  classical
  have hE : Tendsto embed (𝓝 (0 : SmallPoint d)) (𝓝 (0 : FullPoint d)) := by
    simpa only [map_zero] using embed.continuous.tendsto 0
  have hQ : Tendsto baseSourceCLM (𝓝 (0 : SmallPoint d)) (𝓝 (0 : FullSource d m)) := by
    simpa only [map_zero] using (baseSourceCLM (d := d) (m := m)).continuous.tendsto 0
  have hUN : ∀ᶠ y in 𝓝 (0 : SmallPoint d), ∀ i, AnalyticAt ℂ (U i) (embed y) :=
    Filter.eventually_all.mpr (fun i => hE.eventually (hU i).eventually_analyticAt)
  have hFN : ∀ᶠ y in 𝓝 (0 : SmallPoint d), ∀ i, AnalyticAt ℂ (F0 i) (baseSourceCLM y) :=
    Filter.eventually_all.mpr (fun i => hQ.eventually (hF0 i).eventually_analyticAt)
  have hAN : ∀ᶠ y in 𝓝 (0 : SmallPoint d), ∀ i j a,
      AnalyticAt ℂ (A i j a) (baseSourceCLM y) :=
    Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j =>
      Filter.eventually_all.mpr (fun a => hQ.eventually (hA i j a).eventually_analyticAt)))
  have hV (i : Fin m) : AnalyticAt ℂ (variation U i) 0 := by
    have h : AnalyticAt ℂ (directional parameterDirection (U i)) (embed 0) := by
      simpa only [map_zero] using analyticAt_directional (hU i) parameterDirection
    exact h.comp (f := embed) (embed.analyticAt 0)
  refine ⟨hV, ?_⟩
  filter_upwards [hUN, hFN, hAN, hBackground.eventually_nhds,
    hE.eventually hEquation.eventually_nhds, hForce] with y hu hf ha hb he hforce
  exact point_linearized_equation F0 A U y hu hf ha hb he hforce

/-- Zero-plane specialization, including d=0/m=0. The first endpoint
already derives the linearized Equation; this endpoint adds actual plane
variation zero and invokes existing analytic germ uniqueness ONCE. -/
theorem variation_equation_and_zero
    (F0 : Fin m → FullSource d m → ℂ)
    (A : Fin m → Fin m → Fin d → FullSource d m → ℂ)
    (U : Fin m → FullPoint d → ℂ)
    (hF0 : ∀ i, AnalyticAt ℂ (F0 i) 0)
    (hA : ∀ i j a, AnalyticAt ℂ (A i j a) 0)
    (hU : ∀ i, AnalyticAt ℂ (U i) 0)
    (hBackground : ∀ᶠ y in 𝓝 (0 : SmallPoint d), ∀ i, U i (embed y) = 0)
    (hPlane : ∀ᶠ x in 𝓝 (0 : FullPoint d), x (normalIndex 1 d) = 0 → ∀ i, U i x = 0)
    (hEquation : ∀ᶠ x in 𝓝 (0 : FullPoint d), Equation 1 d m F0 A U x)
    (hForce : ∀ᶠ y in 𝓝 (0 : SmallPoint d), ∀ i,
      fderiv ℂ (F0 i) (baseSourceCLM y)
        (Pi.single (.inl (some (.inl (0 : Fin 1)))) (1 : ℂ)) = 0) :
    (∀ i, AnalyticAt ℂ (variation U i) 0) ∧
    (∀ᶠ y in 𝓝 (0 : SmallPoint d),
      Equation 0 d m (linearizedF0 F0) (linearizedA A) (variation U) y) ∧
    (fun y : SmallPoint d => fun i => variation U i y) =ᶠ[𝓝 0] (fun _ => (0 : Fin m → ℂ)) := by
  classical
  obtain ⟨hV, hVEq⟩ := variation_equation F0 A U hF0 hA hU hBackground hEquation hForce
  have hE : Tendsto embed (𝓝 (0 : SmallPoint d)) (𝓝 (0 : FullPoint d)) := by
    simpa only [map_zero] using embed.continuous.tendsto 0
  have hUN : ∀ᶠ y in 𝓝 (0 : SmallPoint d), ∀ i, AnalyticAt ℂ (U i) (embed y) :=
    Filter.eventually_all.mpr (fun i => hE.eventually (hU i).eventually_analyticAt)
  have hVP (i : Fin m) : ∀ᶠ y in 𝓝 (0 : SmallPoint d),
      y (normalIndex 0 d) = 0 → variation U i y = 0 := by
    filter_upwards [hUN, hE.eventually hPlane.eventually_nhds] with y hu hp
    intro hy
    exact variation_plane_zero U y hu hp hy i
  have hZeroEq : ∀ y : SmallPoint d,
      Equation 0 d m (linearizedF0 F0) (linearizedA A) (fun _ _ => 0) y := by
    intro y i
    change fderiv ℂ (fun _ : SmallPoint d => (0 : ℂ)) y
        (Pi.single (normalIndex 0 d) (1 : ℂ)) =
      linearizedF0 F0 i (sourceTuple 0 d m (fun _ _ => 0) y) +
        (∑ j : Fin m, ∑ a : Fin d,
          linearizedA A i j a (sourceTuple 0 d m (fun _ _ => 0) y) *
            fderiv ℂ (fun _ : SmallPoint d => (0 : ℂ)) y
              (Pi.single (tangentIndex 0 d a) (1 : ℂ)))
    simp [linearizedF0, sourceTuple]
  obtain ⟨hLF, hLA⟩ := linearized_coefficients_analytic F0 A hF0 hA
    (0 : SmallSource d m) (map_zero _)
  have hUnique := CKActualQuasilinearPDEGerm.actual_analytic_germ_unique
    0 d m (linearizedF0 F0) (linearizedA A) hLF hLA
    (variation U) (fun _ _ => 0) hV (fun _ => analyticAt_const)
    hVP (fun _ => Filter.Eventually.of_forall (fun _ _ => rfl))
    (fun i => hVEq.mono (fun _ hy => hy i))
    (fun i => Filter.Eventually.of_forall (fun y => hZeroEq y i))
  exact ⟨hV, hVEq, hUnique⟩

end ProjectiveTwistorEinsteinGerms.CKParameterFirstVariation


namespace ProjectiveTwistorEinsteinGerms.ActualTTGaussianWave

set_option autoImplicit false

open FixedTangent PlaneWaves CoordinateFields PhysicalFrame PhysicalTT RealTT TimeGauge LorentzWavePair
open FiniteMoments NormalizedProfiles NormalizedRealWaves SelectedCoherentBasis
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open ActualConstraintPrincipal ActualConstraintJets CKConstraintNormal
open scoped BigOperators Topology

/-- All FOUR Gaussian chart coordinates are sent to the SAME physical frame.
This is a CLM in the original Pi norms;no isometry is asserted. -/
def T : Point →L[ℂ] Point :=
  ContinuousLinearMap.pi (fun b => ∑ a : Fin 4,
    frame a b • (ContinuousLinearMap.proj (chartIndex a) : Point →L[ℂ] ℂ))

theorem T_direction (a : Fin 4) :
    T (Pi.single (chartIndex a) (1 : ℂ)) = frame a := by
  funext b
  simp [T, Pi.single_apply, chartIndex.injective.eq_iff, smul_eq_mul]

theorem T_time_zero (x : Point) (hx : x (chartIndex 0) = 0) :
    T x = ActualTTConstraintSeed.seedPointCLM x := by
  funext b
  simp [T, ActualTTConstraintSeed.seedPointCLM, ActualTTConstraintSeed.physicalSpatialCLM,
    ActualTTConstraintSeed.gaussianSpatialCLM, Fin.sum_univ_succ, hx, smul_eq_mul]

private theorem T_shift (x : Point) (a : Fin 4) (z : ℂ) :
    T (shift x (chartIndex a) z) = frameShift (T x) a z := by
  have h : shift x (chartIndex a) z = x + z • Pi.single (chartIndex a) (1 : ℂ) := by
    funext b
    by_cases hb : b = chartIndex a <;> simp [shift, hb]
  change T (shift x (chartIndex a) z) = T x + z • frame a
  rw [h, map_add, map_smul, T_direction]

private theorem line_derivative {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Fin 4) :
    HasDerivAt (fun z : ℂ => f (shift x (chartIndex a) z)) (chartPartial a f x) 0 := by
  have h : AnalyticAt ℂ f (shift x (chartIndex a) 0) := by
    simpa only [CoordinateFields.shift_zero] using hf
  exact (h.comp (FiniteWaveGeometry.analyticAt_shift x (chartIndex a))).differentiableAt.hasDerivAt

/-- Holomorphy is used:complex Gaussian derivative = existing REAL physical
frame derivative along the same actual line,at the same complex Point. -/
private theorem partial_eq_frame (f : Point → ℂ) (x : Point)
    (hf : AnalyticAt ℂ (fun y => f (T y)) x) (a : Fin 4) :
    chartPartial a (fun y => f (T y)) x = framePartial a f (T x) := by
  have h := line_derivative hf a
  simpa only [framePartial, T_shift] using! h.comp_ofReal.deriv.symm

private theorem partial_sum {I : Type*} [Fintype I] {F : I → Point → ℂ} {x : Point}
    (hF : ∀ l, AnalyticAt ℂ (F l) x) (a : Fin 4) :
    chartPartial a (fun y => ∑ l, F l y) x = ∑ l, chartPartial a (F l) x :=
  (HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => line_derivative (hF l) a)).deriv

private theorem partial_const_mul (c : ℂ) (f : Point → ℂ) (x : Point) (a : Fin 4) :
    chartPartial a (fun y => c * f y) x = c * chartPartial a f x :=
  WaveMetricGeometry.coordPartial_const_mul c f x (chartIndex a)

private theorem second_sum {I : Type*} [Fintype I] (F : I → Point → ℂ)
    (hF : ∀ l x, AnalyticAt ℂ (F l) x) (x : Point) (a b : Fin 4) :
    chartPartial a (fun y => chartPartial b (fun z => ∑ l, F l z) y) x =
      ∑ l, chartPartial a (chartPartial b (F l)) x := by
  have he : (fun y => chartPartial b (fun z => ∑ l, F l z) y) =
      (fun y => ∑ l, chartPartial b (F l) y) :=
    funext (fun y => partial_sum (fun l => hF l y) b)
  rw [he]
  exact partial_sum (fun l => analyticAt_chartPartial (hF l x) b) a

private def waveOp (f : Point → ℂ) (x : Point) : ℂ :=
  chartPartial 0 (chartPartial 0 f) x -
    (∑ a : SpatialIndex, chartPartial a.succ (chartPartial a.succ f) x)

private theorem waveOp_sum {I : Type*} [Fintype I] (F : I → Point → ℂ)
    (hF : ∀ l x, AnalyticAt ℂ (F l) x) (x : Point) :
    waveOp (fun y => ∑ l, F l y) x = ∑ l, waveOp (F l) x := by
  simp only [waveOp, second_sum F hF, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

private theorem waveOp_const_mul (c : ℂ) (f : Point → ℂ) (x : Point) :
    waveOp (fun y => c * f y) x = c * waveOp f x := by
  have he (a : Fin 4) : chartPartial a (fun y => c * f y) =
      (fun y => c * chartPartial a f y) :=
    funext (fun y => partial_const_mul c f y a)
  simp only [waveOp]
  simp_rw [he]
  simp_rw [partial_const_mul]
  rw [← Finset.mul_sum]
  ring

private def mono (c : ℂ) (tau : ℝ) (k p : Covector) (i j : Fin 4) (x : Point) : ℂ :=
  frameWave c tau k p (T x) i j

private theorem analytic_mono (c : ℂ) (tau : ℝ) (k p : Covector)
    (i j : Fin 4) (x : Point) : AnalyticAt ℂ (mono c tau k p i j) x :=
  (analyticAt_frameWave c tau k p (T x) i j).comp (f := T) (T.analyticAt x)

private theorem mono_partial (c : ℂ) (tau : ℝ) (k p : Covector)
    (x : Point) (a i j : Fin 4) :
    chartPartial a (mono c tau k p i j) x =
      Complex.I * (tau : ℂ) * physicalCovector k a * mono c tau k p i j x := by
  change chartPartial a (fun y => frameWave c tau k p (T y) i j) x =
    Complex.I * (tau : ℂ) * physicalCovector k a * frameWave c tau k p (T x) i j
  rw [partial_eq_frame (fun y => frameWave c tau k p y i j) x
    (analytic_mono c tau k p i j x) a]
  exact partial_frameWave c tau k p (T x) a i j

private theorem mono_second (c : ℂ) (tau : ℝ) (k p : Covector)
    (x : Point) (a b i j : Fin 4) :
    chartPartial a (chartPartial b (mono c tau k p i j)) x =
      (Complex.I * (tau : ℂ) * physicalCovector k b) *
        (Complex.I * (tau : ℂ) * physicalCovector k a) * mono c tau k p i j x := by
  have he : chartPartial b (mono c tau k p i j) =
      (fun y => (Complex.I * (tau : ℂ) * physicalCovector k b) * mono c tau k p i j y) :=
    funext (fun y => mono_partial c tau k p y b i j)
  rw [he, partial_const_mul, mono_partial]
  ring

private theorem mono_wave (c : ℂ) (tau : ℝ) (k p : Covector)
    (hk : pairing k k = 0) (x : Point) (i j : Fin 4) : waveOp (mono c tau k p i j) x = 0 := by
  have hn : physicalCovector k 0 * physicalCovector k 0 -
      (∑ a : SpatialIndex, physicalCovector k a.succ * physicalCovector k a.succ) = 0 :=
    (pairing_physical k k).symm.trans hk
  simp only [waveOp, mono_second, Fin.sum_univ_three] at hn ⊢
  linear_combination (Complex.I * (tau : ℂ)) ^ 2 * mono c tau k p i j x * hn

private def pulledSum {I : Type*} [Fintype I]
    (c : I → ℂ) (tau : I → ℝ) (k p : Covector) (x : Point) (i j : Fin 4) : ℂ :=
  frameSum c tau k p (T x) i j

private theorem analytic_pair (c : ℂ) (tau : ℝ) (k p : Covector)
    (x : Point) (i j : Fin 4) :
    AnalyticAt ℂ (fun y => pairedFrameWave c tau k p (T y) i j) x := by
  change AnalyticAt ℂ (fun y => mono c tau k p i j y +
    mono (starRingEnd ℂ c) (-tau) (LorentzWavePair.sigma k)
      (LorentzWavePair.sigma p) i j y) x
  exact (analytic_mono c tau k p i j x).fun_add
    (analytic_mono (starRingEnd ℂ c) (-tau) (LorentzWavePair.sigma k)
      (LorentzWavePair.sigma p) i j x)

private theorem analytic_pulledSum {I : Type*} [Fintype I]
    (c : I → ℂ) (tau : I → ℝ) (k p : Covector) (x : Point) (i j : Fin 4) :
    AnalyticAt ℂ (fun y => pulledSum c tau k p y i j) x := by
  change AnalyticAt ℂ (fun y => ∑ l : I, pairedFrameWave (c l) (tau l) k p (T y) i j) x
  apply Finset.analyticAt_fun_sum Finset.univ
  intro l _
  exact analytic_pair (c l) (tau l) k p x i j

private theorem pulledSum_wave {I : Type*} [Fintype I]
    (c : I → ℂ) (tau : I → ℝ) (k p : Covector) (hk : pairing k k = 0)
    (x : Point) (i j : Fin 4) : waveOp (fun y => pulledSum c tau k p y i j) x = 0 := by
  have hSig : pairing (LorentzWavePair.sigma k) (LorentzWavePair.sigma k) = 0 := by
    rw [RealTT.pairing_sigma, hk, map_zero]
  have hPair (l : I) (x : Point) :
      waveOp (fun y => pairedFrameWave (c l) (tau l) k p (T y) i j) x = 0 := by
    let F : Fin 2 → Point → ℂ := fun b y =>
      if b = 0 then mono (c l) (tau l) k p i j y else
        mono (starRingEnd ℂ (c l)) (-tau l) (LorentzWavePair.sigma k)
          (LorentzWavePair.sigma p) i j y
    have hF (b : Fin 2) (y : Point) : AnalyticAt ℂ (F b) y := by
      by_cases hb : b = 0
      · simpa only [F, ite_eq_left hb] using analytic_mono (c l) (tau l) k p i j y
      · simpa only [F, ite_eq_right hb] using
          analytic_mono (starRingEnd ℂ (c l)) (-tau l) (LorentzWavePair.sigma k)
            (LorentzWavePair.sigma p) i j y
    have hFW (b : Fin 2) : waveOp (F b) x = 0 := by
      by_cases hb : b = 0
      · simpa only [F, ite_eq_left hb] using mono_wave (c l) (tau l) k p hk x i j
      · simpa only [F, ite_eq_right hb] using
          mono_wave (starRingEnd ℂ (c l)) (-tau l) (LorentzWavePair.sigma k)
            (LorentzWavePair.sigma p) hSig x i j
    have he : (fun y => pairedFrameWave (c l) (tau l) k p (T y) i j) =
        (fun y => ∑ b : Fin 2, F b y) := by
      funext y
      simp [F, Fin.sum_univ_two, pairedFrameWave, mono]
    rw [he, waveOp_sum F hF x]
    exact Finset.sum_eq_zero (fun b _ => hFW b)
  let P : I → Point → ℂ := fun l y => pairedFrameWave (c l) (tau l) k p (T y) i j
  have hP (l : I) (y : Point) : AnalyticAt ℂ (P l) y :=
    analytic_pair (c l) (tau l) k p y i j
  change waveOp (fun y => ∑ l : I, P l y) x = 0
  rw [waveOp_sum P hP x]
  exact Finset.sum_eq_zero (fun l _ => hPair l x)

private theorem pulledSum_TT {I : Type*} [Fintype I]
    (c : I → ℂ) (tau : I → ℝ) (z : ℂ) (x : Point) :
    (∑ i : SpatialIndex, pulledSum c tau (nullCovector z) (gaugedPolarization z) x i.succ i.succ) = 0 ∧
    ∀ j : SpatialIndex, (∑ i : SpatialIndex, spatialPartial i
      (fun y => pulledSum c tau (nullCovector z) (gaugedPolarization z) y i.succ j.succ) x) = 0 := by
  have ht := frameSum_TT c tau (nullCovector z) (gaugedPolarization z)
    (gaugedPolarization_null z) (gaugedPolarization_transverse z) (phase_gauged_time z) (T x)
  refine ⟨ht.2.1, ?_⟩
  intro j
  calc
    _ = ∑ i : SpatialIndex, framePartial i.succ
        (fun y => frameSum c tau (nullCovector z) (gaugedPolarization z) y i.succ j.succ) (T x) := by
      apply Finset.sum_congr rfl
      intro i _
      have hAn : AnalyticAt ℂ
          (fun y => frameSum c tau (nullCovector z) (gaugedPolarization z) (T y) i.succ j.succ) x := by
        simpa only [pulledSum] using
          analytic_pulledSum c tau (nullCovector z) (gaugedPolarization z) x i.succ j.succ
      simpa only [spatialPartial, pulledSum] using
        partial_eq_frame
          (fun y => frameSum c tau (nullCovector z) (gaugedPolarization z) y i.succ j.succ)
          x hAn i.succ
    _ = 0 := ht.2.2 j

private theorem pulledSum_time {I : Type*} [Fintype I]
    (c : I → ℂ) (tau : I → ℝ) (k p : Covector) (x : Point) (i j : Fin 4) :
    (1 / 2 : ℂ) * chartPartial 0 (fun y => pulledSum c tau k p y i j) x =
      pulledSum (fun l => timeAmplitude (c l) (tau l) k) tau k p x i j := by
  change (1 / 2 : ℂ) * chartPartial 0 (fun y => frameSum c tau k p (T y) i j) x =
    frameSum (fun l => timeAmplitude (c l) (tau l) k) tau k p (T x) i j
  have hAn : AnalyticAt ℂ (fun y => frameSum c tau k p (T y) i j) x := by
    simpa only [pulledSum] using analytic_pulledSum c tau k p x i j
  rw [partial_eq_frame (fun y => frameSum c tau k p y i j) x hAn 0]
  exact frameSum_time_data c tau k p (T x) i j

/-- The AUXILIARY negative of the fixed real-axis paired physical waves.
w multiplies the already paired basis;it is not conjugated inside the pair. -/
def H (N : Nat) (w : ActualTTConstraintSeed.Parameters N) : SpatialField := fun x i j =>
  ∑ nu : ActualTTConstraintSeed.Mode N, (-w nu) *
    frameSum (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1) (sourceFrequency N)
      (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2))
      (T x) i.succ j.succ

/-- The SAME fixed physical half-time-data waves,with the same auxiliary sign. -/
def L (N : Nat) (w : ActualTTConstraintSeed.Parameters N) : SpatialField := fun x i j =>
  ∑ nu : ActualTTConstraintSeed.Mode N, (-w nu) *
    frameSum (fun l => timeAmplitude
      (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1 l) (sourceFrequency N l)
        (nullCovector (point N nu.1.1 nu.1.2))) (sourceFrequency N)
      (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2))
      (T x) i.succ j.succ

theorem initial_eq (N : Nat) (w : ActualTTConstraintSeed.Parameters N) (s : SpatialPoint) :
    H N w (slicePoint 0 s) = ActualTTConstraintSeed.aVariation N w (slicePoint 0 s) ∧
    L N w (slicePoint 0 s) = ActualTTConstraintSeed.bVariation N w (slicePoint 0 s) := by
  have hT := T_time_zero (slicePoint 0 s) (slicePoint_time 0 s)
  constructor <;> funext i j
  · unfold H ActualTTConstraintSeed.aVariation ActualTTConstraintSeed.A ActualTTConstraintSeed.physicalA
    rw [hT]
    apply Finset.sum_congr rfl
    intro nu _
    ring
  · unfold L ActualTTConstraintSeed.bVariation ActualTTConstraintSeed.B ActualTTConstraintSeed.physicalB
    rw [hT]
    apply Finset.sum_congr rfl
    intro nu _
    ring

private theorem analytic_weighted {I : Type*} [Fintype I] (F : I → Point → ℂ)
    (hF : ∀ l y, AnalyticAt ℂ (F l) y) (u : (I → ℂ) × Point) :
    AnalyticAt ℂ (fun v : (I → ℂ) × Point => ∑ l : I, (-v.1 l) * F l v.2) u := by
  apply Finset.analyticAt_fun_sum Finset.univ
  intro l _
  have hCoefficient : AnalyticAt ℂ (fun v : (I → ℂ) × Point => -v.1 l) u :=
    (((ContinuousLinearMap.proj l : (I → ℂ) →L[ℂ] ℂ).analyticAt u.1).comp
      (f := Prod.fst) analyticAt_fst).neg
  have hSpatial : AnalyticAt ℂ (fun v : (I → ℂ) × Point => F l v.2) u :=
    (hF l u.2).comp (f := Prod.snd) analyticAt_snd
  exact hCoefficient.fun_mul hSpatial

theorem analyticAt_H_L (N : Nat) (u : ActualTTConstraintSeed.Parameters N × Point)
    (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : ActualTTConstraintSeed.Parameters N × Point => H N v.1 v.2 i j) u ∧
    AnalyticAt ℂ (fun v : ActualTTConstraintSeed.Parameters N × Point => L N v.1 v.2 i j) u := by
  let F : ActualTTConstraintSeed.Mode N → Point → ℂ := fun nu y =>
    pulledSum (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1) (sourceFrequency N)
      (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2))
      y i.succ j.succ
  let G : ActualTTConstraintSeed.Mode N → Point → ℂ := fun nu y =>
    pulledSum (fun l => timeAmplitude
      (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1 l) (sourceFrequency N l)
        (nullCovector (point N nu.1.1 nu.1.2))) (sourceFrequency N)
      (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2))
      y i.succ j.succ
  have hF (nu : ActualTTConstraintSeed.Mode N) (y : Point) : AnalyticAt ℂ (F nu) y :=
    analytic_pulledSum (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1)
      (sourceFrequency N) (nullCovector (point N nu.1.1 nu.1.2))
      (gaugedPolarization (point N nu.1.1 nu.1.2)) y i.succ j.succ
  have hG (nu : ActualTTConstraintSeed.Mode N) (y : Point) : AnalyticAt ℂ (G nu) y :=
    analytic_pulledSum (fun l => timeAmplitude
      (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1 l) (sourceFrequency N l)
        (nullCovector (point N nu.1.1 nu.1.2))) (sourceFrequency N)
      (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2))
      y i.succ j.succ
  change AnalyticAt ℂ (fun v : ActualTTConstraintSeed.Parameters N × Point =>
      ∑ nu : ActualTTConstraintSeed.Mode N, (-v.1 nu) * F nu v.2) u ∧
    AnalyticAt ℂ (fun v : ActualTTConstraintSeed.Parameters N × Point =>
      ∑ nu : ActualTTConstraintSeed.Mode N, (-v.1 nu) * G nu v.2) u
  exact ⟨analytic_weighted F hF u, analytic_weighted G hG u⟩

theorem half_time (N : Nat) (w : ActualTTConstraintSeed.Parameters N)
    (x : Point) (i j : SpatialIndex) :
    L N w x i j = (1 / 2 : ℂ) * chartPartial 0 (fun y => H N w y i j) x := by
  let F : ActualTTConstraintSeed.Mode N → Point → ℂ := fun nu y =>
    pulledSum (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1) (sourceFrequency N)
      (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2))
      y i.succ j.succ
  let G : ActualTTConstraintSeed.Mode N → Point → ℂ := fun nu y =>
    pulledSum (fun l => timeAmplitude
      (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1 l) (sourceFrequency N l)
        (nullCovector (point N nu.1.1 nu.1.2))) (sourceFrequency N)
      (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2))
      y i.succ j.succ
  have hF (nu : ActualTTConstraintSeed.Mode N) : AnalyticAt ℂ (F nu) x :=
    analytic_pulledSum (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1)
      (sourceFrequency N) (nullCovector (point N nu.1.1 nu.1.2))
      (gaugedPolarization (point N nu.1.1 nu.1.2)) x i.succ j.succ
  have hTime (nu : ActualTTConstraintSeed.Mode N) :
      G nu x = (1 / 2 : ℂ) * chartPartial 0 (F nu) x :=
    (pulledSum_time (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1)
      (sourceFrequency N) (nullCovector (point N nu.1.1 nu.1.2))
      (gaugedPolarization (point N nu.1.1 nu.1.2)) x i.succ j.succ).symm
  change (∑ nu : ActualTTConstraintSeed.Mode N, (-w nu) * G nu x) =
    (1 / 2 : ℂ) * chartPartial 0
      (fun y => ∑ nu : ActualTTConstraintSeed.Mode N, (-w nu) * F nu y) x
  have hSum : chartPartial 0
      (fun y => ∑ nu : ActualTTConstraintSeed.Mode N, (-w nu) * F nu y) x =
        ∑ nu : ActualTTConstraintSeed.Mode N,
          chartPartial 0 (fun y => (-w nu) * F nu y) x :=
    partial_sum (F := fun nu y => (-w nu) * F nu y)
      (fun nu => analyticAt_const.fun_mul (hF nu)) 0
  rw [hSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro nu _
  rw [hTime, partial_const_mul]
  ring

private theorem pulledSum_symmetric {I : Type*} [Fintype I]
    (c : I → ℂ) (tau : I → ℝ) (k p : Covector) (x : Point) (i j : Fin 4) :
    pulledSum c tau k p x i j = pulledSum c tau k p x j i := by
  unfold pulledSum frameSum pairedFrameWave
  apply Finset.sum_congr rfl
  intro l _
  simp only [frameWave_eq]
  ring

private theorem weighted_TT {I : Type*} [Fintype I] (F : I → SpatialField)
    (hF : ∀ l x i j, AnalyticAt ℂ (fun y => F l y i j) x)
    (hTT : ∀ l x, (∑ i : SpatialIndex, F l x i i) = 0 ∧
      ∀ j : SpatialIndex, (∑ i : SpatialIndex, spatialPartial i (fun y => F l y i j) x) = 0)
    (c : I → ℂ) (x : Point) :
    (∑ i : SpatialIndex, ∑ l, c l * F l x i i) = 0 ∧
    ∀ j : SpatialIndex, (∑ i : SpatialIndex, spatialPartial i
      (fun y => ∑ l, c l * F l y i j) x) = 0 := by
  constructor
  · rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l _
    rw [← Finset.mul_sum, (hTT l x).1, mul_zero]
  · intro j
    have h (i : SpatialIndex) : spatialPartial i (fun y => ∑ l, c l * F l y i j) x =
        ∑ l, c l * spatialPartial i (fun y => F l y i j) x := by
      change chartPartial i.succ (fun y => ∑ l, c l * F l y i j) x =
        ∑ l, c l * chartPartial i.succ (fun y => F l y i j) x
      rw [partial_sum (fun l => analyticAt_const.fun_mul (hF l x i j)) i.succ]
      apply Finset.sum_congr rfl
      intro l _
      exact partial_const_mul (c l) (fun y => F l y i j) x i.succ
    simp_rw [h]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l _
    rw [← Finset.mul_sum, (hTT l x).2 j, mul_zero]

/-- Actual complex spatial TT identities on the FULL Gaussian chart.
Both fields are symmetric,tracefree and spatially divergence-free. -/
theorem symmetric_TT (N : Nat) (w : ActualTTConstraintSeed.Parameters N) (x : Point) :
    (∀ i j, H N w x i j = H N w x j i) ∧
    (∀ i j, L N w x i j = L N w x j i) ∧
    (∑ i : SpatialIndex, H N w x i i) = 0 ∧
    (∀ j : SpatialIndex, (∑ i : SpatialIndex, spatialPartial i (fun y => H N w y i j) x) = 0) ∧
    (∑ i : SpatialIndex, L N w x i i) = 0 ∧
    (∀ j : SpatialIndex, (∑ i : SpatialIndex, spatialPartial i (fun y => L N w y i j) x) = 0) := by
  let F : ActualTTConstraintSeed.Mode N → SpatialField := fun nu y i j =>
    pulledSum (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1) (sourceFrequency N)
      (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2))
      y i.succ j.succ
  let G : ActualTTConstraintSeed.Mode N → SpatialField := fun nu y i j =>
    pulledSum (fun l => timeAmplitude
      (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1 l) (sourceFrequency N l)
        (nullCovector (point N nu.1.1 nu.1.2))) (sourceFrequency N)
      (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2))
      y i.succ j.succ
  have hF := weighted_TT F (fun _ _ _ _ => analytic_pulledSum _ _ _ _ _ _ _)
    (fun nu y => pulledSum_TT _ _ (point N nu.1.1 nu.1.2) y) (fun nu => -w nu) x
  have hG := weighted_TT G (fun _ _ _ _ => analytic_pulledSum _ _ _ _ _ _ _)
    (fun nu y => pulledSum_TT _ _ (point N nu.1.1 nu.1.2) y) (fun nu => -w nu) x
  refine ⟨?_, ?_, hF.1, hF.2, hG.1, hG.2⟩
  · intro i j
    apply Finset.sum_congr rfl
    intro nu _
    exact congrArg (fun z : ℂ => (-w nu) * z)
      (pulledSum_symmetric _ _ _ _ x i.succ j.succ)
  · intro i j
    apply Finset.sum_congr rfl
    intro nu _
    exact congrArg (fun z : ℂ => (-w nu) * z)
      (pulledSum_symmetric _ _ _ _ x i.succ j.succ)

private theorem weighted_wave {I : Type*} [Fintype I] (F : I → Point → ℂ)
    (hF : ∀ l x, AnalyticAt ℂ (F l) x) (hWave : ∀ l x, waveOp (F l) x = 0)
    (c : I → ℂ) (x : Point) : waveOp (fun y => ∑ l, c l * F l y) x = 0 := by
  rw [waveOp_sum _ (fun l y => analyticAt_const.fun_mul (hF l y)) x]
  simp only [waveOp_const_mul, hWave, mul_zero, Finset.sum_const_zero]

/-- The literal complex Gaussian wave equation. It is a LINEAR variation
identity,not a nonlinear Einstein equation evaluated at H or L as metrics. -/
theorem wave_eq (N : Nat) (w : ActualTTConstraintSeed.Parameters N)
    (x : Point) (i j : SpatialIndex) :
    chartPartial 0 (chartPartial 0 (fun y => H N w y i j)) x =
      (∑ a : SpatialIndex, spatialPartial a (spatialPartial a (fun y => H N w y i j)) x) ∧
    chartPartial 0 (chartPartial 0 (fun y => L N w y i j)) x =
      (∑ a : SpatialIndex, spatialPartial a (spatialPartial a (fun y => L N w y i j)) x) := by
  let F : ActualTTConstraintSeed.Mode N → Point → ℂ := fun nu y =>
    pulledSum (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1) (sourceFrequency N)
      (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2))
      y i.succ j.succ
  let G : ActualTTConstraintSeed.Mode N → Point → ℂ := fun nu y =>
    pulledSum (fun l => timeAmplitude
      (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1 l) (sourceFrequency N l)
        (nullCovector (point N nu.1.1 nu.1.2))) (sourceFrequency N)
      (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2))
      y i.succ j.succ
  have hFAn (nu : ActualTTConstraintSeed.Mode N) (y : Point) : AnalyticAt ℂ (F nu) y :=
    analytic_pulledSum (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1)
      (sourceFrequency N) (nullCovector (point N nu.1.1 nu.1.2))
      (gaugedPolarization (point N nu.1.1 nu.1.2)) y i.succ j.succ
  have hGAn (nu : ActualTTConstraintSeed.Mode N) (y : Point) : AnalyticAt ℂ (G nu) y :=
    analytic_pulledSum (fun l => timeAmplitude
      (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1 l) (sourceFrequency N l)
        (nullCovector (point N nu.1.1 nu.1.2))) (sourceFrequency N)
      (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2))
      y i.succ j.succ
  have hFWave (nu : ActualTTConstraintSeed.Mode N) (y : Point) : waveOp (F nu) y = 0 :=
    pulledSum_wave (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1)
      (sourceFrequency N) (nullCovector (point N nu.1.1 nu.1.2))
      (gaugedPolarization (point N nu.1.1 nu.1.2))
      (nullCovector_null (point N nu.1.1 nu.1.2)) y i.succ j.succ
  have hGWave (nu : ActualTTConstraintSeed.Mode N) (y : Point) : waveOp (G nu) y = 0 :=
    pulledSum_wave (fun l => timeAmplitude
      (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1 l) (sourceFrequency N l)
        (nullCovector (point N nu.1.1 nu.1.2))) (sourceFrequency N)
      (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2))
      (nullCovector_null (point N nu.1.1 nu.1.2)) y i.succ j.succ
  have hH : waveOp (fun y => H N w y i j) x = 0 := by
    change waveOp (fun y => ∑ nu : ActualTTConstraintSeed.Mode N, (-w nu) * F nu y) x = 0
    exact weighted_wave F hFAn hFWave (fun nu => -w nu) x
  have hL : waveOp (fun y => L N w y i j) x = 0 := by
    change waveOp (fun y => ∑ nu : ActualTTConstraintSeed.Mode N, (-w nu) * G nu y) x = 0
    exact weighted_wave G hGAn hGWave (fun nu => -w nu) x
  constructor
  · exact sub_eq_zero.mp hH
  · exact sub_eq_zero.mp hL

end ProjectiveTwistorEinsteinGerms.ActualTTGaussianWave


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianFlatRHSVariation

set_option autoImplicit false

open FixedTangent PlaneWaves CKConstraintNormal
open ActualGaussianFirstOrderSystem ActualGaussianSymmetricRHS
open scoped BigOperators Topology Matrix.Norms.Elementwise

def flatState : State
  | .inl b => Fin.cases (1 : SpatialMatrix) (fun _ : Fin 1 => 0) b
  | .inr _ => 0

def flatJet : MetricJet := (1, 0)

/-- Actual first derivative of the connection at (I,0),as a computed CLM. -/
def connectionLinear (i j k : SpatialIndex) : MetricJet →L[ℂ] ℂ :=
  (1 / 2 : ℂ) • (firstEntry i j k + firstEntry j i k - firstEntry k i j)

/-- The lower-source derivative. The K-row term Lambda*deltaGamma is
retained;it vanishes only in the Lambda=0 specialization. -/
def lowerLinear (Lambda : ℂ) : State →L[ℂ] State :=
  ContinuousLinearMap.pi (fun r => ContinuousLinearMap.pi (fun i =>
    ContinuousLinearMap.pi (fun j => match r with
      | .inl b => Fin.cases ((2 : ℂ) • entry (.inl (1 : Fin 2)) i j)
          (fun _ : Fin 1 => Lambda • entry (.inl (0 : Fin 2)) i j) b
      | .inr _ => 0)))

/-- All independent second spatial jets,without imposing symmetry or TT. -/
def flatRicci (W : Gradient) (i j : SpatialIndex) : ℂ :=
  ∑ a : SpatialIndex,
    ((W a (.inr i) j a + W a (.inr j) i a - W a (.inr a) i j) / 2 -
      (W i (.inr a) j a + W i (.inr j) a a - W i (.inr a) a j) / 2)

def linearRhs (Lambda : ℂ) : (State × Gradient) →L[ℂ] State :=
  (lowerLinear Lambda).comp (ContinuousLinearMap.fst ℂ State Gradient) +
    (highestCLM flatState).comp (ContinuousLinearMap.snd ℂ State Gradient)

/-- Both input symmetrizations and the output symmetrization are retained. -/
def projectedLinearRhs (Lambda : ℂ) : (State × Gradient) →L[ℂ] State :=
  symmetrizer.comp ((linearRhs Lambda).comp
    ((symmetrizer.comp (ContinuousLinearMap.fst ℂ State Gradient)).prod
      (gradientSymmetrizer.comp (ContinuousLinearMap.snd ℂ State Gradient))))

private theorem matrix_zero_apply (i j : SpatialIndex) :
    (0 : SpatialMatrix) i j = (0 : ℂ) := rfl

private theorem spatialJet_zero_apply (a i j : SpatialIndex) :
    (0 : SpatialIndex → SpatialMatrix) a i j = (0 : ℂ) := rfl

private theorem fin2_one : (1 : Fin 2) = (0 : Fin 1).succ := rfl

private theorem flat_gamma : flatState (.inl (0 : Fin 2)) = (1 : SpatialMatrix) := by
  change Fin.cases (motive := fun _ : Fin 2 => SpatialMatrix)
    (1 : SpatialMatrix) (fun _ : Fin 1 => 0) (0 : Fin 2) = (1 : SpatialMatrix)
  rw [Fin.cases_zero]

private theorem flat_K : flatState (.inl (1 : Fin 2)) = (0 : SpatialMatrix) := by
  change Fin.cases (motive := fun _ : Fin 2 => SpatialMatrix)
    (1 : SpatialMatrix) (fun _ : Fin 1 => 0) (1 : Fin 2) = (0 : SpatialMatrix)
  rw [fin2_one, Fin.cases_succ]

private theorem flat_P (a : SpatialIndex) : flatState (.inr a) = (0 : SpatialMatrix) := rfl

private theorem traceK_flat : traceK flatState = 0 := by
  simp only [traceK, flat_K, matrix_zero_apply, mul_zero, Finset.sum_const_zero]

private theorem rhs0_gamma (Lambda : ℂ) (U : State) (i j : SpatialIndex) :
    rhs0 Lambda U (.inl (0 : Fin 2)) i j = 2 * U (.inl (1 : Fin 2)) i j := by
  simpa only [rhs, map_zero, add_zero] using!
    (rhs_components Lambda U (0 : Gradient)).1 i j

private theorem rhs0_K (Lambda : ℂ) (U : State) (i j : SpatialIndex) :
    rhs0 Lambda U (.inl (1 : Fin 2)) i j =
      -ricciLower U i j - traceK U * U (.inl (1 : Fin 2)) i j +
        2 * squareK U i j + Lambda * U (.inl (0 : Fin 2)) i j := by
  simpa only [rhs, ricciJet, map_zero, matrix_zero_apply, add_zero] using!
    (rhs_components Lambda U (0 : Gradient)).2.1 i j

private theorem rhs0_P (Lambda : ℂ) (U : State) (a i j : SpatialIndex) :
    rhs0 Lambda U (.inr a) i j = 0 := rfl

private theorem lower_gamma (Lambda : ℂ) (U : State) (i j : SpatialIndex) :
    lowerLinear Lambda U (.inl (0 : Fin 2)) i j = 2 * U (.inl (1 : Fin 2)) i j := by
  change (Fin.cases (motive := fun _ : Fin 2 => State →L[ℂ] ℂ)
    ((2 : ℂ) • entry (.inl (1 : Fin 2)) i j)
    (fun _ : Fin 1 => Lambda • entry (.inl (0 : Fin 2)) i j) (0 : Fin 2)) U = _
  rw [Fin.cases_zero]
  rfl

private theorem lower_K (Lambda : ℂ) (U : State) (i j : SpatialIndex) :
    lowerLinear Lambda U (.inl (1 : Fin 2)) i j = Lambda * U (.inl (0 : Fin 2)) i j := by
  change (Fin.cases (motive := fun _ : Fin 2 => State →L[ℂ] ℂ)
    ((2 : ℂ) • entry (.inl (1 : Fin 2)) i j)
    (fun _ : Fin 1 => Lambda • entry (.inl (0 : Fin 2)) i j) (1 : Fin 2)) U = _
  rw [fin2_one, Fin.cases_succ]
  rfl

private theorem lower_P (Lambda : ℂ) (U : State) (a i j : SpatialIndex) :
    lowerLinear Lambda U (.inr a) i j = 0 := rfl

private theorem flat_metricJet : metricJetCLM flatState = flatJet := by
  apply Prod.ext
  · rfl
  · funext a i j
    rfl

private theorem flat_drift (a : SpatialIndex) : metricDriftCLM a flatState = 0 := by
  apply Prod.ext <;> rfl

private theorem flat_det : (flatState (.inl (0 : Fin 2))).det ≠ 0 := by
  rw [flat_gamma, Matrix.det_one]
  exact one_ne_zero

private theorem connectionLinear_apply (V : MetricJet) (i j k : SpatialIndex) :
    connectionLinear i j k V = (V.2 i j k + V.2 j i k - V.2 k i j) / 2 := by
  change (1 / 2 : ℂ) * (V.2 i j k + V.2 j i k - V.2 k i j) = _
  ring

private theorem connection_flat (i j k : SpatialIndex) :
    connectionCoefficient i j k flatJet = 0 := by
  simp only [connectionCoefficient, flatJet, spatialJet_zero_apply, zero_add, sub_zero,
    zero_div, mul_zero, Finset.sum_const_zero]

private theorem connectionLinear_flat (i j k : SpatialIndex) :
    connectionLinear i j k flatJet = 0 := by
  rw [connectionLinear_apply]
  simp only [flatJet, spatialJet_zero_apply, zero_add, sub_zero, zero_div]

private def jetLine (V : MetricJet) (z : ℂ) : MetricJet := flatJet + z • V
private def stateLine (V : State) (z : ℂ) : State := flatState + z • V

private theorem jetLine_zero (V : MetricJet) : jetLine V 0 = flatJet := by
  simp only [jetLine, zero_smul, add_zero]

private theorem stateLine_zero (V : State) : stateLine V 0 = flatState := by
  simp only [stateLine, zero_smul, add_zero]

private theorem jetLine_derivative (V : MetricJet) : HasDerivAt (jetLine V) V 0 :=
  DirectionalDerivatives.hasDerivAt_affine_line flatJet V

private theorem stateLine_derivative (V : State) : HasDerivAt (stateLine V) V 0 :=
  DirectionalDerivatives.hasDerivAt_affine_line flatState V

private theorem stateLine_analytic (V : State) : AnalyticAt ℂ (stateLine V) 0 := by
  exact analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)

private theorem connection_line (V : MetricJet) (i j k : SpatialIndex) :
    HasDerivAt (fun z : ℂ => connectionCoefficient i j k (jetLine V z))
      (connectionLinear i j k V) 0 := by
  have hi (l : SpatialIndex) : HasDerivAt
      (fun z : ℂ => ((jetLine V z).1)⁻¹ k l)
      (fderiv ℂ (fun w : MetricJet => w.1⁻¹ k l) flatJet V) 0 := by
    simpa only [Function.comp_apply] using!
      (AnalyticMatrixInverse.analyticAt_inverse_component
        (fun w : MetricJet => w.1) (fun a b => (metricEntry a b).analyticAt flatJet)
        (by simp [flatJet]) k l).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
          0 (jetLine_derivative V) (jetLine_zero V).symm
  have hp (l : SpatialIndex) : HasDerivAt
      (fun z : ℂ => connectionLinear i j l (jetLine V z)) (connectionLinear i j l V) 0 := by
    simpa only [Function.comp_apply] using!
      (connectionLinear i j l).hasFDerivAt.comp_hasDerivAt 0 (jetLine_derivative V)
  have hh := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => (hi l).fun_mul (hp l))
  have he : (fun z : ℂ => connectionCoefficient i j k (jetLine V z)) =
      (fun z : ℂ => ∑ l : SpatialIndex,
        ((jetLine V z).1)⁻¹ k l * connectionLinear i j l (jetLine V z)) := by
    funext z
    simp only [connectionCoefficient, connectionLinear_apply]
  rw [he]
  apply hh.congr_deriv
  simp only [jetLine_zero, connectionLinear_flat, mul_zero, zero_add]
  change (∑ l : SpatialIndex, (1 : SpatialMatrix)⁻¹ k l * connectionLinear i j l V) = _
  rw [_root_.inv_one]
  simp [Matrix.one_apply]

/-- Genuine Frechet derivative of the actual ordinary-inverse connection.
Derivative-of-inverse terms vanish because the first-jet factor is zero. -/
theorem connection_hasFDerivAt_flat (i j k : SpatialIndex) :
    HasFDerivAt (connectionCoefficient i j k) (connectionLinear i j k) flatJet := by
  have ha : AnalyticAt ℂ (connectionCoefficient i j k) flatJet :=
    analyticAt_connectionCoefficient flatJet (by simp [flatJet]) i j k
  have h := ha.differentiableAt.hasFDerivAt
  have he : fderiv ℂ (connectionCoefficient i j k) flatJet = connectionLinear i j k := by
    apply ContinuousLinearMap.ext
    intro V
    exact (h.comp_hasDerivAt_of_eq 0 (jetLine_derivative V)
      (jetLine_zero V).symm).unique (connection_line V i j k)
  exact h.congr_fderiv he

private theorem connection_fderiv_flat (i j k : SpatialIndex) :
    fderiv ℂ (connectionCoefficient i j k) flatJet = connectionLinear i j k :=
  (connection_hasFDerivAt_flat i j k).fderiv

private theorem connection_zero_on_drift (V : State) (a i j k : SpatialIndex) :
    (connectionLinear i j k).toLinearMap (metricDriftCLM a V) = 0 := by
  change connectionLinear i j k (metricDriftCLM a V) = 0
  rw [connectionLinear_apply]
  have hzero : (metricDriftCLM a V).2 = (0 : SpatialIndex → SpatialMatrix) := rfl
  rw [hzero]
  simp only [spatialJet_zero_apply, zero_add, sub_zero, zero_div]

private theorem lower_connection_line (V : State) (a i j k : SpatialIndex) :
    HasDerivAt (fun z : ℂ =>
      fderiv ℂ (connectionCoefficient i j k) (metricJetCLM (stateLine V z))
        (metricDriftCLM a (stateLine V z))) 0 0 := by
  let : NormedAddCommGroup (MetricJet →L[ℂ] ℂ) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℂ (MetricJet →L[ℂ] ℂ) := ContinuousLinearMap.toNormedSpace
  have hj : AnalyticAt ℂ (fun z : ℂ => metricJetCLM (stateLine V z)) 0 :=
    (metricJetCLM.analyticAt (stateLine V 0)).comp (f := stateLine V) (stateLine_analytic V)
  have hc : AnalyticAt ℂ (fun z : ℂ =>
      fderiv ℂ (connectionCoefficient i j k) (metricJetCLM (stateLine V z))) 0 := by
    have h : AnalyticAt ℂ (fderiv ℂ (connectionCoefficient i j k))
        (metricJetCLM (stateLine V 0)) := by
      simpa only [stateLine_zero, flat_metricJet] using!
        (analyticAt_connectionCoefficient flatJet (by simp [flatJet]) i j k).fderiv
    exact h.comp (f := fun z : ℂ => metricJetCLM (stateLine V z)) hj
  have hd : HasDerivAt (fun z : ℂ => metricDriftCLM a (stateLine V z))
      (metricDriftCLM a V) 0 := by
    simpa only [Function.comp_apply] using!
      (metricDriftCLM a).hasFDerivAt.comp_hasDerivAt 0 (stateLine_derivative V)
  have hh := hc.differentiableAt.hasDerivAt.clm_apply hd
  -- Keep the raw CLM's type parameters attached to the term. Rewriting the
  -- whole clm_apply derivative goal can choose a different CoeFun instance.
  let D := deriv (fun z : ℂ => fderiv ℂ (connectionCoefficient i j k)
      (metricJetCLM (stateLine V z))) 0
  have hDrift : metricDriftCLM a (stateLine V 0) = (0 : MetricJet) :=
    (congrArg (fun U : State => metricDriftCLM a U) (stateLine_zero V)).trans (flat_drift a)
  have hLeft : D.toLinearMap (metricDriftCLM a (stateLine V 0)) = 0 :=
    (congrArg (fun p : MetricJet => D.toLinearMap p) hDrift).trans
      (map_zero D.toLinearMap)
  have hJet : metricJetCLM (stateLine V 0) = flatJet :=
    (congrArg (fun U : State => metricJetCLM U) (stateLine_zero V)).trans flat_metricJet
  have hAt : fderiv ℂ (connectionCoefficient i j k)
      (metricJetCLM (stateLine V 0)) = connectionLinear i j k :=
    (congrArg (fun p : MetricJet => fderiv ℂ (connectionCoefficient i j k) p) hJet).trans
      (connection_fderiv_flat i j k)
  have hRight : (fderiv ℂ (connectionCoefficient i j k)
      (metricJetCLM (stateLine V 0))).toLinearMap (metricDriftCLM a V) = 0 :=
    (congrArg (fun A : MetricJet →L[ℂ] ℂ => A.toLinearMap (metricDriftCLM a V)) hAt).trans
      (connection_zero_on_drift V a i j k)
  have hScalar : D.toLinearMap (metricDriftCLM a (stateLine V 0)) +
      (fderiv ℂ (connectionCoefficient i j k)
        (metricJetCLM (stateLine V 0))).toLinearMap (metricDriftCLM a V) = 0 := by
    calc
      _ = (0 : ℂ) + 0 := congrArg₂ (fun u v : ℂ => u + v) hLeft hRight
      _ = 0 := zero_add 0
  apply hh.congr_deriv
  simpa only [D] using! hScalar

private theorem coefficient_line (V : State) (i j k : SpatialIndex) :
    HasDerivAt (fun z : ℂ => connectionCoefficient i j k (metricJetCLM (stateLine V z)))
      (connectionLinear i j k (metricJetCLM V)) 0 := by
  simpa only [Function.comp_apply] using!
    (connection_hasFDerivAt_flat i j k).comp_hasDerivAt_of_eq 0
      (metricJetCLM.hasFDerivAt.comp_hasDerivAt 0 (stateLine_derivative V))
      (by simp only [Function.comp_def, stateLine_zero, flat_metricJet])

private theorem ricciLower_line (V : State) (i j : SpatialIndex) :
    HasDerivAt (fun z : ℂ => ricciLower (stateLine V z) i j) 0 0 := by
  have hp (a n : SpatialIndex) : HasDerivAt (fun z : ℂ =>
      connectionCoefficient a n a (metricJetCLM (stateLine V z)) *
        connectionCoefficient i j n (metricJetCLM (stateLine V z)) -
      connectionCoefficient i n a (metricJetCLM (stateLine V z)) *
        connectionCoefficient a j n (metricJetCLM (stateLine V z))) 0 0 := by
    have h := ((coefficient_line V a n a).fun_mul (coefficient_line V i j n)).fun_sub
      ((coefficient_line V i n a).fun_mul (coefficient_line V a j n))
    simpa only [stateLine_zero, flat_metricJet, connection_flat, zero_mul, mul_zero,
      add_zero, sub_zero] using! h
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
    ((lower_connection_line V a i j a).fun_sub (lower_connection_line V i a j a)).fun_add
      (HasDerivAt.fun_sum (u := Finset.univ) (fun n _ => hp a n)))
  simpa only [ricciLower, sub_zero, zero_add, Finset.sum_const_zero] using! h

private theorem entry_line (V : State) (r : Row) (i j : SpatialIndex) :
    HasDerivAt (fun z : ℂ => stateLine V z r i j) (V r i j) 0 := by
  simpa only [Function.comp_apply, entry_apply] using!
    (entry r i j).hasFDerivAt.comp_hasDerivAt 0 (stateLine_derivative V)

private theorem inverse_line (V : State) (i j : SpatialIndex) :
    DifferentiableAt ℂ (fun z : ℂ => ((stateLine V z) (.inl (0 : Fin 2)))⁻¹ i j) 0 := by
  have hi := AnalyticMatrixInverse.analyticAt_inverse_component
    (fun U : State => U (.inl (0 : Fin 2)))
    (fun a b => (entry (.inl (0 : Fin 2)) a b).analyticAt flatState) flat_det i j
  have hi' : AnalyticAt ℂ (fun U : State => (U (.inl (0 : Fin 2)))⁻¹ i j)
      (stateLine V 0) := by simpa only [stateLine_zero] using hi
  exact (hi'.comp (f := stateLine V) (stateLine_analytic V)).differentiableAt

private theorem traceK_line (V : State) :
    DifferentiableAt ℂ (fun z : ℂ => traceK (stateLine V z)) 0 := by
  unfold traceK
  apply DifferentiableAt.fun_sum
  intro i _
  apply DifferentiableAt.fun_sum
  intro j _
  exact (inverse_line V i j).fun_mul (entry_line V (.inl (1 : Fin 2)) i j).differentiableAt

private theorem squareK_line (V : State) (i j : SpatialIndex) :
    HasDerivAt (fun z : ℂ => squareK (stateLine V z) i j) 0 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
      (((entry_line V (.inl (1 : Fin 2)) i k).fun_mul
        (inverse_line V k l).hasDerivAt).fun_mul (entry_line V (.inl (1 : Fin 2)) l j))))
  simpa only [squareK, stateLine_zero, flat_K, matrix_zero_apply,
    zero_mul, mul_zero, zero_add, Finset.sum_const_zero] using! h

private theorem rhs0_entry_line (Lambda : ℂ) (V : State) (r : Row) (i j : SpatialIndex) :
    HasDerivAt (fun z : ℂ => rhs0 Lambda (stateLine V z) r i j)
      (lowerLinear Lambda V r i j) 0 := by
  cases r with
  | inl b =>
    fin_cases b
    · change HasDerivAt
        (fun z : ℂ => rhs0 Lambda (stateLine V z) (.inl (0 : Fin 2)) i j)
        (lowerLinear Lambda V (.inl (0 : Fin 2)) i j) 0
      simpa only [rhs0_gamma, lower_gamma] using!
        (entry_line V (.inl (1 : Fin 2)) i j).const_mul (2 : ℂ)
    · have ht := (traceK_line V).hasDerivAt.fun_mul
        (entry_line V (.inl (1 : Fin 2)) i j)
      have ht0 : HasDerivAt (fun z : ℂ => traceK (stateLine V z) *
          stateLine V z (.inl (1 : Fin 2)) i j) 0 0 := by
        simpa only [stateLine_zero, traceK_flat, flat_K, matrix_zero_apply,
          mul_zero, zero_mul, zero_add] using! ht
      have h := (((ricciLower_line V i j).fun_neg.fun_sub ht0).fun_add
        ((squareK_line V i j).const_mul (2 : ℂ))).fun_add
          ((entry_line V (.inl (0 : Fin 2)) i j).const_mul Lambda)
      change HasDerivAt
        (fun z : ℂ => rhs0 Lambda (stateLine V z) (.inl (1 : Fin 2)) i j)
        (lowerLinear Lambda V (.inl (1 : Fin 2)) i j) 0
      simpa only [rhs0_K, lower_K, neg_zero, sub_zero, mul_zero, zero_add] using! h
  | inr a =>
    simpa only [rhs0_P, lower_P] using! hasDerivAt_const (0 : ℂ) (0 : ℂ)

private theorem state_derivative_of_entries
    (f : ℂ → State) (V : State)
    (h : ∀ r i j, HasDerivAt (fun z : ℂ => f z r i j) (V r i j) 0) :
    HasDerivAt f V 0 := by
  change HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℂ V) 0
  apply hasFDerivAt_pi'.mpr
  intro r
  apply hasFDerivAt_pi'.mpr
  intro i
  apply hasFDerivAt_pi'.mpr
  intro j
  change HasDerivAt (fun z : ℂ => f z r i j) (V r i j) 0
  exact h r i j

/-- No derivative witness input:all 45 rows of the lower RHS are computed. -/
theorem rhs0_hasFDerivAt_flat (Lambda : ℂ) :
    HasFDerivAt (rhs0 Lambda) (lowerLinear Lambda) flatState := by
  have ha : AnalyticAt ℂ (rhs0 Lambda) flatState :=
    ((analyticAt_coefficients (Lambda, flatState) flat_det).1).comp
      (f := fun U : State => (Lambda, U)) (analyticAt_const.prod analyticAt_id)
  have h := ha.differentiableAt.hasFDerivAt
  have he : fderiv ℂ (rhs0 Lambda) flatState = lowerLinear Lambda := by
    apply ContinuousLinearMap.ext
    intro V
    have hLine : HasDerivAt (fun z : ℂ => rhs0 Lambda (stateLine V z))
        (fderiv ℂ (rhs0 Lambda) flatState V) 0 := by
      simpa only [Function.comp_apply] using!
        h.comp_hasDerivAt_of_eq 0 (stateLine_derivative V) (stateLine_zero V).symm
    exact hLine.unique (state_derivative_of_entries _ _ (rhs0_entry_line Lambda V))
  exact h.congr_fderiv he

/-- Finite point formula for the SAME actual highestCLM at flat gamma. -/
theorem highestCLM_flat (W : Gradient) :
    (∀ i j, highestCLM flatState W (.inl (0 : Fin 2)) i j = 0) ∧
    (∀ i j, highestCLM flatState W (.inl (1 : Fin 2)) i j = -flatRicci W i j) ∧
    (∀ a i j, highestCLM flatState W (.inr a) i j =
      2 * W a (.inl (1 : Fin 2)) i j) := by
  have hr (i j : SpatialIndex) : ricciHighestCLM flatState W i j = flatRicci W i j := by
    rw [ricciHighest_apply]
    simp only [flat_metricJet, connection_fderiv_flat, connectionLinear_apply,
      highestInputCLM, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, flatRicci]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rfl
  · intro i j
    change -(ricciHighestCLM flatState W i j) = _
    rw [hr]
  · intro a i j
    rfl

/-- Literal row formula for the actual Frechet derivative operator.
At Lambda=0 the K row is MINUS the linear spatial Ricci above. -/
theorem linearRhs_components (Lambda : ℂ) (V : State) (W : Gradient) :
    (∀ i j, linearRhs Lambda (V, W) (.inl (0 : Fin 2)) i j =
      2 * V (.inl (1 : Fin 2)) i j) ∧
    (∀ i j, linearRhs Lambda (V, W) (.inl (1 : Fin 2)) i j =
      -flatRicci W i j + Lambda * V (.inl (0 : Fin 2)) i j) ∧
    (∀ a i j, linearRhs Lambda (V, W) (.inr a) i j =
      2 * W a (.inl (1 : Fin 2)) i j) := by
  have hh := highestCLM_flat W
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change 2 * V (.inl (1 : Fin 2)) i j +
      highestCLM flatState W (.inl (0 : Fin 2)) i j = _
    rw [hh.1, add_zero]
  · intro i j
    change Lambda * V (.inl (0 : Fin 2)) i j +
      highestCLM flatState W (.inl (1 : Fin 2)) i j = _
    rw [hh.2.1, add_comm]
  · intro a i j
    change 0 + highestCLM flatState W (.inr a) i j = _
    rw [zero_add, hh.2.2]

private theorem rhs_line (Lambda : ℂ) (V : State) (W : Gradient) :
    HasDerivAt (fun z : ℂ => rhs Lambda (stateLine V z) (z • W))
      (lowerLinear Lambda V + highestCLM flatState W) 0 := by
  have h0 : HasDerivAt (fun z : ℂ => rhs0 Lambda (stateLine V z))
      (lowerLinear Lambda V) 0 := by
    simpa only [Function.comp_apply] using!
      (rhs0_hasFDerivAt_flat Lambda).comp_hasDerivAt_of_eq
        0 (stateLine_derivative V) (stateLine_zero V).symm
  have hA : AnalyticAt ℂ (fun z : ℂ => highestCLM (stateLine V z) W) 0 := by
    have hc : AnalyticAt ℂ (fun p : ℂ × State => highestCLM p.2 W)
        (Lambda, stateLine V 0) := by
      simpa only [stateLine_zero] using
        (analyticAt_coefficients (Lambda, flatState) flat_det).2 W
    exact hc.comp (f := fun z : ℂ => (Lambda, stateLine V z))
      (analyticAt_const.prod (stateLine_analytic V))
  have hid : HasDerivAt (fun z : ℂ => z) (1 : ℂ) (0 : ℂ) := hasDerivAt_id 0
  have hTop := hid.fun_smul hA.differentiableAt.hasDerivAt
  have hZ : HasDerivAt (fun z : ℂ => z • highestCLM (stateLine V z) W)
      (highestCLM flatState W) 0 := by
    simpa only [stateLine_zero, zero_smul, one_smul, zero_add] using! hTop
  have hTop0 : HasDerivAt (fun z : ℂ => highestCLM (stateLine V z) (z • W))
      (highestCLM flatState W) 0 := by
    simpa only [map_smul] using! hZ
  simpa only [rhs] using! h0.fun_add hTop0

/-- Full actual RHS Frechet derivative at fixed Lambda and gradient0.
No derivative of the highest coefficient survives its zero gradient factor. -/
theorem rhs_hasFDerivAt_flat (Lambda : ℂ) :
    HasFDerivAt (fun z : State × Gradient => rhs Lambda z.1 z.2)
      (linearRhs Lambda) (flatState, 0) := by
  let J : State × Gradient → Joint := fun z => ((Lambda, z.1), z.2)
  have hJ : AnalyticAt ℂ J (flatState, 0) :=
    (analyticAt_const.prod analyticAt_fst).prod analyticAt_snd
  have hR : AnalyticAt ℂ (fun w : Joint => rhs w.1.1 w.1.2 w.2) (J (flatState, 0)) :=
    analyticAt_rhs (J (flatState, 0)) flat_det
  have ha : AnalyticAt ℂ (fun z : State × Gradient => rhs Lambda z.1 z.2)
      (flatState, 0) := by
    simpa only [J, Function.comp_apply] using! hR.comp (f := J) hJ
  have h := ha.differentiableAt.hasFDerivAt
  have he : fderiv ℂ (fun z : State × Gradient => rhs Lambda z.1 z.2)
      (flatState, 0) = linearRhs Lambda := by
    apply ContinuousLinearMap.ext
    intro V
    have hh := h.comp_hasDerivAt_of_eq 0
      (DirectionalDerivatives.hasDerivAt_affine_line (flatState, (0 : Gradient)) V)
      (by simp)
    change HasDerivAt (fun z : ℂ =>
      rhs Lambda (((flatState, (0 : Gradient)) + z • V).1)
        (((flatState, (0 : Gradient)) + z • V).2)) _ 0 at hh
    have hh' : HasDerivAt (fun z : ℂ => rhs Lambda (stateLine V.1 z) (z • V.2))
        (fderiv ℂ (fun z : State × Gradient => rhs Lambda z.1 z.2) (flatState, 0) V) 0 := by
      simpa only [Function.comp_apply, stateLine, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, zero_add] using! hh
    simpa only [linearRhs, _root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] using!
        hh'.unique (rhs_line Lambda V.1 V.2)
  exact h.congr_fderiv he

private theorem symmetrizer_flat : symmetrizer flatState = flatState := by
  apply (symmetrizer_properties flatState).2.2.mpr
  intro r i j
  cases r with
  | inl b =>
    fin_cases b
    · change flatState (.inl (0 : Fin 2)) i j = flatState (.inl (0 : Fin 2)) j i
      rw [flat_gamma]
      simp only [Matrix.one_apply, eq_comm]
    · change flatState (.inl (1 : Fin 2)) i j = flatState (.inl (1 : Fin 2)) j i
      simp only [flat_K, matrix_zero_apply]
  | inr a => simp only [flat_P, matrix_zero_apply]

/-- The SAME actual projected RHS,including all input/output projections. -/
theorem projectedRhs_hasFDerivAt_flat (Lambda : ℂ) :
    HasFDerivAt (fun z : State × Gradient => projectedRhs Lambda z.1 z.2)
      (projectedLinearRhs Lambda) (flatState, 0) := by
  let Q : (State × Gradient) →L[ℂ] (State × Gradient) :=
    (symmetrizer.comp (ContinuousLinearMap.fst ℂ State Gradient)).prod
      (gradientSymmetrizer.comp (ContinuousLinearMap.snd ℂ State Gradient))
  have hQ : Q (flatState, 0) = (flatState, 0) := by
    change (symmetrizer flatState, gradientSymmetrizer 0) = _
    rw [symmetrizer_flat, map_zero]
  have hr : HasFDerivAt (fun z : State × Gradient => rhs Lambda z.1 z.2)
      (linearRhs Lambda) (Q (flatState, 0)) := by
    rw [hQ]
    exact rhs_hasFDerivAt_flat Lambda
  have hR := hr.comp (flatState, (0 : Gradient)) Q.hasFDerivAt
  have h := symmetrizer.hasFDerivAt.comp (flatState, (0 : Gradient)) hR
  have he : (fun z : State × Gradient => projectedRhs Lambda z.1 z.2) =
      (fun z : State × Gradient => symmetrizer (rhs Lambda (Q z).1 (Q z).2)) := by
    funext z
    exact projectedRhs_eq Lambda z.1 z.2
  rw [he]
  simpa only [Function.comp_apply, projectedLinearRhs, Q] using! h

/-- Projection is complex-linear averaging with transpose,not Hermitian
conjugation,and remains present even for independent nonholonomic jets. -/
theorem projectedLinearRhs_component (Lambda : ℂ) (V : State) (W : Gradient)
    (r : Row) (i j : SpatialIndex) :
    projectedLinearRhs Lambda (V, W) r i j =
      (linearRhs Lambda (symmetrizer V, gradientSymmetrizer W) r i j +
        linearRhs Lambda (symmetrizer V, gradientSymmetrizer W) r j i) / 2 := by
  change symmetrizer (linearRhs Lambda (symmetrizer V, gradientSymmetrizer W)) r i j = _
  exact symmetrizer_apply _ r i j

end ProjectiveTwistorEinsteinGerms.ActualGaussianFlatRHSVariation


namespace ProjectiveTwistorEinsteinGerms.ActualSelectedInitialStateAmplitudeVariation

set_option autoImplicit false

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection
open ActualConstraintPrincipal ActualConstraintJets ActualConstraintFirstOrderIntegrability
open ActualGaussianFirstOrderSystem ActualSelectedInitialDataAmplitudeVariation
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private abbrev Param (N : Nat) := ActualFiniteWaveConstraintData.FiniteParameters N × ℂ

private def amplitudeCLM (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    ℂ →L[ℂ] ActualFiniteWaveConstraintData.FiniteParameters N :=
  ContinuousLinearMap.pi (fun j => w j • ContinuousLinearMap.id ℂ ℂ)

private theorem amplitude_apply (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (s : ℂ) :
    amplitudeCLM N w s = s • w := by
  funext j
  simp [amplitudeCLM, smul_eq_mul, mul_comm]

private def selectedCLM (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    CoefficientBase ℂ →L[ℂ] CoefficientBase (Param N) :=
  (((amplitudeCLM N w).comp (ContinuousLinearMap.fst ℂ ℂ Point)).prod
    (0 : CoefficientBase ℂ →L[ℂ] ℂ)).prod (ContinuousLinearMap.snd ℂ ℂ Point)

private theorem selected_apply (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (v : CoefficientBase ℂ) :
    selectedCLM N w v = ((v.1 • w, 0), v.2) := by
  change ((amplitudeCLM N w v.1, (0 : ℂ)), v.2) = _
  rw [amplitude_apply]

/-- This is derivative congruence ONLY on plane-preserving spatial lines,
not differentiation of a time0 value identity in the Gaussian-time direction. -/
private theorem slice_partial_congr {f g : Point → ℂ} {y : SpatialPoint}
    (h : (fun z => f (slicePoint 0 z)) =ᶠ[𝓝 y] (fun z => g (slicePoint 0 z)))
    (a : SpatialIndex) :
    spatialPartial a f (slicePoint 0 y) = spatialPartial a g (slicePoint 0 y) := by
  let L : ℂ → SpatialPoint := fun t j => y j + if j = a then t else 0
  have hL : Tendsto L (𝓝 (0 : ℂ)) (𝓝 y) := by
    have hCont : Continuous L := by
      apply continuous_pi
      intro j
      by_cases hj : j = a
      · have hc : Continuous (fun t : ℂ => y j + t) := continuous_const.add continuous_id
        simpa only [L, hj, ite_true] using hc
      · have hc : Continuous (fun _t : ℂ => y j) := continuous_const
        simpa only [L, ite_eq_right hj, add_zero] using hc
    have hz : L 0 = y := by funext j; simp [L]
    simpa only [hz] using (hCont.continuousAt (x := (0 : ℂ))).tendsto
  have hLine := h.comp_tendsto hL
  have he :
      (fun t : ℂ => f (shift (slicePoint 0 y) (chartIndex a.succ) t)) =ᶠ[𝓝 0]
      (fun t : ℂ => g (shift (slicePoint 0 y) (chartIndex a.succ) t)) := by
    filter_upwards [hLine] with t ht
    change f (slicePoint 0 (L t)) = g (slicePoint 0 (L t)) at ht
    simpa only [L, slicePoint_spatial_shift] using ht
  exact he.deriv_eq

/-- The actual mixedpartial transports a computed VALUE derivative germ
to the derivative of every actual stored spatial jet. -/
private theorem mixed_spatial_variation {F : CoefficientBase ℂ → ℂ} {A : Point → ℂ}
    {y : SpatialPoint} (hF : AnalyticAt ℂ F (0, slicePoint 0 y))
    (hV : (fun z : SpatialPoint => deriv (fun s : ℂ => F (s, slicePoint 0 z)) 0)
      =ᶠ[𝓝 y] (fun z => A (slicePoint 0 z))) (a : SpatialIndex) :
    HasDerivAt (fun s : ℂ => spatialPartial a (fun x => F (s, x)) (slicePoint 0 y))
      (spatialPartial a A (slicePoint 0 y)) 0 := by
  have hA : AnalyticAt ℂ
      (fun s : ℂ => spatialPartial a (fun x => F (s, x)) (slicePoint 0 y)) 0 :=
    (analyticAt_joint_spatialPartial hF a).comp (f := fun s : ℂ => (s, slicePoint 0 y))
      (analyticAt_id.prod analyticAt_const)
  have hcomm :
      deriv (fun s : ℂ => spatialPartial a (fun x => F (s, x)) (slicePoint 0 y)) 0 =
        spatialPartial a (fun x => deriv (fun s : ℂ => F (s, x)) 0) (slicePoint 0 y) := by
    simpa only [OrderedWaveJets.orderedPartial, spatialPartial, chartPartial] using
      JointPartials.deriv_orderedPartial [chartIndex a.succ] hF
  apply hA.differentiableAt.hasDerivAt.congr_deriv
  rw [hcomm]
  exact slice_partial_congr hV a

/-- ALL45 actual initial rows:gamma9=A,K9=B,P27=actual spatial partial A.
The conclusion is a State-valued HasDerivAt in the original Pi norm,for
each fixed w on a Gaussian time0 spatial germ. Lambda is held exactly0.
This theorem does not select another VC/VG or assume any derivative jet. -/
theorem same_selected_initial_state_variation (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → ActualGaussianFiniteCKAdapter.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    ∀ᶠ y : SpatialPoint in 𝓝 0,
      HasDerivAt (fun s : ℂ =>
        actualState (initialMetric N VC (s • w, 0))
          (initialExtrinsic N VC (s • w, 0)) (slicePoint 0 y))
        (actualState
          (ActualTTConstraintSeed.aVariation N
            (ActualFiniteWaveConstraintData.amplitudeIsometry N w))
          (ActualTTConstraintSeed.bVariation N
            (ActualFiniteWaveConstraintData.amplitudeIsometry N w)) (slicePoint 0 y)) 0 := by
  let UC := ActualConstraintJointLambdaSolution.jointState
    (ActualFiniteWaveConstraintData.parameterCount N) 0 0 VC
  let phi := recoveredPhi UC
  let c : CoefficientBase (Param N) := ((0, 0), 0)
  let A := ActualTTConstraintSeed.aVariation N
    (ActualFiniteWaveConstraintData.amplitudeIsometry N w)
  have hContract0 := hContract
  obtain ⟨_hUC, _hX, hp, _hFlow, _hData, _hRows, _hSpatial, _hGPlane, _hCPlane⟩ := hContract0
  have hVar := same_selected_initial_data_variation N rB VC r VG hr hContract w
  have hD :
      (fun y : SpatialPoint => (fun i j : SpatialIndex =>
        deriv (fun s : ℂ => initialMetric N VC (s • w, 0) (slicePoint 0 y) i j) 0))
        =ᶠ[𝓝 0] (fun y => A (slicePoint 0 y)) := by
    filter_upwards [hVar] with y hy
    funext i j
    exact (hy.1 i j).deriv
  have hT : Tendsto (fun y : SpatialPoint => ((0 : Param N), slicePoint 0 y))
      (𝓝 0) (𝓝 c) := by
    have hC : Continuous (fun y : SpatialPoint => ((0 : Param N), slicePoint 0 y)) :=
      continuous_const.prodMk
        (gaussianPointCLM.continuous.comp (continuous_const.prodMk continuous_id))
    have hz : ((0 : Param N), slicePoint 0 (0 : SpatialPoint)) = c := by
      change ((0 : Param N), gaussianPointCLM (0, (0 : SpatialPoint))) = c
      rw [show gaussianPointCLM (0, (0 : SpatialPoint)) = (0 : Point) from map_zero _]
      rfl
    simpa only [hz] using hC.tendsto (0 : SpatialPoint)
  have hDN : ∀ᶠ y : SpatialPoint in 𝓝 0,
      ((0, 0), slicePoint 0 y) ∈ Metric.ball c r :=
    hT.eventually (Metric.ball_mem_nhds c hr)
  filter_upwards [hVar, hD.eventuallyEq_nhds, hDN] with y hy hdy hDomain
  let x := slicePoint 0 y
  have hpLine : AnalyticAt ℂ
      (fun v : CoefficientBase ℂ => phi (v.1 • w, 0) v.2) (0, x) := by
    have he : selectedCLM N w (0, x) = ((0, 0), x) := by
      simp only [selected_apply, zero_smul]
    simpa only [Function.comp_def, selected_apply] using
      (hp _ hDomain).comp_of_eq ((selectedCLM N w).analyticAt (0, x)) he
  have hMLine (i j : SpatialIndex) : AnalyticAt ℂ
      (fun v : CoefficientBase ℂ =>
        ActualFiniteWaveConstraintData.Mbar N (v.1 • w) v.2 i j) (0, x) := by
    let Q : CoefficientBase ℂ →L[ℂ]
        (ActualFiniteWaveConstraintData.FiniteParameters N × Point) :=
      ((amplitudeCLM N w).comp (ContinuousLinearMap.fst ℂ ℂ Point)).prod
        (ContinuousLinearMap.snd ℂ ℂ Point)
    have he : Q (0, x) = (0, x) := by
      change (amplitudeCLM N w 0, x) = (0, x)
      rw [map_zero]
    have h := ((ActualFiniteWaveConstraintData.selected_input_data N).1 (0, x) i j).comp_of_eq
      (Q.analyticAt (0, x)) he
    change AnalyticAt ℂ (fun v : CoefficientBase ℂ =>
      ActualFiniteWaveConstraintData.Mbar N (amplitudeCLM N w v.1) v.2 i j) (0, x) at h
    simpa only [amplitude_apply] using h
  have hGLine (i j : SpatialIndex) : AnalyticAt ℂ
      (fun v : CoefficientBase ℂ => initialMetric N VC (v.1 • w, 0) v.2 i j) (0, x) := by
    change AnalyticAt ℂ
      (fun v : CoefficientBase ℂ => phi (v.1 • w, 0) v.2 ^ 4 *
        ActualFiniteWaveConstraintData.Mbar N (v.1 • w) v.2 i j) (0, x)
    exact (hpLine.fun_pow 4).fun_mul (hMLine i j)
  have hP (a i j : SpatialIndex) : HasDerivAt
      (fun s : ℂ => spatialPartial a (fun z => initialMetric N VC (s • w, 0) z i j) x)
      (spatialPartial a (fun z => A z i j) x) 0 :=
    mixed_spatial_variation (hGLine i j)
      (hdy.mono (fun z hz => congrFun (congrFun hz i) j)) a
  change HasFDerivAt _ (ContinuousLinearMap.toSpanSingleton ℂ _) 0
  apply hasFDerivAt_pi'.mpr
  intro row
  apply hasFDerivAt_pi'.mpr
  intro i
  apply hasFDerivAt_pi'.mpr
  intro j
  change HasDerivAt
    (fun s : ℂ => actualState (initialMetric N VC (s • w, 0))
      (initialExtrinsic N VC (s • w, 0)) (slicePoint 0 y) row i j)
    (actualState (ActualTTConstraintSeed.aVariation N
      (ActualFiniteWaveConstraintData.amplitudeIsometry N w))
      (ActualTTConstraintSeed.bVariation N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N w)) (slicePoint 0 y) row i j) 0
  cases row with
  | inl b =>
    refine Fin.cases ?_ (fun b => ?_) b
    · simpa only [actualState, Fin.cases_zero] using! hy.1 i j
    · simpa only [actualState, Fin.cases_succ] using! hy.2 i j
  | inr a =>
    simpa only [actualState, spatialFirst, spatialPartial] using hP a i j

end ProjectiveTwistorEinsteinGerms.ActualSelectedInitialStateAmplitudeVariation


namespace ProjectiveTwistorEinsteinGerms.ActualTTGaussianLinearizedEquation

set_option autoImplicit false

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open ActualConstraintPrincipal ActualGaussianFirstOrderSystem ActualGaussianSymmetricRHS
open ActualGaussianFlatRHSVariation ActualTTGaussianWave DirectionalDerivatives
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- This actualState definition uses ONLY values and spatial derivatives.
No nonlinear connection,Ricci or inverse is evaluated at H or L. -/
def variationState (N : Nat) (w : ActualTTConstraintSeed.Parameters N) : Point → State :=
  actualState (H N w) (L N w)

def variationGradient (N : Nat) (w : ActualTTConstraintSeed.Parameters N) : Point → Gradient :=
  actualGradient (variationState N w)

private theorem chart_partial_fderiv {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Fin 4) :
    chartPartial a f x = fderiv ℂ f x (direction a) := by
  have hl : (fun t : ℂ => x + t • direction a) =
      (fun t => shift x (chartIndex a) t) := by
    funext t b
    by_cases hb : b = chartIndex a
    · subst b
      simp [direction, shift]
    · simp [direction, shift, hb]
  have h := line_deriv_eq_directional hf (direction a)
  have hfun : (fun t : ℂ => f (x + t • direction a)) =
      (fun t : ℂ => f (shift x (chartIndex a) t)) := by
    funext t
    exact congrArg f (congrFun hl t)
  rw [hfun] at h
  exact h

private theorem chart_line_derivative {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Fin 4) :
    HasDerivAt (fun z : ℂ => f (shift x (chartIndex a) z)) (chartPartial a f x) 0 := by
  have hf' : AnalyticAt ℂ f (shift x (chartIndex a) 0) := by
    simpa only [shift_zero] using hf
  exact (hf'.comp (FiniteWaveGeometry.analyticAt_shift x (chartIndex a))).differentiableAt.hasDerivAt

private theorem chart_sum {F : SpatialIndex → Point → ℂ} {x : Point}
    (hF : ∀ a, AnalyticAt ℂ (F a) x) (b : Fin 4) :
    chartPartial b (fun y => ∑ a : SpatialIndex, F a y) x =
      ∑ a : SpatialIndex, chartPartial b (F a) x :=
  (HasDerivAt.fun_sum (u := Finset.univ)
    (fun a _ => chart_line_derivative (hF a) b)).deriv

private theorem partial_sum {F : SpatialIndex → Point → ℂ} {x : Point}
    (hF : ∀ a, AnalyticAt ℂ (F a) x) (b : SpatialIndex) :
    spatialPartial b (fun y => ∑ a : SpatialIndex, F a y) x =
      ∑ a : SpatialIndex, spatialPartial b (F a) x := chart_sum hF b.succ

private theorem partial_sum_zero (F : SpatialIndex → Point → ℂ) (x : Point)
    (hF : ∀ a, AnalyticAt ℂ (F a) x)
    (hz : ∀ y, (∑ a : SpatialIndex, F a y) = 0) (b : SpatialIndex) :
    (∑ a : SpatialIndex, spatialPartial b (F a) x) = 0 := by
  rw [← partial_sum hF b,
    show (fun y => ∑ a : SpatialIndex, F a y) = (fun _ => (0 : ℂ)) from funext hz]
  simp only [spatialPartial, chartPartial, coordPartial, deriv_const]

private theorem chart_const_mul (c : ℂ) (f : Point → ℂ) (x : Point) (a : Fin 4) :
    chartPartial a (fun y => c * f y) x = c * chartPartial a f x :=
  WaveMetricGeometry.coordPartial_const_mul c f x (chartIndex a)

private theorem chart_commute {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a b : Fin 4) :
    chartPartial a (chartPartial b f) x = chartPartial b (chartPartial a f) x := by
  have he (c : Fin 4) : chartPartial c f =ᶠ[𝓝 x] directional (direction c) f :=
    hf.eventually_analyticAt.mono (fun y hy => chart_partial_fderiv hy c)
  rw [chart_partial_fderiv (analyticAt_chartPartial hf b) a,
    chart_partial_fderiv (analyticAt_chartPartial hf a) b]
  have hb := congrArg (fun D : Point →L[ℂ] ℂ => D (direction a)) (he b).fderiv_eq
  have ha := congrArg (fun D : Point →L[ℂ] ℂ => D (direction b)) (he a).fderiv_eq
  exact hb.trans ((directional_commute hf (direction a) (direction b)).trans ha.symm)

private theorem partial_commute {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a b : SpatialIndex) :
    spatialPartial a (spatialPartial b f) x = spatialPartial b (spatialPartial a f) x :=
  chart_commute hf a.succ b.succ

private theorem H_analytic (N : Nat) (w : ActualTTConstraintSeed.Parameters N)
    (x : Point) (i j : SpatialIndex) : AnalyticAt ℂ (fun y => H N w y i j) x :=
  ((analyticAt_H_L N (w, x) i j).1).comp (f := fun y : Point => (w, y))
    (analyticAt_const.prod analyticAt_id)

/-- SAME H/L lift is joint analytic in all complex wave coefficients and
the original Point;the P rows are actual spatial derivatives. -/
theorem analyticAt_variationState (N : Nat)
    (u : ActualTTConstraintSeed.Parameters N × Point) :
    AnalyticAt ℂ (fun v : ActualTTConstraintSeed.Parameters N × Point =>
      variationState N v.1 v.2) u := by
  apply AnalyticAt.pi
  intro r
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  cases r with
  | inl b =>
    refine Fin.cases ?_ (fun b => ?_) b
    · change AnalyticAt ℂ (fun v : ActualTTConstraintSeed.Parameters N × Point => H N v.1 v.2 i j) u
      exact (analyticAt_H_L N u i j).1
    · change AnalyticAt ℂ (fun v : ActualTTConstraintSeed.Parameters N × Point => L N v.1 v.2 i j) u
      exact (analyticAt_H_L N u i j).2
  | inr a =>
    change AnalyticAt ℂ (fun v : ActualTTConstraintSeed.Parameters N × Point =>
      spatialPartial a (fun y => H N v.1 y i j) v.2) u
    exact ActualConstraintJets.analyticAt_joint_spatialPartial
      (analyticAt_H_L N u i j).1 a

private theorem state_analytic (N : Nat) (w : ActualTTConstraintSeed.Parameters N)
    (x : Point) : AnalyticAt ℂ (variationState N w) x :=
  (analyticAt_variationState N (w, x)).comp (f := fun y : Point => (w, y))
    (analyticAt_const.prod analyticAt_id)

private theorem partial_state_entry {U : Point → State} {x : Point}
    (hU : AnalyticAt ℂ U x) (a : Fin 4) (r : Row) (i j : SpatialIndex) :
    chartPartial a (fun y => U y r i j) x = fderiv ℂ U x (direction a) r i j := by
  let E : State →L[ℂ] ℂ := entry r i j
  have hd : HasFDerivAt (fun y : Point => E (U y)) (E.comp (fderiv ℂ U x)) x :=
    E.hasFDerivAt.comp x hU.differentiableAt.hasFDerivAt
  have hScalar : AnalyticAt ℂ (fun y : Point => E (U y)) x :=
    (E.analyticAt (U x)).comp (f := U) hU
  calc
    _ = chartPartial a (fun y : Point => E (U y)) x := rfl
    _ = fderiv ℂ (fun y : Point => E (U y)) x (direction a) := chart_partial_fderiv hScalar a
    _ = _ := congrArg (fun D : Point →L[ℂ] ℂ => D (direction a)) hd.fderiv

private theorem gradient_entry (N : Nat) (w : ActualTTConstraintSeed.Parameters N)
    (x : Point) (a : SpatialIndex) (r : Row) (i j : SpatialIndex) :
    variationGradient N w x a r i j =
      spatialPartial a (fun y => variationState N w y r i j) x :=
  (partial_state_entry (state_analytic N w x) a.succ r i j).symm

/-- Actual spatial TT contraction of the SAME computed gradient. This is
derived from mixed partials and TT at every Point,not supplied as data. -/
theorem flatRicci_TT (N : Nat) (w : ActualTTConstraintSeed.Parameters N)
    (x : Point) (i j : SpatialIndex) :
    flatRicci (variationGradient N w x) i j =
      -(1 / 2 : ℂ) * (∑ a : SpatialIndex,
        spatialPartial a (spatialPartial a (fun y => H N w y i j)) x) := by
  let f : SpatialIndex → SpatialIndex → Point → ℂ := fun b c y => H N w y b c
  have hf (b c : SpatialIndex) (y : Point) : AnalyticAt ℂ (f b c) y := H_analytic N w y b c
  have hs (b c : SpatialIndex) : f b c = f c b :=
    funext (fun y => (symmetric_TT N w y).1 b c)
  have ht : ∀ y, (∑ a : SpatialIndex, f a a y) = 0 :=
    fun y => (symmetric_TT N w y).2.2.1
  have hd (b : SpatialIndex) : ∀ y,
      (∑ a : SpatialIndex, spatialPartial a (f a b) y) = 0 :=
    fun y => (symmetric_TT N w y).2.2.2.1 b
  have hdiv (b c : SpatialIndex) :
      (∑ a : SpatialIndex, spatialPartial c (spatialPartial a (f a b)) x) = 0 :=
    partial_sum_zero (fun a => spatialPartial a (f a b)) x
      (fun a => analytic_partial (hf a b x) a) (hd b) c
  have ht1 (y : Point) :
      (∑ a : SpatialIndex, spatialPartial j (f a a) y) = 0 :=
    partial_sum_zero (fun a => f a a) y (fun a => hf a a y) ht j
  have ht2 : (∑ a : SpatialIndex,
      spatialPartial i (spatialPartial j (f a a)) x) = 0 :=
    partial_sum_zero (fun a => spatialPartial j (f a a)) x
      (fun a => analytic_partial (hf a a x) j) ht1 i
  have hW (a b c e : SpatialIndex) :
      variationGradient N w x a (.inr b) c e =
        spatialPartial a (spatialPartial b (f c e)) x := by
    rw [gradient_entry]
    rfl
  have hterm (a : SpatialIndex) :
      ((spatialPartial a (spatialPartial i (f j a)) x +
          spatialPartial a (spatialPartial j (f i a)) x -
          spatialPartial a (spatialPartial a (f i j)) x) / 2 -
        (spatialPartial i (spatialPartial a (f j a)) x +
          spatialPartial i (spatialPartial j (f a a)) x -
          spatialPartial i (spatialPartial a (f a j)) x) / 2) =
      (1 / 2 : ℂ) *
        (spatialPartial j (spatialPartial a (f a i)) x +
          spatialPartial i (spatialPartial a (f a j)) x -
          spatialPartial a (spatialPartial a (f i j)) x -
          spatialPartial i (spatialPartial j (f a a)) x) := by
    rw [partial_commute (hf j a x) a i, hs i a,
      partial_commute (hf a i x) a j]
    ring
  simp only [flatRicci, hW]
  change (∑ a : SpatialIndex,
      ((spatialPartial a (spatialPartial i (f j a)) x +
          spatialPartial a (spatialPartial j (f i a)) x -
          spatialPartial a (spatialPartial a (f i j)) x) / 2 -
        (spatialPartial i (spatialPartial a (f j a)) x +
          spatialPartial i (spatialPartial j (f a a)) x -
          spatialPartial i (spatialPartial a (f a j)) x) / 2)) = _
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hdiv, ht2,
    zero_add, zero_sub]
  ring

private theorem state_symmetric (N : Nat) (w : ActualTTConstraintSeed.Parameters N)
    (x : Point) : SymmetricRows (variationState N w x) := by
  intro r i j
  cases r with
  | inl b =>
    refine Fin.cases ?_ (fun b => ?_) b
    · change H N w x i j = H N w x j i
      exact (symmetric_TT N w x).1 i j
    · change L N w x i j = L N w x j i
      exact (symmetric_TT N w x).2.1 i j
  | inr a =>
    change spatialPartial a (fun y => H N w y i j) x =
      spatialPartial a (fun y => H N w y j i) x
    rw [show (fun y => H N w y i j) = (fun y => H N w y j i) from
      funext (fun y => (symmetric_TT N w y).1 i j)]

/-- Both input projections can be removed for these SAME actual fields.
No conclusion about arbitrary nonholonomic symmetric jets is used. -/
theorem variation_rows_symmetric (N : Nat) (w : ActualTTConstraintSeed.Parameters N)
    (x : Point) : SymmetricRows (variationState N w x) ∧
      ∀ a, SymmetricRows (variationGradient N w x a) := by
  refine ⟨state_symmetric N w x, ?_⟩
  intro a r i j
  rw [gradient_entry, gradient_entry]
  rw [show (fun y => variationState N w y r i j) =
      (fun y => variationState N w y r j i) from
    funext (fun y => state_symmetric N w y r i j)]

private theorem time_H (N : Nat) (w : ActualTTConstraintSeed.Parameters N)
    (x : Point) (i j : SpatialIndex) :
    chartPartial 0 (fun y => H N w y i j) x = 2 * L N w x i j := by
  rw [half_time]
  ring

private theorem time_L (N : Nat) (w : ActualTTConstraintSeed.Parameters N)
    (x : Point) (i j : SpatialIndex) :
    chartPartial 0 (fun y => L N w y i j) x =
      (1 / 2 : ℂ) * (∑ a : SpatialIndex,
        spatialPartial a (spatialPartial a (fun y => H N w y i j)) x) := by
  rw [show (fun y => L N w y i j) =
      (fun y => (1 / 2 : ℂ) * chartPartial 0 (fun z => H N w z i j) y) from
    funext (fun y => half_time N w y i j)]
  rw [chart_const_mul, (wave_eq N w x i j).1]

private theorem time_P (N : Nat) (w : ActualTTConstraintSeed.Parameters N)
    (x : Point) (a i j : SpatialIndex) :
    chartPartial 0 (spatialPartial a (fun y => H N w y i j)) x =
      2 * spatialPartial a (fun y => L N w y i j) x := by
  change chartPartial 0 (chartPartial a.succ (fun y => H N w y i j)) x = _
  rw [chart_commute (H_analytic N w x i j) 0 a.succ]
  rw [show chartPartial 0 (fun y => H N w y i j) =
      (fun y => 2 * L N w y i j) from funext (fun y => time_H N w y i j)]
  exact chart_const_mul 2 (fun y => L N w y i j) x a.succ

private theorem raw_equation (N : Nat) (w : ActualTTConstraintSeed.Parameters N)
    (x : Point) : fderiv ℂ (variationState N w) x (direction 0) =
      linearRhs 0 (variationState N w x, variationGradient N w x) := by
  have hU := state_analytic N w x
  have hr := linearRhs_components 0 (variationState N w x) (variationGradient N w x)
  ext r i j
  rw [← partial_state_entry hU 0 r i j]
  cases r with
  | inl b =>
    refine Fin.cases ?_ (fun b => ?_) b
    · rw [hr.1]
      change chartPartial 0 (fun y => H N w y i j) x = 2 * L N w x i j
      exact time_H N w x i j
    · have hb : b = (0 : Fin 1) := Subsingleton.elim _ _
      subst b
      change chartPartial 0 (fun y => L N w y i j) x =
        linearRhs 0 (variationState N w x, variationGradient N w x) (.inl (1 : Fin 2)) i j
      calc
        _ = (1 / 2 : ℂ) * (∑ a : SpatialIndex,
          spatialPartial a (spatialPartial a (fun y => H N w y i j)) x) := time_L N w x i j
        _ = -flatRicci (variationGradient N w x) i j +
          0 * variationState N w x (.inl (0 : Fin 2)) i j := by
          rw [flatRicci_TT]
          ring
        _ = _ := (hr.2.1 i j).symm
  | inr a =>
    rw [hr.2.2, gradient_entry]
    change chartPartial 0 (spatialPartial a (fun y => H N w y i j)) x =
      2 * spatialPartial a (fun y => L N w y i j) x
    exact time_P N w x a i j

/-- ALL45 actual linear Gaussian rows,raw AND actually projected,for the
same H/L and their computed spatial gradient. There is no PDE input. -/
theorem linearized_equation (N : Nat) (w : ActualTTConstraintSeed.Parameters N)
    (x : Point) :
    fderiv ℂ (variationState N w) x (direction 0) =
      linearRhs 0 (variationState N w x, variationGradient N w x) ∧
    fderiv ℂ (variationState N w) x (direction 0) =
      projectedLinearRhs 0 (variationState N w x, variationGradient N w x) := by
  have hRaw := raw_equation N w x
  have hs := variation_rows_symmetric N w x
  have hv : symmetrizer (variationState N w x) = variationState N w x :=
    (symmetrizer_properties _).2.2.mpr hs.1
  have hw : gradientSymmetrizer (variationGradient N w x) = variationGradient N w x := by
    funext a
    change symmetrizer (variationGradient N w x a) = variationGradient N w x a
    exact (symmetrizer_properties _).2.2.mpr (hs.2 a)
  have ht : SymmetricRows (fderiv ℂ (variationState N w) x (direction 0)) := by
    intro r i j
    rw [← partial_state_entry (state_analytic N w x) 0 r i j,
      ← partial_state_entry (state_analytic N w x) 0 r j i]
    rw [show (fun y => variationState N w y r i j) =
        (fun y => variationState N w y r j i) from
      funext (fun y => state_symmetric N w y r i j)]
  refine ⟨hRaw, ?_⟩
  change fderiv ℂ (variationState N w) x (direction 0) =
    symmetrizer (linearRhs 0
      (symmetrizer (variationState N w x), gradientSymmetrizer (variationGradient N w x)))
  rw [hv, hw, ← hRaw, (symmetrizer_properties _).2.2.mpr ht]

end ProjectiveTwistorEinsteinGerms.ActualTTGaussianLinearizedEquation


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedAmplitudeVariation

set_option autoImplicit false

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintJets
open ActualGaussianFirstOrderSystem ActualGaussianFiniteCKAdapter
open CKMajorizedSeriesAnalyticReconstruction CKActualQuasilinearPDEGerm
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- Gaussian time is native normal; ALL three spatial directions are tangent.
The sole amplitude parameter is omitted only from this Point projection. -/
def pointCLM : CKParameterFirstVariation.FullPoint 3 →L[ℂ] Point :=
  gaussianPointCLM.comp
    ((ContinuousLinearMap.proj (ActualQuasilinearInitialProfile.normalIndex 1 3)).prod
      (ContinuousLinearMap.pi fun a : SpatialIndex => ContinuousLinearMap.proj
        (ActualQuasilinearInitialProfile.tangentIndex 1 3 a)))

/-- The SAME family is restricted to amplitude=s*w,Lambda=0,ALL Point. -/
def selectedPointCLM (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    CKParameterFirstVariation.FullPoint 3 →L[ℂ]
      CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) :=
  ((ContinuousLinearMap.pi fun j => w j • ContinuousLinearMap.proj
      ((jointIndexEquiv 1 3).symm (some (.inl (0 : Fin 1))))).prod
    (0 : CKParameterFirstVariation.FullPoint 3 →L[ℂ] ℂ)).prod pointCLM

theorem selectedPoint_apply (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (x : CKParameterFirstVariation.FullPoint 3) :
    selectedPointCLM N w x =
      ((x ((jointIndexEquiv 1 3).symm (some (.inl (0 : Fin 1)))) • w, 0), pointCLM x) := by
  apply Prod.ext
  · apply Prod.ext
    · funext j
      change w j * x ((jointIndexEquiv 1 3).symm (some (.inl (0 : Fin 1)))) =
        x ((jointIndexEquiv 1 3).symm (some (.inl (0 : Fin 1)))) * w j
      exact mul_comm _ _
    · rfl
  · rfl

def finiteProjection (i : Fin 45) : State →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp
    stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap

def correction (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (i : Fin 45)
    (x : CKParameterFirstVariation.FullPoint 3) : ℂ :=
  finiteProjection i (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
    (selectedPointCLM N w x) - ActualGaussianFlatRHSVariation.flatState)

/-- This CLM reads STATE slots only: no amplitude,time,or spatial base slot. -/
def sourceCorrectionCLM : CKParameterFirstVariation.FullSource 3 45 →L[ℂ] State :=
  decodeStateCLM.comp (ContinuousLinearMap.pi fun i : Fin 45 =>
    ContinuousLinearMap.proj (.inr i))

def sourceF0 (i : Fin 45) (s : CKParameterFirstVariation.FullSource 3 45) : ℂ :=
  finiteProjection i (rhs0 0
    (ActualGaussianFlatRHSVariation.flatState + sourceCorrectionCLM s))

def sourceA (i j : Fin 45) (a : SpatialIndex)
    (s : CKParameterFirstVariation.FullSource 3 45) : ℂ :=
  finiteProjection i (highestCLM
    (ActualGaussianFlatRHSVariation.flatState + sourceCorrectionCLM s) (gradientBasis j a))

private theorem point_directions :
    pointCLM (Pi.single (ActualQuasilinearInitialProfile.normalIndex 1 3) (1 : ℂ)) =
      direction 0 ∧
    ∀ a : SpatialIndex, pointCLM
      (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 1 3 a) (1 : ℂ)) =
      direction a.succ := by
  classical
  constructor
  · funext b
    obtain ⟨a, rfl⟩ := chartIndex.surjective b
    refine Fin.cases ?_ (fun a => ?_) a <;>
      simp [pointCLM, gaussianPointCLM, direction,
        ActualQuasilinearInitialProfile.normalIndex,
        ActualQuasilinearInitialProfile.tangentIndex,
        (jointIndexEquiv 1 3).symm.injective.eq_iff, chartIndex.injective.eq_iff]
  · intro a
    funext b
    obtain ⟨c, rfl⟩ := chartIndex.surjective b
    refine Fin.cases ?_ (fun c => ?_) c <;>
      simp [pointCLM, gaussianPointCLM, direction, Pi.single_apply,
        ActualQuasilinearInitialProfile.normalIndex,
        ActualQuasilinearInitialProfile.tangentIndex,
        (jointIndexEquiv 1 3).symm.injective.eq_iff, chartIndex.injective.eq_iff]

private theorem selected_directions (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    selectedPointCLM N w
      (Pi.single (ActualQuasilinearInitialProfile.normalIndex 1 3) (1 : ℂ)) =
        (0, direction 0) ∧
    ∀ a : SpatialIndex, selectedPointCLM N w
      (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 1 3 a) (1 : ℂ)) =
        (0, direction a.succ) := by
  classical
  constructor
  · apply Prod.ext
    · apply Prod.ext
      · funext j
        simp [selectedPointCLM, ActualQuasilinearInitialProfile.normalIndex,
          (jointIndexEquiv 1 3).symm.injective.eq_iff]
      · rfl
    · exact point_directions.1
  · intro a
    apply Prod.ext
    · apply Prod.ext
      · funext j
        simp [selectedPointCLM, ActualQuasilinearInitialProfile.tangentIndex,
          (jointIndexEquiv 1 3).symm.injective.eq_iff]
      · rfl
    · exact point_directions.2 a

private theorem selected_embed (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (y : CKParameterFirstVariation.SmallPoint 3) :
    selectedPointCLM N w (CKParameterFirstVariation.embed y) =
      ((0, 0), pointCLM (CKParameterFirstVariation.embed y)) := by
  apply Prod.ext
  · apply Prod.ext
    · funext j
      simp [selectedPointCLM, CKParameterFirstVariation.embed]
    · rfl
  · rfl

theorem selected_amplitude_direction (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    selectedPointCLM N w (CKParameterFirstVariation.parameterDirection (d := 3)) =
      ((w, 0), (0 : Point)) := by
  classical
  apply Prod.ext
  · apply Prod.ext
    · funext j
      simp [selectedPointCLM, CKParameterFirstVariation.parameterDirection]
    · rfl
  · funext b
    obtain ⟨a, rfl⟩ := chartIndex.surjective b
    refine Fin.cases ?_ (fun a => ?_) a <;>
      simp [selectedPointCLM, pointCLM, gaussianPointCLM,
        CKParameterFirstVariation.parameterDirection,
        ActualQuasilinearInitialProfile.normalIndex,
        ActualQuasilinearInitialProfile.tangentIndex,
        (jointIndexEquiv 1 3).symm.injective.eq_iff]

private theorem source_background (y : CKParameterFirstVariation.SmallPoint 3) :
    sourceCorrectionCLM (CKParameterFirstVariation.baseSourceCLM y) = 0 := by
  have h : (fun i : Fin 45 =>
      CKParameterFirstVariation.baseSourceCLM y (.inr i)) = 0 := by
    funext i
    rfl
  change decodeStateCLM (fun i => CKParameterFirstVariation.baseSourceCLM y (.inr i)) = 0
  rw [h, map_zero]

private theorem source_parameter_zero :
    sourceCorrectionCLM
      (Pi.single (.inl (some (.inl (0 : Fin 1)))) (1 : ℂ)) = 0 := by
  have h : (fun i : Fin 45 =>
      (Pi.single (.inl (some (.inl (0 : Fin 1)))) (1 : ℂ) :
        CKParameterFirstVariation.FullSource 3 45) (.inr i)) = 0 := by
    funext i
    simp
  change decodeStateCLM (fun i =>
    (Pi.single (.inl (some (.inl (0 : Fin 1)))) (1 : ℂ) :
      CKParameterFirstVariation.FullSource 3 45) (.inr i)) = 0
  rw [h, map_zero]

private theorem coefficients_analytic :
    (∀ i, AnalyticAt ℂ (sourceF0 i) 0) ∧
    ∀ i j a, AnalyticAt ℂ (sourceA i j a) 0 := by
  let T : CKParameterFirstVariation.FullSource 3 45 → ℂ × State := fun s =>
    (0, ActualGaussianFlatRHSVariation.flatState + sourceCorrectionCLM s)
  have hT : AnalyticAt ℂ T 0 :=
    analyticAt_const.prod (analyticAt_const.add (sourceCorrectionCLM.analyticAt 0))
  have hd : (ActualGaussianFlatRHSVariation.flatState (.inl (0 : Fin 2))).det ≠ 0 := by
    change (1 : SpatialMatrix).det ≠ 0
    simpa only [Matrix.det_one] using (one_ne_zero : (1 : ℂ) ≠ 0)
  have hc := analyticAt_coefficients (0, ActualGaussianFlatRHSVariation.flatState) hd
  refine ⟨?_, ?_⟩
  · intro i
    have h := hc.1.comp_of_eq hT (by simp [T])
    exact (finiteProjection i).analyticAt _ |>.comp
      (f := fun s => rhs0 (T s).1 (T s).2) h
  · intro i j a
    have h := (hc.2 (gradientBasis j a)).comp_of_eq hT (by simp [T])
    exact (finiteProjection i).analyticAt _ |>.comp
      (f := fun s => highestCLM (T s).2 (gradientBasis j a)) h

/-- Keep the actual function as a typed lambda and extract only the scalar
point-value of its derivative. In particular,no rw/simp traverses the
instance-sensitive composed CLM inside h.fderiv. -/
private theorem source_fderiv_apply (i : Fin 45)
    (s e : CKParameterFirstVariation.FullSource 3 45) (L : State →L[ℂ] State)
    (hR : HasFDerivAt (rhs0 0) L
      (ActualGaussianFlatRHSVariation.flatState + sourceCorrectionCLM s)) :
    fderiv ℂ (sourceF0 i) s e = finiteProjection i (L (sourceCorrectionCLM e)) := by
  have hC : HasFDerivAt
      (fun z : CKParameterFirstVariation.FullSource 3 45 =>
        ActualGaussianFlatRHSVariation.flatState + sourceCorrectionCLM z)
      sourceCorrectionCLM s :=
    sourceCorrectionCLM.hasFDerivAt.const_add ActualGaussianFlatRHSVariation.flatState
  have hRC : HasFDerivAt
      (fun z : CKParameterFirstVariation.FullSource 3 45 =>
        rhs0 0 (ActualGaussianFlatRHSVariation.flatState + sourceCorrectionCLM z))
      (L.comp sourceCorrectionCLM) s := by
    simpa only [Function.comp_def] using! hR.comp s hC
  have h : HasFDerivAt
      (fun z : CKParameterFirstVariation.FullSource 3 45 =>
        finiteProjection i (rhs0 0
          (ActualGaussianFlatRHSVariation.flatState + sourceCorrectionCLM z)))
      ((finiteProjection i).comp (L.comp sourceCorrectionCLM)) s := by
    simpa only [Function.comp_def] using! (finiteProjection i).hasFDerivAt.comp s hRC
  exact congrArg
    (fun D : CKParameterFirstVariation.FullSource 3 45 →L[ℂ] ℂ => D e) h.fderiv

/-- Actual fderiv in the amplitude column is zero,not an input forcing field. -/
private theorem forcing_zero (y : CKParameterFirstVariation.SmallPoint 3) (i : Fin 45) :
    fderiv ℂ (sourceF0 i) (CKParameterFirstVariation.baseSourceCLM y)
      (Pi.single (.inl (some (.inl (0 : Fin 1)))) (1 : ℂ)) = 0 := by
  let s := CKParameterFirstVariation.baseSourceCLM (m := 45) y
  have hd : (ActualGaussianFlatRHSVariation.flatState (.inl (0 : Fin 2))).det ≠ 0 := by
    change (1 : SpatialMatrix).det ≠ 0
    simpa only [Matrix.det_one] using (one_ne_zero : (1 : ℂ) ≠ 0)
  have hR : AnalyticAt ℂ (rhs0 0)
      (ActualGaussianFlatRHSVariation.flatState + sourceCorrectionCLM s) := by
    rw [source_background, add_zero]
    exact (analyticAt_coefficients (0, ActualGaussianFlatRHSVariation.flatState) hd).1.comp
      (f := fun Z : State => (0, Z)) (analyticAt_const.prod analyticAt_id)
  calc
    _ = finiteProjection i
        (fderiv ℂ (rhs0 0)
          (ActualGaussianFlatRHSVariation.flatState + sourceCorrectionCLM s)
          (sourceCorrectionCLM
            (Pi.single (.inl (some (.inl (0 : Fin 1)))) (1 : ℂ)))) :=
      source_fderiv_apply i s _ _ hR.differentiableAt.hasFDerivAt
    _ = 0 := by rw [source_parameter_zero, map_zero, map_zero]

private theorem correction_direction (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (x e : CKParameterFirstVariation.FullPoint 3) (v : Point)
    (hAn : AnalyticAt ℂ (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG)
      (selectedPointCLM N w x))
    (he : selectedPointCLM N w e = (0, v)) (i : Fin 45) :
    fderiv ℂ (correction N VG w i) x e = finiteProjection i
      (fderiv ℂ (fun z => actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
        ((selectedPointCLM N w x).1, z)) (pointCLM x) v) := by
  have hN := (finiteProjection i).hasFDerivAt.comp x
    ((hAn.differentiableAt.hasFDerivAt.comp x (selectedPointCLM N w).hasFDerivAt).sub_const
      ActualGaussianFlatRHSVariation.flatState)
  have hP := hAn.differentiableAt.hasFDerivAt.comp (pointCLM x)
    (hasFDerivAt_prodMk_right (selectedPointCLM N w x).1 (pointCLM x))
  change HasFDerivAt (fun z : Point =>
    actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
      ((selectedPointCLM N w x).1, z)) _ (pointCLM x) at hP
  change HasFDerivAt (correction N VG w i) _ x at hN
  rw [hN.fderiv, hP.fderiv]
  change finiteProjection i
    (fderiv ℂ (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG)
      (selectedPointCLM N w x) (selectedPointCLM N w e)) =
    finiteProjection i
    (fderiv ℂ (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG)
      (selectedPointCLM N w x) (0, v))
  rw [he]

private theorem source_tuple (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (x : CKParameterFirstVariation.FullPoint 3) :
    sourceCorrectionCLM (sourceTuple 1 3 45 (correction N VG w) x) =
      actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
        (selectedPointCLM N w x) - ActualGaussianFlatRHSVariation.flatState := by
  change stateIsometry.symm (stateIsometry
    (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
      (selectedPointCLM N w x) - ActualGaussianFlatRHSVariation.flatState)) = _
  exact stateIsometry.symm_apply_apply _

private theorem correction_equation (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (x : CKParameterFirstVariation.FullPoint 3)
    (hAn : AnalyticAt ℂ (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG)
      (selectedPointCLM N w x))
    (hEq : ActualGaussianFirstOrderSystem.Equation 0
      (fun z => actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
        ((selectedPointCLM N w x).1, z)) (pointCLM x)) :
    ActualQuasilinearInitialProfile.Equation 1 3 45 sourceF0 sourceA
      (correction N VG w) x := by
  let F : Point → State := fun z =>
    actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
      ((selectedPointCLM N w x).1, z)
  let W : FiniteGradient := fun a j => fderiv ℂ (correction N VG w j) x
    (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 1 3 a) (1 : ℂ))
  have hW : decodeGradientCLM W = actualGradient F (pointCLM x) := by
    funext a
    apply stateIsometry.injective
    funext j
    change stateIsometry (stateIsometry.symm (W a)) j = _
    rw [stateIsometry.apply_symm_apply]
    exact correction_direction N VG w x _ _ hAn ((selected_directions N w).2 a) j
  have hRestore : ActualGaussianFlatRHSVariation.flatState +
      sourceCorrectionCLM (sourceTuple 1 3 45 (correction N VG w) x) = F (pointCLM x) := by
    calc
      _ = ActualGaussianFlatRHSVariation.flatState +
          (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
            (selectedPointCLM N w x) - ActualGaussianFlatRHSVariation.flatState) :=
        congrArg (fun Z : State => ActualGaussianFlatRHSVariation.flatState + Z)
          (source_tuple N VG w x)
      _ = F (pointCLM x) := by
        change ActualGaussianFlatRHSVariation.flatState +
          (F (pointCLM x) - ActualGaussianFlatRHSVariation.flatState) = F (pointCLM x)
        abel
  intro i
  rw [correction_direction N VG w x _ _ hAn (selected_directions N w).1 i]
  change finiteProjection i (fderiv ℂ F (pointCLM x) (direction 0)) =
    finiteProjection i (rhs0 0 (ActualGaussianFlatRHSVariation.flatState +
      sourceCorrectionCLM (sourceTuple 1 3 45 (correction N VG w) x))) +
    ∑ j : Fin 45, ∑ a : SpatialIndex,
      finiteProjection i (highestCLM (ActualGaussianFlatRHSVariation.flatState +
        sourceCorrectionCLM (sourceTuple 1 3 45 (correction N VG w) x))
          (gradientBasis j a)) * W a j
  have hCol : finiteProjection i (highestCLM (F (pointCLM x))
      (actualGradient F (pointCLM x))) =
      ∑ j : Fin 45, ∑ a : SpatialIndex,
        finiteProjection i (highestCLM (F (pointCLM x)) (gradientBasis j a)) * W a j := by
    simpa only [hW] using! highest_columns (F (pointCLM x)) W i
  calc
    _ = finiteProjection i (rhs0 0 (F (pointCLM x)) +
        highestCLM (F (pointCLM x)) (actualGradient F (pointCLM x))) := congrArg _ hEq
    _ = finiteProjection i (rhs0 0 (F (pointCLM x))) +
        ∑ j : Fin 45, ∑ a : SpatialIndex,
          finiteProjection i (highestCLM (F (pointCLM x)) (gradientBasis j a)) * W a j := by
      rw [map_add, hCol]
    _ = _ := congrArg (fun Z : State => finiteProjection i (rhs0 0 Z) +
        ∑ j : Fin 45, ∑ a : SpatialIndex,
          finiteProjection i (highestCLM Z (gradientBasis j a)) * W a j) hRestore.symm

/-- ANY SAME selected VC/VG,at Lambda=0. There is no new family selection,
no zero-plane hypothesis and no forcing/background/PDE witness hypothesis.
The variation can have the NONZERO prescribed Gaussian initial wave. -/
theorem variation_of_same_selected_contract (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    (∀ i, AnalyticAt ℂ (CKParameterFirstVariation.variation (correction N VG w) i) 0) ∧
    (∀ᶠ y in 𝓝 (0 : CKParameterFirstVariation.SmallPoint 3),
      ActualQuasilinearInitialProfile.Equation 0 3 45
        (CKParameterFirstVariation.linearizedF0 sourceF0)
        (CKParameterFirstVariation.linearizedA sourceA)
        (CKParameterFirstVariation.variation (correction N VG w)) y) := by
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let UG := actualFamily q 0 VG
  have hContract0 := hContract
  obtain ⟨_hUC, _hX, _hPhi, hFlow, _hData, _hRows, _hSpatial, _hProfile, _hPlane⟩ := hContract0
  have hNativeT : Tendsto (selectedPointCLM N w)
      (𝓝 (0 : CKParameterFirstVariation.FullPoint 3))
      (𝓝 (0 : CoefficientBase (Parameter q))) := by
    simpa only [map_zero] using (selectedPointCLM N w).continuous.tendsto 0
  have hNear : ∀ᶠ x in 𝓝 (0 : CKParameterFirstVariation.FullPoint 3),
      selectedPointCLM N w x ∈ Metric.ball (0 : CoefficientBase (Parameter q)) r :=
    hNativeT.eventually (Metric.ball_mem_nhds 0 hr)
  have hAn0 : AnalyticAt ℂ UG (0 : CoefficientBase (Parameter q)) :=
    hFlow.1 0 (Metric.mem_ball_self hr)
  have hU : ∀ i, AnalyticAt ℂ (correction N VG w i) 0 := by
    intro i
    have hComp := hAn0.comp_of_eq ((selectedPointCLM N w).analyticAt 0) (map_zero _)
    exact ((finiteProjection i).analyticAt _).comp
      (f := fun x => UG (selectedPointCLM N w x) - ActualGaussianFlatRHSVariation.flatState)
      (hComp.fun_sub analyticAt_const)
  have hEquation : ∀ᶠ x in 𝓝 (0 : CKParameterFirstVariation.FullPoint 3),
      ActualQuasilinearInitialProfile.Equation 1 3 45 sourceF0 sourceA
        (correction N VG w) x := by
    filter_upwards [hNear] with x hx
    have he := ActualGaussianSelectedZeroAmplitudeFlow.evolution_original_equation
      q 0 _ _ UG r hFlow (selectedPointCLM N w x) hx
    have hz : (selectedPointCLM N w x).1.2 = 0 := rfl
    rw [hz] at he
    exact correction_equation N VG w x (hFlow.1 _ hx) he
  have hFlat := ActualGaussianSelectedZeroAmplitudeFlow.initial_flat_of_same_selected_contract
    N rB VC r VG hr hContract
  have hWhole := ActualGaussianFlatInitializedUniqueness.whole_point_flat_of_same_selected_contract
    N rB VC r VG hr hContract hFlat
  have hPointT : Tendsto (fun y : CKParameterFirstVariation.SmallPoint 3 =>
      pointCLM (CKParameterFirstVariation.embed y)) (𝓝 0) (𝓝 (0 : Point)) := by
    have hc : Continuous (fun y : CKParameterFirstVariation.SmallPoint 3 =>
        pointCLM (CKParameterFirstVariation.embed y)) :=
      pointCLM.continuous.comp (CKParameterFirstVariation.embed (d := 3)).continuous
    have ht : Tendsto (fun y : CKParameterFirstVariation.SmallPoint 3 =>
        pointCLM (CKParameterFirstVariation.embed y)) (𝓝 0)
        (𝓝 (pointCLM (CKParameterFirstVariation.embed (0 : CKParameterFirstVariation.SmallPoint 3)))) :=
      hc.tendsto 0
    simpa only [map_zero] using ht
  have hBackground : ∀ᶠ y in 𝓝 (0 : CKParameterFirstVariation.SmallPoint 3),
      ∀ i, correction N VG w i (CKParameterFirstVariation.embed y) = 0 := by
    filter_upwards [hPointT.eventually hWhole.1] with y hy
    intro i
    unfold correction
    rw [selected_embed, hy]
    have hf : actualState ActualGaussianZeroAmplitudeBackground.flatGamma
        ActualGaussianZeroAmplitudeBackground.flatK
        (pointCLM (CKParameterFirstVariation.embed y)) =
          ActualGaussianFlatRHSVariation.flatState := by
      funext r a b
      cases r with
      | inl c => refine Fin.cases ?_ (fun _ => ?_) c <;> rfl
      | inr c =>
        simp [actualState, ActualGaussianZeroAmplitudeBackground.flatGamma,
          ActualGaussianFlatRHSVariation.flatState, spatialFirst, chartPartial, coordPartial]
    rw [hf, sub_self, map_zero]
  exact CKParameterFirstVariation.variation_equation (d := 3) (m := 45)
    sourceF0 sourceA (correction N VG w) coefficients_analytic.1 coefficients_analytic.2
    hU hBackground hEquation (Filter.Eventually.of_forall forcing_zero)

/-- Optional finite-point identification with the separately computed actual
flat RHS derivative. No derivative/linearization equality is assumed. This
does not compare the SAME VG variation with a prescribed wave. -/
theorem linearized_coefficients (i : Fin 45)
    (s : CKParameterFirstVariation.SmallSource 3 45) :
    CKParameterFirstVariation.linearizedF0 sourceF0 i s =
      ∑ j : Fin 45, finiteProjection i (ActualGaussianFlatRHSVariation.lowerLinear 0
        (decodeStateCLM (Pi.single j (1 : ℂ)))) * s (.inr j) ∧
    ∀ j a, CKParameterFirstVariation.linearizedA sourceA i j a s =
      finiteProjection i (highestCLM ActualGaussianFlatRHSVariation.flatState
        (gradientBasis j a)) := by
  let y := ActualQuasilinearInitialProfile.domainProjection 0 3 45 s
  let z := CKParameterFirstVariation.baseSourceCLM (m := 45) y
  have hz : sourceCorrectionCLM z = 0 := by
    change sourceCorrectionCLM (CKParameterFirstVariation.baseSourceCLM y) = 0
    exact source_background y
  have hR : HasFDerivAt (rhs0 0) (ActualGaussianFlatRHSVariation.lowerLinear 0)
      (ActualGaussianFlatRHSVariation.flatState + sourceCorrectionCLM z) := by
    rw [hz, add_zero]
    exact ActualGaussianFlatRHSVariation.rhs0_hasFDerivAt_flat 0
  constructor
  · unfold CKParameterFirstVariation.linearizedF0
    apply Finset.sum_congr rfl
    intro j _
    have hb : sourceCorrectionCLM (Pi.single (.inr j) (1 : ℂ)) =
        decodeStateCLM (Pi.single j (1 : ℂ)) := by
      change decodeStateCLM (fun k : Fin 45 =>
        (Pi.single (.inr j) (1 : ℂ) : CKParameterFirstVariation.FullSource 3 45) (.inr k)) =
          decodeStateCLM (Pi.single j (1 : ℂ))
      congr 1
      funext k
      simp [Pi.single_apply]
    have hD : fderiv ℂ (sourceF0 i) z (Pi.single (.inr j) (1 : ℂ)) =
        finiteProjection i (ActualGaussianFlatRHSVariation.lowerLinear 0
          (decodeStateCLM (Pi.single j (1 : ℂ)))) := by
      calc
        _ = finiteProjection i (ActualGaussianFlatRHSVariation.lowerLinear 0
            (sourceCorrectionCLM (Pi.single (.inr j) (1 : ℂ)))) :=
          source_fderiv_apply i z _ _ hR
        _ = _ := congrArg (fun Z : State =>
          finiteProjection i (ActualGaussianFlatRHSVariation.lowerLinear 0 Z)) hb
    exact congrArg (fun c : ℂ => c * s (.inr j)) hD
  · intro j a
    change finiteProjection i (highestCLM
      (ActualGaussianFlatRHSVariation.flatState + sourceCorrectionCLM z)
        (gradientBasis j a)) = _
    exact congrArg (fun Z : State => finiteProjection i (highestCLM Z (gradientBasis j a)))
      (show ActualGaussianFlatRHSVariation.flatState + sourceCorrectionCLM z =
        ActualGaussianFlatRHSVariation.flatState by rw [hz, add_zero])

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedAmplitudeVariation


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedTTVariation

set_option autoImplicit false

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintJets
open ActualConstraintPrincipal
open ActualGaussianFirstOrderSystem ActualGaussianFiniteCKAdapter
open ActualGaussianSelectedAmplitudeVariation
open CKMajorizedSeriesAnalyticReconstruction CKActualQuasilinearPDEGerm
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private abbrev Native := CKParameterFirstVariation.SmallPoint 3
private abbrev Full := CKParameterFirstVariation.FullPoint 3
private abbrev Param (N : Nat) := Parameter (ActualFiniteWaveConstraintData.parameterCount N)

private def nativePointCLM : Native →L[ℂ] Point :=
  ActualGaussianSelectedAmplitudeVariation.pointCLM.comp CKParameterFirstVariation.embed

private def inversePointCLM : Point →L[ℂ] Native :=
  ContinuousLinearMap.pi fun j => match jointIndexEquiv 0 3 j with
    | none => ContinuousLinearMap.proj (chartIndex 0)
    | some (.inl z) => Fin.elim0 z
    | some (.inr a) => ContinuousLinearMap.proj (chartIndex a.succ)

private def nativeSpatialCLM : Native →L[ℂ] SpatialPoint :=
  ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.proj (ActualQuasilinearInitialProfile.tangentIndex 0 3 a)

private theorem native_coordinates (y : Native) :
    nativePointCLM y (chartIndex 0) = y (ActualQuasilinearInitialProfile.normalIndex 0 3) ∧
    ∀ a : SpatialIndex, nativePointCLM y (chartIndex a.succ) =
      y (ActualQuasilinearInitialProfile.tangentIndex 0 3 a) := by
  constructor
  · simp [nativePointCLM, ActualGaussianSelectedAmplitudeVariation.pointCLM,
      gaussianPointCLM, CKParameterFirstVariation.embed,
      ActualQuasilinearInitialProfile.normalIndex]
  · intro a
    simp [nativePointCLM, ActualGaussianSelectedAmplitudeVariation.pointCLM,
      gaussianPointCLM, CKParameterFirstVariation.embed,
      ActualQuasilinearInitialProfile.tangentIndex]

private theorem native_time (y : Native) :
    nativePointCLM y (chartIndex 0) = y (ActualQuasilinearInitialProfile.normalIndex 0 3) :=
  (native_coordinates y).1

private theorem native_spatial (y : Native) (a : SpatialIndex) :
    nativePointCLM y (chartIndex a.succ) = y (ActualQuasilinearInitialProfile.tangentIndex 0 3 a) :=
  (native_coordinates y).2 a

private theorem point_inverse (x : Point) : nativePointCLM (inversePointCLM x) = x := by
  funext b
  obtain ⟨a, rfl⟩ := chartIndex.surjective b
  refine Fin.cases ?_ (fun a => ?_) a
  · simp [native_time, inversePointCLM, ActualQuasilinearInitialProfile.normalIndex]
  · simp [native_spatial, inversePointCLM, ActualQuasilinearInitialProfile.tangentIndex]

private theorem native_plane (y : Native)
    (hy : y (ActualQuasilinearInitialProfile.normalIndex 0 3) = 0) :
    nativePointCLM y = slicePoint 0 (nativeSpatialCLM y) := by
  funext b
  obtain ⟨a, rfl⟩ := chartIndex.surjective b
  refine Fin.cases ?_ (fun a => ?_) a
  · rw [(native_coordinates y).1, hy, slicePoint_time]
  · rw [(native_coordinates y).2 a, slicePoint_spatial]
    rfl

private theorem native_directions :
    nativePointCLM (Pi.single (ActualQuasilinearInitialProfile.normalIndex 0 3) (1 : ℂ)) =
      direction 0 ∧
    ∀ a : SpatialIndex, nativePointCLM
      (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 0 3 a) (1 : ℂ)) =
      direction a.succ := by
  classical
  constructor
  · funext b
    obtain ⟨a, rfl⟩ := chartIndex.surjective b
    refine Fin.cases ?_ (fun a => ?_) a <;>
      simp [native_time, native_spatial, direction, ActualQuasilinearInitialProfile.normalIndex,
        ActualQuasilinearInitialProfile.tangentIndex,
        (jointIndexEquiv 0 3).symm.injective.eq_iff, chartIndex.injective.eq_iff]
  · intro a
    funext b
    obtain ⟨c, rfl⟩ := chartIndex.surjective b
    refine Fin.cases ?_ (fun c => ?_) c <;>
      simp [native_time, native_spatial, direction, Pi.single_apply,
        ActualQuasilinearInitialProfile.normalIndex,
        ActualQuasilinearInitialProfile.tangentIndex,
        (jointIndexEquiv 0 3).symm.injective.eq_iff, chartIndex.injective.eq_iff]

private def wave (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (i : Fin 45) (y : Native) : ℂ :=
  finiteProjection i (ActualTTGaussianLinearizedEquation.variationState N
    (ActualFiniteWaveConstraintData.amplitudeIsometry N w) (nativePointCLM y))

private theorem wave_analytic (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (y : Native) :
    ∀ i, AnalyticAt ℂ (wave N w i) y := by
  have hW : AnalyticAt ℂ (ActualTTGaussianLinearizedEquation.variationState N
      (ActualFiniteWaveConstraintData.amplitudeIsometry N w)) (nativePointCLM y) :=
    (ActualTTGaussianLinearizedEquation.analyticAt_variationState N
      (ActualFiniteWaveConstraintData.amplitudeIsometry N w, nativePointCLM y)).comp
        (f := fun x : Point => (ActualFiniteWaveConstraintData.amplitudeIsometry N w, x))
        (analyticAt_const.prod analyticAt_id)
  intro i
  exact ((finiteProjection i).analyticAt _).comp
    (f := fun z : Native => ActualTTGaussianLinearizedEquation.variationState N
      (ActualFiniteWaveConstraintData.amplitudeIsometry N w) (nativePointCLM z))
    (hW.comp (f := nativePointCLM) (nativePointCLM.analyticAt y))

private theorem native_derivative (F : Point → State) (y e : Native) (v : Point)
    (hF : AnalyticAt ℂ F (nativePointCLM y)) (he : nativePointCLM e = v) (i : Fin 45) :
    fderiv ℂ (fun z => finiteProjection i (F (nativePointCLM z))) y e =
      finiteProjection i (fderiv ℂ F (nativePointCLM y) v) := by
  have h : HasFDerivAt (fun z : Native => finiteProjection i (F (nativePointCLM z)))
      ((finiteProjection i).comp ((fderiv ℂ F (nativePointCLM y)).comp nativePointCLM)) y :=
    (finiteProjection i).hasFDerivAt.comp y
      (hF.differentiableAt.hasFDerivAt.comp y nativePointCLM.hasFDerivAt)
  rw [h.fderiv]
  change finiteProjection i (fderiv ℂ F (nativePointCLM y) (nativePointCLM e)) = _
  rw [he]

private theorem state_columns (L : State →L[ℂ] State) (Z : State) (i : Fin 45) :
    finiteProjection i (L Z) = ∑ j : Fin 45,
      finiteProjection i (L (decodeStateCLM (Pi.single j (1 : ℂ)))) * finiteProjection j Z := by
  let T : FiniteState →L[ℂ] ℂ := (finiteProjection i).comp (L.comp decodeStateCLM)
  have h := LinearMap.pi_apply_eq_sum_univ T.toLinearMap (stateIsometry Z)
  change finiteProjection i (L (decodeStateCLM (stateIsometry Z))) =
    ∑ j : Fin 45, stateIsometry Z j • finiteProjection i
      (L (decodeStateCLM (fun k : Fin 45 => if j = k then 1 else 0))) at h
  have hInv : decodeStateCLM (stateIsometry Z) = Z := stateIsometry.symm_apply_apply Z
  have hb (j : Fin 45) : (fun k : Fin 45 => if j = k then (1 : ℂ) else 0) =
      Pi.single j (1 : ℂ) := by
    funext k
    simp [Pi.single_apply, eq_comm]
  rw [hInv] at h
  simp_rw [hb, smul_eq_mul] at h
  simpa only [mul_comm] using! h

private theorem wave_equation (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (y : Native) :
    ActualQuasilinearInitialProfile.Equation 0 3 45
      (CKParameterFirstVariation.linearizedF0 sourceF0)
      (CKParameterFirstVariation.linearizedA sourceA) (wave N w) y := by
  let W := ActualTTGaussianLinearizedEquation.variationState N
    (ActualFiniteWaveConstraintData.amplitudeIsometry N w)
  have hW : AnalyticAt ℂ W (nativePointCLM y) :=
    (ActualTTGaussianLinearizedEquation.analyticAt_variationState N
      (ActualFiniteWaveConstraintData.amplitudeIsometry N w, nativePointCLM y)).comp
        (f := fun x : Point => (ActualFiniteWaveConstraintData.amplitudeIsometry N w, x))
        (analyticAt_const.prod analyticAt_id)
  let V : FiniteGradient := fun a j => fderiv ℂ (wave N w j) y
    (Pi.single (ActualQuasilinearInitialProfile.tangentIndex 0 3 a) (1 : ℂ))
  have hV : decodeGradientCLM V = actualGradient W (nativePointCLM y) := by
    funext a
    apply stateIsometry.injective
    funext j
    change stateIsometry (stateIsometry.symm (V a)) j = _
    rw [stateIsometry.apply_symm_apply]
    exact native_derivative W y _ _ hW (native_directions.2 a) j
  intro i
  have hCoeff := ActualGaussianSelectedAmplitudeVariation.linearized_coefficients i
    (sourceTuple 0 3 45 (wave N w) y)
  change fderiv ℂ (fun z : Native => finiteProjection i (W (nativePointCLM z))) y
      (Pi.single (ActualQuasilinearInitialProfile.normalIndex 0 3) (1 : ℂ)) =
    CKParameterFirstVariation.linearizedF0 sourceF0 i (sourceTuple 0 3 45 (wave N w) y) +
      ∑ j : Fin 45, ∑ a : SpatialIndex,
        CKParameterFirstVariation.linearizedA sourceA i j a
          (sourceTuple 0 3 45 (wave N w) y) * V a j
  rw [native_derivative W y _ _ hW native_directions.1 i, hCoeff.1]
  simp_rw [hCoeff.2]
  simp only [sourceTuple]
  have hLower := state_columns (ActualGaussianFlatRHSVariation.lowerLinear 0)
    (W (nativePointCLM y)) i
  have hHighest := highest_columns ActualGaussianFlatRHSVariation.flatState V i
  rw [hV] at hHighest
  calc
    _ = finiteProjection i (ActualGaussianFlatRHSVariation.linearRhs 0
        (W (nativePointCLM y), actualGradient W (nativePointCLM y))) :=
      congrArg (finiteProjection i)
        (ActualTTGaussianLinearizedEquation.linearized_equation N
          (ActualFiniteWaveConstraintData.amplitudeIsometry N w) (nativePointCLM y)).1
    _ = _ := by
      change finiteProjection i (ActualGaussianFlatRHSVariation.lowerLinear 0
        (W (nativePointCLM y)) + highestCLM ActualGaussianFlatRHSVariation.flatState
          (actualGradient W (nativePointCLM y))) = _
      rw [map_add, hLower]
      simpa only [wave, V] using!
        congrArg (fun z : ℂ => (∑ j : Fin 45,
          finiteProjection i (ActualGaussianFlatRHSVariation.lowerLinear 0
            (decodeStateCLM (Pi.single j (1 : ℂ)))) * wave N w j y) + z) hHighest

/-- Equality is differentiated only on plane-preserving SPATIAL lines. -/
private theorem spatial_plane_congr (f g : Point → ℂ)
    (h : ∀ s : SpatialPoint, f (slicePoint 0 s) = g (slicePoint 0 s))
    (s : SpatialPoint) (a : SpatialIndex) :
    spatialPartial a f (slicePoint 0 s) = spatialPartial a g (slicePoint 0 s) := by
  have he : (fun t : ℂ => f (shift (slicePoint 0 s) (chartIndex a.succ) t)) =
      (fun t : ℂ => g (shift (slicePoint 0 s) (chartIndex a.succ) t)) := by
    funext t
    simpa only [slicePoint_spatial_shift] using h (fun j => s j + if j = a then t else 0)
  change deriv (fun t : ℂ => f (shift (slicePoint 0 s) (chartIndex a.succ) t)) 0 =
    deriv (fun t : ℂ => g (shift (slicePoint 0 s) (chartIndex a.succ) t)) 0
  exact congrArg (fun f : ℂ → ℂ => deriv f 0) he

private theorem wave_initial_state (N : Nat)
    (w : ActualTTConstraintSeed.Parameters N) (s : SpatialPoint) :
    ActualTTGaussianLinearizedEquation.variationState N w (slicePoint 0 s) =
      actualState (ActualTTConstraintSeed.aVariation N w)
        (ActualTTConstraintSeed.bVariation N w) (slicePoint 0 s) := by
  funext r i j
  cases r with
  | inl b =>
    refine Fin.cases ?_ (fun _ => ?_) b
    · exact congrFun (congrFun (ActualTTGaussianWave.initial_eq N w s).1 i) j
    · exact congrFun (congrFun (ActualTTGaussianWave.initial_eq N w s).2 i) j
  | inr a =>
    change spatialPartial a (fun x => ActualTTGaussianWave.H N w x i j) (slicePoint 0 s) =
      spatialPartial a (fun x => ActualTTConstraintSeed.aVariation N w x i j) (slicePoint 0 s)
    exact spatial_plane_congr _ _
      (fun z => congrFun (congrFun (ActualTTGaussianWave.initial_eq N w z).1 i) j) s a

private theorem actual_line_derivative (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (x : Point) :
    HasDerivAt (fun s : ℂ => ((s • w, 0), x))
      (((w, 0), 0) : CoefficientBase (Param N)) 0 := by
  have h := DirectionalDerivatives.hasDerivAt_affine_line
    (((0, 0), x) : CoefficientBase (Param N)) (((w, 0), 0) : CoefficientBase (Param N))
  simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_add, add_zero] using! h

/-- A point-application API,so the final proof need not change opaque
finiteProjection/coercion expressions into stateIsometry expressions. -/
private theorem finiteProjection_apply (i : Fin 45) (Z : State) :
    finiteProjection i Z = stateIsometry Z i := by
  unfold finiteProjection
  rfl

/-- Normalize the two Function.comp layers in a typed scalar derivative
statement BEFORE using derivative uniqueness. -/
private theorem projection_derivative (i : Fin 45) (f : ℂ → State) (D : State)
    (hf : HasDerivAt f D 0) :
    HasDerivAt (fun s : ℂ => finiteProjection i
      (f s - ActualGaussianFlatRHSVariation.flatState)) (finiteProjection i D) 0 := by
  have h := (finiteProjection i).hasFDerivAt.comp_hasDerivAt 0
    (hf.sub_const ActualGaussianFlatRHSVariation.flatState)
  simpa only [Function.comp_def] using! h

private theorem selected_native_line (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (y : Native) (s : ℂ) :
    selectedPointCLM N w
      (CKParameterFirstVariation.embed y + s • CKParameterFirstVariation.parameterDirection) =
      ((s • w, 0), nativePointCLM y) := by
  have he : selectedPointCLM N w (CKParameterFirstVariation.embed y) =
      ((0, 0), nativePointCLM y) := by
    rw [selectedPoint_apply]
    simp [CKParameterFirstVariation.embed, nativePointCLM]
  rw [map_add, map_smul, he, selected_amplitude_direction]
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_add, add_zero]

private theorem correction_line_derivative (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (y : Native)
    (hAn : AnalyticAt ℂ (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG)
      (((0, 0), nativePointCLM y) : CoefficientBase (Param N))) (i : Fin 45) :
    HasDerivAt (fun s : ℂ => finiteProjection i
      (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
        ((s • w, 0), nativePointCLM y) - ActualGaussianFlatRHSVariation.flatState))
      (CKParameterFirstVariation.variation (correction N VG w) i y) 0 := by
  have he : selectedPointCLM N w (CKParameterFirstVariation.embed y) =
      ((0, 0), nativePointCLM y) := by
    simpa only [zero_smul, add_zero] using selected_native_line N w y 0
  have hU : AnalyticAt ℂ (correction N VG w i) (CKParameterFirstVariation.embed y) :=
    ((finiteProjection i).analyticAt _).comp
      (f := fun x : Full => actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
        (selectedPointCLM N w x) - ActualGaussianFlatRHSVariation.flatState)
      ((hAn.comp_of_eq ((selectedPointCLM N w).analyticAt _) he).sub analyticAt_const)
  have hLine : HasDerivAt
      (fun s : ℂ => CKParameterFirstVariation.embed y + s •
        (CKParameterFirstVariation.parameterDirection : Full))
      CKParameterFirstVariation.parameterDirection 0 := by
    exact DirectionalDerivatives.hasDerivAt_affine_line (CKParameterFirstVariation.embed y)
      CKParameterFirstVariation.parameterDirection
  have h := hU.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine
    (by simp only [zero_smul, add_zero])
  change HasDerivAt (fun s : ℂ => correction N VG w i
    (CKParameterFirstVariation.embed y + s • CKParameterFirstVariation.parameterDirection))
      (CKParameterFirstVariation.variation (correction N VG w) i y) 0 at h
  simpa only [correction, selected_native_line] using! h

/-- Reconstruct the coefficient analyticity from actual inverse/unit data,
without importing Gaussian429's private coefficients_analytic helper. -/
private theorem source_coefficients_analytic :
    (∀ i, AnalyticAt ℂ (sourceF0 i) 0) ∧
    ∀ i j a, AnalyticAt ℂ (sourceA i j a) 0 := by
  let T : CKParameterFirstVariation.FullSource 3 45 → ℂ × State := fun s =>
    (0, ActualGaussianFlatRHSVariation.flatState + sourceCorrectionCLM s)
  have hT : AnalyticAt ℂ T 0 :=
    analyticAt_const.prod (analyticAt_const.add (sourceCorrectionCLM.analyticAt 0))
  have hd : (ActualGaussianFlatRHSVariation.flatState (.inl (0 : Fin 2))).det ≠ 0 := by
    change (1 : SpatialMatrix).det ≠ 0
    simpa only [Matrix.det_one] using (one_ne_zero : (1 : ℂ) ≠ 0)
  have hc := analyticAt_coefficients (0, ActualGaussianFlatRHSVariation.flatState) hd
  constructor
  · intro i
    exact ((finiteProjection i).analyticAt _).comp
      (f := fun s => rhs0 (T s).1 (T s).2)
      (hc.1.comp_of_eq hT (by simp [T]))
  · intro i j a
    exact ((finiteProjection i).analyticAt _).comp
      (f := fun s => highestCLM (T s).2 (gradientBasis j a))
      ((hc.2 (gradientBasis j a)).comp_of_eq hT (by simp [T]))

/-- ANY SAME selected VC/VG. Each w has a whole Gaussian Point germ of the
actual State-valued amplitude derivative. Lambda stays0. No initial/PDE/
background/compatibility/linearization witness is an additional input. -/
theorem same_selected_tt_variation (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    ∀ᶠ x : Point in 𝓝 0,
      HasDerivAt (fun s : ℂ =>
        actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG ((s • w, 0), x))
        (ActualTTGaussianLinearizedEquation.variationState N
          (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x) 0 := by
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let UG := actualFamily q 0 VG
  let V := CKParameterFirstVariation.variation (correction N VG w)
  let b := wave N w
  let c : CoefficientBase (Param N) :=
    (((0 : ActualFiniteWaveConstraintData.FiniteParameters N), (0 : ℂ)), (0 : Point))
  have hContract0 := hContract
  obtain ⟨_hUC, _hX, _hPhi, hFlow, _hData, _hRows, _hSpatial, hProfile, _hCPlane⟩ := hContract0
  have hVar := variation_of_same_selected_contract N rB VC r VG hr hContract w
  have hInitial := ActualSelectedInitialStateAmplitudeVariation.same_selected_initial_state_variation
    N rB VC r VG hr hContract w
  have hNativeT : Tendsto (fun y : Native =>
      (((0, 0), nativePointCLM y) : CoefficientBase (Param N))) (𝓝 0) (𝓝 c) := by
    have hc : Continuous (fun y : Native =>
        (((0, 0), nativePointCLM y) : CoefficientBase (Param N))) :=
      continuous_const.prodMk nativePointCLM.continuous
    simpa only [map_zero, c] using! hc.tendsto (0 : Native)
  have hNativeDomain : ∀ᶠ y : Native in 𝓝 0,
      (((0, 0), nativePointCLM y) : CoefficientBase (Param N)) ∈ Metric.ball c r :=
    hNativeT.eventually (Metric.ball_mem_nhds c hr)
  have hSpatialT : Tendsto nativeSpatialCLM (𝓝 (0 : Native)) (𝓝 (0 : SpatialPoint)) := by
    simpa only [map_zero] using nativeSpatialCLM.continuous.tendsto 0
  have hPlane : ∀ i : Fin 45, ∀ᶠ y : Native in 𝓝 0,
      y (ActualQuasilinearInitialProfile.normalIndex 0 3) = 0 → V i y = b i y := by
    intro i
    filter_upwards [hNativeDomain, hSpatialT.eventually hInitial] with y hy hIy
    intro ht
    have hp := native_plane y ht
    have hLineT : Tendsto (fun s : ℂ =>
        (((s • w, 0), nativePointCLM y) : CoefficientBase (Param N)))
        (𝓝 0) (𝓝 (((0, 0), nativePointCLM y) : CoefficientBase (Param N))) := by
      simpa only [zero_smul] using (actual_line_derivative N w (nativePointCLM y)).continuousAt.tendsto
    have hDN : ∀ᶠ s : ℂ in 𝓝 0,
        (((s • w, 0), nativePointCLM y) : CoefficientBase (Param N)) ∈ Metric.ball c r :=
      hLineT.eventually (Metric.isOpen_ball.mem_nhds hy)
    have hEq : (fun s : ℂ => UG ((s • w, 0), nativePointCLM y)) =ᶠ[𝓝 0]
        (fun s => actualState
          (ActualSelectedInitialDataAmplitudeVariation.initialMetric N VC (s • w, 0))
          (ActualSelectedInitialDataAmplitudeVariation.initialExtrinsic N VC (s • w, 0))
          (nativePointCLM y)) := by
      filter_upwards [hDN] with s hs
      simpa only [ActualSelectedInitialDataAmplitudeVariation.initialMetric,
        ActualSelectedInitialDataAmplitudeVariation.initialExtrinsic] using!
        hProfile ((s • w, 0), nativePointCLM y) hs
          (by
            change nativePointCLM y (chartIndex 0) = 0
            exact (native_time y).trans ht)
    have hRaw : HasDerivAt (fun s : ℂ => UG ((s • w, 0), nativePointCLM y))
        (ActualTTGaussianLinearizedEquation.variationState N
          (ActualFiniteWaveConstraintData.amplitudeIsometry N w) (nativePointCLM y)) 0 := by
      rw [hp, wave_initial_state]
      exact hIy.congr_of_eventuallyEq (by simpa only [hp] using hEq)
    have hProjected : HasDerivAt (fun s : ℂ => finiteProjection i
        (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
          ((s • w, 0), nativePointCLM y) - ActualGaussianFlatRHSVariation.flatState))
        (wave N w i y) 0 := by
      simpa only [UG, wave] using! projection_derivative i _ _ hRaw
    exact (correction_line_derivative N VG w y (hFlow.1 _ hy) i).unique hProjected
  let s0 := sourceTuple 0 3 45 (ActualQuasilinearInitialProfile.extension 0 3 45 b) 0
  have hs0 : ActualQuasilinearInitialProfile.domainProjection 0 3 45 s0 = 0 := by
    funext j
    simp [s0, ActualQuasilinearInitialProfile.domainProjection, sourceTuple]
  have hCoeff := CKParameterFirstVariation.linearized_coefficients_analytic
    sourceF0 sourceA source_coefficients_analytic.1 source_coefficients_analytic.2 s0 hs0
  have hUnique := ActualQuasilinearInitialProfileUniqueness.initialized_analytic_germ_unique
    0 3 45 b (CKParameterFirstVariation.linearizedF0 sourceF0)
      (CKParameterFirstVariation.linearizedA sourceA)
      (wave_analytic N w 0) hCoeff.1 hCoeff.2 V b hVar.1 (wave_analytic N w 0)
      hPlane (fun _ => Filter.Eventually.of_forall (fun _ _ => rfl)) hVar.2
      (Filter.Eventually.of_forall (wave_equation N w))
  have hInverseT : Tendsto inversePointCLM (𝓝 (0 : Point)) (𝓝 (0 : Native)) := by
    simpa only [map_zero] using inversePointCLM.continuous.tendsto 0
  filter_upwards [hUnique.comp_tendsto hInverseT, hInverseT.eventually hNativeDomain]
    with x hx hDomain
  have hAn : AnalyticAt ℂ UG (((0, 0), x) : CoefficientBase (Param N)) := by
    apply hFlow.1
    simpa only [point_inverse, c] using! hDomain
  let D : State := fderiv ℂ UG (((0, 0), x) : CoefficientBase (Param N))
    (((w, 0), 0) : CoefficientBase (Param N))
  have hRaw : HasDerivAt (fun s : ℂ => UG ((s • w, 0), x)) D 0 := by
    simpa only [Function.comp_def, D] using!
      hAn.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
        (actual_line_derivative N w x) (by simp only [zero_smul])
  apply hRaw.congr_deriv
  apply stateIsometry.injective
  funext i
  have hProjected := projection_derivative i _ D hRaw
  have hActual := correction_line_derivative N VG w (inversePointCLM x)
    (by simpa only [point_inverse] using hAn) i
  have hD : V i (inversePointCLM x) = finiteProjection i D := by
    apply hActual.unique
    simpa only [UG, point_inverse] using! hProjected
  have hW : V i (inversePointCLM x) = finiteProjection i
      (ActualTTGaussianLinearizedEquation.variationState N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x) := by
    simpa only [b, wave, point_inverse] using! congrFun hx i
  calc
    stateIsometry D i = finiteProjection i D := (finiteProjection_apply i D).symm
    _ = finiteProjection i (ActualTTGaussianLinearizedEquation.variationState N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x) := hD.symm.trans hW
    _ = _ := finiteProjection_apply i _

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedTTVariation


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedMetricVariation

set_option autoImplicit false

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintJets
open ActualGaussianFirstOrderSystem ActualGaussianFiniteCKAdapter ActualGaussianHolonomicity
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- The SAME selected wave inserted into the spatial block only. The time
row and time column are exactly0. This is a variation,not a metric. -/
def metricPerturbation (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (x : Point) : Matrix Index Index ℂ := fun a b =>
  Fin.cases 0 (fun i : SpatialIndex => Fin.cases 0
    (fun j : SpatialIndex => ActualTTGaussianWave.H N
      (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x i j)
    (chartIndex.symm b)) (chartIndex.symm a)

private abbrev Param (N : Nat) := Parameter (ActualFiniteWaveConstraintData.parameterCount N)

private def spatialEntry (i j : SpatialIndex) : SpatialMatrix →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) j : (SpatialIndex → ℂ) →L[ℂ] ℂ).comp
    (ContinuousLinearMap.proj (R := ℂ) i : SpatialMatrix →L[ℂ] (SpatialIndex → ℂ))

private theorem spatialEntry_apply (i j : SpatialIndex) (M : SpatialMatrix) :
    spatialEntry i j M = M i j := rfl

private def spatialInsertion : SpatialMatrix →L[ℂ] Matrix Index Index ℂ :=
  ContinuousLinearMap.pi (R := ℂ) (fun a : Index =>
    ContinuousLinearMap.pi (R := ℂ) (fun b : Index =>
    Fin.cases (0 : SpatialMatrix →L[ℂ] ℂ)
      (fun i : SpatialIndex => Fin.cases 0 (fun j : SpatialIndex => spatialEntry i j)
        (chartIndex.symm b)) (chartIndex.symm a)))

/-- First peel off BOTH pi constructions at typed actual arguments,then
case-split Fin4. No rfl is asked to normalize an opaque nested pi map. -/
private theorem spatialInsertion_chart (M : SpatialMatrix) (a b : Fin 4) :
    spatialInsertion M (chartIndex a) (chartIndex b) =
      Fin.cases (0 : ℂ) (fun i : SpatialIndex =>
        Fin.cases 0 (fun j : SpatialIndex => M i j) b) a := by
  have hEval : spatialInsertion M (chartIndex a) (chartIndex b) =
      (Fin.cases (motive := fun _ : Fin 4 => SpatialMatrix →L[ℂ] ℂ)
        (0 : SpatialMatrix →L[ℂ] ℂ)
        (fun i : SpatialIndex => Fin.cases (motive := fun _ : Fin 4 => SpatialMatrix →L[ℂ] ℂ)
          0 (fun j : SpatialIndex => spatialEntry i j)
          (chartIndex.symm (chartIndex b))) (chartIndex.symm (chartIndex a))) M := rfl
  have he : spatialInsertion M (chartIndex a) (chartIndex b) =
      (Fin.cases (motive := fun _ : Fin 4 => SpatialMatrix →L[ℂ] ℂ)
        (0 : SpatialMatrix →L[ℂ] ℂ)
        (fun i : SpatialIndex => Fin.cases (motive := fun _ : Fin 4 => SpatialMatrix →L[ℂ] ℂ)
          0 (fun j : SpatialIndex => spatialEntry i j) b) a) M := by
    simpa only [Equiv.symm_apply_apply] using! hEval
  refine he.trans ?_
  refine Fin.cases ?_ (fun i => ?_) a
  · rfl
  · refine Fin.cases ?_ (fun j => ?_) b
    · rfl
    · exact spatialEntry_apply i j M

private theorem spatialInsertion_neg (M : SpatialMatrix) :
    spatialInsertion (-M) = -spatialInsertion M := by
  ext a b
  obtain ⟨a, rfl⟩ := chartIndex.surjective a
  obtain ⟨b, rfl⟩ := chartIndex.surjective b
  change spatialInsertion (-M) (chartIndex a) (chartIndex b) =
    -(spatialInsertion M (chartIndex a) (chartIndex b))
  simp only [spatialInsertion_chart]
  refine Fin.cases ?_ (fun i => ?_) a
  · change (0 : ℂ) = -0
    exact (neg_zero : -(0 : ℂ) = 0).symm
  · refine Fin.cases ?_ (fun j => ?_) b
    · change (0 : ℂ) = -0
      exact (neg_zero : -(0 : ℂ) = 0).symm
    · rfl

private theorem insertion_wave (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (x : Point) :
    spatialInsertion (ActualTTGaussianWave.H N
      (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x) = metricPerturbation N w x := by
  ext a b
  obtain ⟨a, rfl⟩ := chartIndex.surjective a
  obtain ⟨b, rfl⟩ := chartIndex.surjective b
  have he := spatialInsertion_chart (ActualTTGaussianWave.H N
    (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x) a b
  simpa only [metricPerturbation, Equiv.symm_apply_apply] using! he

private theorem metric_affine (gamma : SpatialField) (x : Point) :
    GaussianCoordinateResidual.metric gamma x =
      GaussianCoordinateResidual.metric (fun _ => (0 : SpatialMatrix)) 0 +
        spatialInsertion (gamma x) := by
  ext a b
  obtain ⟨a, rfl⟩ := chartIndex.surjective a
  obtain ⟨b, rfl⟩ := chartIndex.surjective b
  change GaussianCoordinateResidual.metric gamma x (chartIndex a) (chartIndex b) =
    GaussianCoordinateResidual.metric (fun _ => (0 : SpatialMatrix)) 0
      (chartIndex a) (chartIndex b) + spatialInsertion (gamma x) (chartIndex a) (chartIndex b)
  rw [spatialInsertion_chart]
  simp only [GaussianCoordinateResidual.metric, Equiv.symm_apply_apply]
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b <;> simp [blockMetric]
  · refine Fin.cases ?_ (fun j => ?_) b <;> simp [blockMetric]

private theorem spatial_entries_analytic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → SpatialMatrix} {u : E} (hA : AnalyticAt ℂ A u) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v => A v i j) u := by
  have h := ((spatialEntry i j).analyticAt (A u)).comp (f := A) hA
  simpa only [Function.comp_def, spatialEntry_apply] using! h

private theorem spatial_entry_derivative {A : ℂ → SpatialMatrix} {H : SpatialMatrix}
    (hA : HasDerivAt A H 0) (i j : SpatialIndex) :
    HasDerivAt (fun s : ℂ => A s i j) (H i j) 0 := by
  have h := (spatialEntry i j).hasFDerivAt.comp_hasDerivAt 0 hA
  simpa only [Function.comp_def, spatialEntry_apply] using! h

/-- Entrywise scalar product differentiation avoids assuming a matrix
NormedRing structure for the original Elementwise matrix norm. -/
private theorem inverse_derivative_at_identity {A : ℂ → SpatialMatrix} {H : SpatialMatrix}
    (hA : AnalyticAt ℂ A 0) (hD : HasDerivAt A H 0) (h0 : A 0 = 1) :
    HasDerivAt (fun s : ℂ => (A s)⁻¹) (-H) 0 := by
  have hd : (A 0).det ≠ 0 := by
    rw [h0, Matrix.det_one]
    exact one_ne_zero
  have hIAn : AnalyticAt ℂ (fun s : ℂ => (A s)⁻¹) 0 :=
    AnalyticMatrixInverse.analyticAt_inverse_entries A (spatial_entries_analytic hA) hd
  let D : SpatialMatrix := deriv (fun s : ℂ => (A s)⁻¹) 0
  have hI : HasDerivAt (fun s : ℂ => (A s)⁻¹) D 0 := hIAn.differentiableAt.hasDerivAt
  have hUnit : ∀ᶠ s : ℂ in 𝓝 0, (A s).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det A (spatial_entries_analytic hA)).continuousAt.eventually_ne hd
  have hEntry (i j : SpatialIndex) : D i j = -H i j := by
    have hLeft (k : SpatialIndex) : HasDerivAt (fun s : ℂ => A s i k) (H i k) 0 :=
      spatial_entry_derivative hD i k
    have hRight (k : SpatialIndex) :
        HasDerivAt (fun s : ℂ => (A s)⁻¹ k j) (D k j) 0 :=
      spatial_entry_derivative hI k j
    have hProd : HasDerivAt
        (fun s : ℂ => ∑ k : SpatialIndex, A s i k * (A s)⁻¹ k j)
        (∑ k : SpatialIndex, (H i k * (A 0)⁻¹ k j + A 0 i k * D k j)) 0 := by
      simpa only [] using! HasDerivAt.fun_sum (u := Finset.univ)
        (fun k _ => (hLeft k).fun_mul (hRight k))
    have he : (fun s : ℂ => ∑ k : SpatialIndex, A s i k * (A s)⁻¹ k j) =ᶠ[𝓝 0]
        (fun _ => (1 : SpatialMatrix) i j) := by
      filter_upwards [hUnit] with s hs
      simpa only [Matrix.mul_apply] using
        congrArg (fun M : SpatialMatrix => M i j)
          (Matrix.mul_nonsing_inv (A s) (isUnit_iff_ne_zero.mpr hs))
    have hConst : HasDerivAt
        (fun s : ℂ => ∑ k : SpatialIndex, A s i k * (A s)⁻¹ k j) 0 0 :=
      (hasDerivAt_const (0 : ℂ) ((1 : SpatialMatrix) i j)).congr_of_eventuallyEq he
    have hSum : H i j + D i j = 0 := by
      have h := hProd.unique hConst
      simpa [h0, Matrix.one_apply, Finset.sum_add_distrib, mul_ite, ite_mul] using! h
    calc
      D i j = (H i j + D i j) - H i j := by ring
      _ = -H i j := by rw [hSum]; ring
  apply hI.congr_deriv
  ext i j
  exact hEntry i j

/-- SAME actual selected family:joint analytic gamma/ordinary inverse and
the actual auxiliary metric/inverse on its original joint ball,then the
flat-background Point germ and actual amplitude derivatives. Lambda=0.
No analyticity,flatness,metric derivative or inverse witness is an input. -/
theorem same_selected_metric_inverse_variation (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    let UG := actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
    let gamma := recoveredGamma UG
    let H := ActualTTGaussianWave.H N (ActualFiniteWaveConstraintData.amplitudeIsometry N w)
    (∀ v ∈ Metric.ball (0 : CoefficientBase
        (Parameter (ActualFiniteWaveConstraintData.parameterCount N))) r,
      AnalyticAt ℂ (fun z => gamma z.1 z.2) v ∧
      AnalyticAt ℂ (fun z => (gamma z.1 z.2)⁻¹) v ∧
      AnalyticAt ℂ (fun z => GaussianCoordinateResidual.metric (gamma z.1) z.2) v ∧
      AnalyticAt ℂ (fun z => GaussianCoordinateResidual.inverse (gamma z.1) z.2) v ∧
      GaussianCoordinateResidual.metric (gamma v.1) v.2 *
        GaussianCoordinateResidual.inverse (gamma v.1) v.2 = 1 ∧
      GaussianCoordinateResidual.inverse (gamma v.1) v.2 *
        GaussianCoordinateResidual.metric (gamma v.1) v.2 = 1) ∧
    (∀ᶠ x : Point in 𝓝 0,
      gamma (0, 0) x = 1 ∧
      GaussianCoordinateResidual.metric (gamma (0, 0)) x =
        GaussianCoordinateResidual.metric ActualGaussianZeroAmplitudeBackground.flatGamma x ∧
      GaussianCoordinateResidual.inverse (gamma (0, 0)) x =
        GaussianCoordinateResidual.inverse ActualGaussianZeroAmplitudeBackground.flatGamma x ∧
      HasDerivAt (fun s : ℂ => gamma (s • w, 0) x) (H x) 0 ∧
      HasDerivAt (fun s : ℂ => (gamma (s • w, 0) x)⁻¹) (-(H x)) 0 ∧
      HasDerivAt (fun s : ℂ => GaussianCoordinateResidual.metric (gamma (s • w, 0)) x)
        (metricPerturbation N w x) 0 ∧
      HasDerivAt (fun s : ℂ => GaussianCoordinateResidual.inverse (gamma (s • w, 0)) x)
        (-(metricPerturbation N w x)) 0) := by
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let UG := actualFamily q 0 VG
  let gamma := recoveredGamma UG
  let H := ActualTTGaussianWave.H N (ActualFiniteWaveConstraintData.amplitudeIsometry N w)
  have hContract0 := hContract
  obtain ⟨_hUC, _hX, _hPhi, hFlow, _hData, _hRows, _hSpatial, _hProfile, _hPlane⟩ := hContract0
  obtain ⟨_hU, hG, _hK, hAt, _hInitial⟩ := hFlow
  have hJoint (v : CoefficientBase (Param N)) (hv : v ∈ Metric.ball 0 r) :
      AnalyticAt ℂ (fun z : CoefficientBase (Param N) => gamma z.1 z.2) v ∧
      AnalyticAt ℂ (fun z : CoefficientBase (Param N) => (gamma z.1 z.2)⁻¹) v ∧
      AnalyticAt ℂ (fun z : CoefficientBase (Param N) =>
        GaussianCoordinateResidual.metric (gamma z.1) z.2) v ∧
      AnalyticAt ℂ (fun z : CoefficientBase (Param N) =>
        GaussianCoordinateResidual.inverse (gamma z.1) z.2) v ∧
      GaussianCoordinateResidual.metric (gamma v.1) v.2 *
        GaussianCoordinateResidual.inverse (gamma v.1) v.2 = 1 ∧
      GaussianCoordinateResidual.inverse (gamma v.1) v.2 *
        GaussianCoordinateResidual.metric (gamma v.1) v.2 = 1 := by
    have hg : AnalyticAt ℂ (fun z : CoefficientBase (Param N) => gamma z.1 z.2) v := hG v hv
    have hd : (gamma v.1 v.2).det ≠ 0 := (hAt v hv).1
    have hi : AnalyticAt ℂ (fun z : CoefficientBase (Param N) => (gamma z.1 z.2)⁻¹) v :=
      AnalyticMatrixInverse.analyticAt_inverse_entries
        (fun z : CoefficientBase (Param N) => gamma z.1 z.2) (spatial_entries_analytic hg) hd
    have hm : AnalyticAt ℂ (fun z : CoefficientBase (Param N) =>
        GaussianCoordinateResidual.metric (gamma z.1) z.2) v := by
      have he : (fun z : CoefficientBase (Param N) =>
          GaussianCoordinateResidual.metric (gamma z.1) z.2) =
          (fun z => GaussianCoordinateResidual.metric (fun _ => (0 : SpatialMatrix)) 0 +
            spatialInsertion (gamma z.1 z.2)) := funext (fun z => metric_affine (gamma z.1) z.2)
      rw [he]
      exact analyticAt_const.fun_add ((spatialInsertion.analyticAt _).comp hg)
    have him : AnalyticAt ℂ (fun z : CoefficientBase (Param N) =>
        GaussianCoordinateResidual.inverse (gamma z.1) z.2) v := by
      have he : (fun z : CoefficientBase (Param N) =>
          GaussianCoordinateResidual.inverse (gamma z.1) z.2) =
          (fun z => GaussianCoordinateResidual.metric (fun _ => (0 : SpatialMatrix)) 0 +
            spatialInsertion ((gamma z.1 z.2)⁻¹)) := by
        funext z
        exact metric_affine (fun y => (gamma z.1 y)⁻¹) z.2
      rw [he]
      exact analyticAt_const.fun_add ((spatialInsertion.analyticAt _).comp hi)
    exact ⟨hg, hi, hm, him, GaussianCoordinateResidual.metric_inverse (gamma v.1) v.2 hd⟩
  have hFlat := ActualGaussianSelectedZeroAmplitudeFlow.initial_flat_of_same_selected_contract
    N rB VC r VG hr hContract
  have hWhole := ActualGaussianFlatInitializedUniqueness.whole_point_flat_of_same_selected_contract
    N rB VC r VG hr hContract hFlat
  obtain ⟨epsilon, hepsilon, _hle, hBackground⟩ := hWhole.2
  have hBg : ∀ᶠ x : Point in 𝓝 0,
      (((0, 0), x) : CoefficientBase (Param N)) ∈ Metric.ball 0 r ∧
      gamma (0, 0) x = 1 ∧
      GaussianCoordinateResidual.metric (gamma (0, 0)) x =
        GaussianCoordinateResidual.metric ActualGaussianZeroAmplitudeBackground.flatGamma x ∧
      GaussianCoordinateResidual.inverse (gamma (0, 0)) x =
        GaussianCoordinateResidual.inverse ActualGaussianZeroAmplitudeBackground.flatGamma x := by
    filter_upwards [Metric.ball_mem_nhds (0 : Point) hepsilon] with x hx
    have h := hBackground x hx
    exact ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hTT := ActualGaussianSelectedTTVariation.same_selected_tt_variation
    N rB VC r VG hr hContract w
  refine ⟨hJoint, ?_⟩
  filter_upwards [hBg, hTT] with x hb ht
  have hg0 : gamma (0, 0) x = 1 := hb.2.1
  have hGamma : HasDerivAt (fun s : ℂ => gamma (s • w, 0) x) (H x) 0 := by
    let G : State →L[ℂ] SpatialMatrix := ContinuousLinearMap.proj (.inl (0 : Fin 2))
    have h := G.hasFDerivAt.comp_hasDerivAt 0 ht
    change HasDerivAt (fun s : ℂ => gamma (s • w, 0) x)
      (ActualTTGaussianLinearizedEquation.variationState N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x (.inl (0 : Fin 2))) 0 at h
    have he : ActualTTGaussianLinearizedEquation.variationState N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x (.inl (0 : Fin 2)) = H x := rfl
    exact h.congr_deriv he
  have hLine : AnalyticAt ℂ (fun s : ℂ => gamma (s • w, 0) x) 0 := by
    have hParam : AnalyticAt ℂ
        (fun s : ℂ => (((s • w, 0), x) : CoefficientBase (Param N))) 0 :=
      ((analyticAt_id.fun_smul analyticAt_const).prod analyticAt_const).prod analyticAt_const
    have he : (((0 : ℂ) • w, 0), x) = (((0, 0), x) : CoefficientBase (Param N)) := by
      simp only [zero_smul]
    exact (hJoint _ hb.1).1.comp_of_eq hParam he
  have hInv : HasDerivAt (fun s : ℂ => (gamma (s • w, 0) x)⁻¹) (-(H x)) 0 :=
    inverse_derivative_at_identity hLine hGamma (by simpa only [zero_smul] using hg0)
  have hMetric : HasDerivAt
      (fun s : ℂ => GaussianCoordinateResidual.metric (gamma (s • w, 0)) x)
      (metricPerturbation N w x) 0 := by
    have h := (spatialInsertion.hasFDerivAt.comp_hasDerivAt 0 hGamma).const_add
      (GaussianCoordinateResidual.metric (fun _ => (0 : SpatialMatrix)) 0)
    have he : (fun s : ℂ => GaussianCoordinateResidual.metric (gamma (s • w, 0)) x) =
        (fun s => GaussianCoordinateResidual.metric (fun _ => (0 : SpatialMatrix)) 0 +
          spatialInsertion (gamma (s • w, 0) x)) :=
      funext (fun s => metric_affine (gamma (s • w, 0)) x)
    rw [he]
    exact h.congr_deriv (insertion_wave N w x)
  have hInverse : HasDerivAt
      (fun s : ℂ => GaussianCoordinateResidual.inverse (gamma (s • w, 0)) x)
      (-(metricPerturbation N w x)) 0 := by
    have h := (spatialInsertion.hasFDerivAt.comp_hasDerivAt 0 hInv).const_add
      (GaussianCoordinateResidual.metric (fun _ => (0 : SpatialMatrix)) 0)
    have he : (fun s : ℂ => GaussianCoordinateResidual.inverse (gamma (s • w, 0)) x) =
        (fun s => GaussianCoordinateResidual.metric (fun _ => (0 : SpatialMatrix)) 0 +
          spatialInsertion ((gamma (s • w, 0) x)⁻¹)) :=
      funext (fun s => metric_affine (fun y => (gamma (s • w, 0) y)⁻¹) x)
    rw [he]
    have hNeg : spatialInsertion (-(H x)) = -(metricPerturbation N w x) :=
      (spatialInsertion_neg (H x)).trans
        (congrArg (fun M : Matrix Index Index ℂ => -M) (insertion_wave N w x))
    exact h.congr_deriv hNeg
  exact ⟨hg0, hb.2.2.1, hb.2.2.2, hGamma, hInv, hMetric, hInverse⟩

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedMetricVariation


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedNativeJetVariation

set_option autoImplicit false

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature CoordinateCovariantJets
open NativeJetVariation
open GaussianCoordinateResidual ActualConstraintJets ActualGaussianFirstOrderSystem
open ActualGaussianFiniteCKAdapter ActualGaussianHolonomicity
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

def metricFamily (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) :
    Parameter (ActualFiniteWaveConstraintData.parameterCount N) → MetricField :=
  fun p => GaussianCoordinateResidual.metric
    (recoveredGamma (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG) p)

def inverseFamily (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) :
    Parameter (ActualFiniteWaveConstraintData.parameterCount N) → MetricField :=
  fun p x => (metricFamily N VG p x)⁻¹

private def matrixEntry (a b : Index) : Matrix Index Index ℂ →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) b : (Index → ℂ) →L[ℂ] ℂ).comp
    (ContinuousLinearMap.proj (R := ℂ) a : (Matrix Index Index ℂ) →L[ℂ] (Index → ℂ))

private theorem matrixEntry_apply (a b : Index) (M : Matrix Index Index ℂ) :
    matrixEntry a b M = M a b := by
  unfold matrixEntry
  rfl

private theorem matrix_entries
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix Index Index ℂ} {u : E} (hM : AnalyticAt ℂ M u) (a b : Index) :
    AnalyticAt ℂ (fun z => M z a b) u := by
  have h : AnalyticAt ℂ (fun z : E => matrixEntry a b (M z)) u := by
    simpa only [Function.comp_def] using!
      ((matrixEntry a b).analyticAt (M u)).comp (f := M) hM
  exact h.congr (Filter.Eventually.of_forall (fun z => matrixEntry_apply a b (M z)))

private theorem det_ne_zero_of_right_inverse (A B : Matrix Index Index ℂ)
    (h : A * B = 1) : A.det ≠ 0 := by
  have he : A.det * B.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det h
  intro hz
  rw [hz, zero_mul] at he
  exact zero_ne_one he

private theorem ordinary_inverse_eq (A B : Matrix Index Index ℂ)
    (hd : A.det ≠ 0) (h : A * B = 1) : A⁻¹ = B := by
  have hi : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hd)
  calc
    A⁻¹ = A⁻¹ * 1 := (mul_one _).symm
    _ = A⁻¹ * (A * B) := congrArg (fun X : Matrix Index Index ℂ => A⁻¹ * X) h.symm
    _ = (A⁻¹ * A) * B := (mul_assoc _ _ _).symm
    _ = B := by rw [hi, one_mul]

/-- Generic proof helper ONLY:the caller below supplies these hypotheses
from the same actual metric and its computed ordinary inverse. -/
private theorem geometry_analytic
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (g inv : P → MetricField) {u : P × Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun z : P × Point => g z.1 z.2 a b) u)
    (hi : ∀ a b, AnalyticAt ℂ (fun z : P × Point => inv z.1 z.2 a b) u) :
    (∀ b c m, AnalyticAt ℂ (fun z : P × Point =>
      connection (g z.1) (inv z.1) z.2 b c m) u) ∧
    (∀ v, AnalyticAt ℂ (fun z : P × Point =>
      weylField (g z.1) (inv z.1) z.2 v) u) := by
  have hFirst (a b c : Index) : AnalyticAt ℂ (fun z : P × Point =>
      metricFirst (g z.1) z.2 a b c) u := by
    simpa only [metricFirst, MultiParameterNativeJets.coordinatePartial] using!
      MultiParameterNativeJets.analyticAt_coordinatePartial (hg b c) a
  have hLower (b c n : Index) : AnalyticAt ℂ (fun z : P × Point =>
      lowerConnection (metricFirst (g z.1) z.2) b c n) u := by
    simpa only [lowerConnection] using!
      (((hFirst b c n).fun_add (hFirst c b n)).fun_sub (hFirst n b c)).div_const (c := (2 : ℂ))
  have hGamma (b c m : Index) : AnalyticAt ℂ (fun z : P × Point =>
      connection (g z.1) (inv z.1) z.2 b c m) u := by
    simp only [connection, Matrix.mulVec, dotProduct]
    apply Finset.analyticAt_fun_sum Finset.univ
    intro n _
    exact (hi m n).fun_mul (hLower b c n)
  have hDGamma (a b c m : Index) : AnalyticAt ℂ (fun z : P × Point =>
      coordPartial a (fun y => connection (g z.1) (inv z.1) y b c m) z.2) u := by
    simpa only [MultiParameterNativeJets.coordinatePartial] using!
      MultiParameterNativeJets.analyticAt_coordinatePartial (hGamma b c m) a
  have hRaised (a b c m : Index) : AnalyticAt ℂ (fun z : P × Point =>
      raisedCurvature (g z.1) (inv z.1) z.2 a b c m) u := by
    unfold raisedCurvature
    apply ((hDGamma a b c m).fun_sub (hDGamma b a c m)).fun_add
    apply Finset.analyticAt_fun_sum Finset.univ
    intro n _
    exact ((hGamma a n m).fun_mul (hGamma b c n)).fun_sub
      ((hGamma b n m).fun_mul (hGamma a c n))
  have hCurv (a b c d : Index) : AnalyticAt ℂ (fun z : P × Point =>
      curvature (g z.1) (inv z.1) z.2 a b c d) u := by
    unfold curvature
    apply Finset.analyticAt_fun_sum Finset.univ
    intro m _
    exact (hg d m).fun_mul (hRaised a b c m)
  have hRic (b c : Index) : AnalyticAt ℂ (fun z : P × Point =>
      WaveMetricGeometry.ricci (g z.1) (inv z.1) z.2 b c) u := by
    unfold WaveMetricGeometry.ricci
    apply Finset.analyticAt_fun_sum Finset.univ
    intro a _
    apply Finset.analyticAt_fun_sum Finset.univ
    intro d _
    exact (hi a d).fun_mul (hCurv a b c d)
  have hScalar : AnalyticAt ℂ (fun z : P × Point =>
      WaveMetricGeometry.scalarCurvature (g z.1) (inv z.1) z.2) u := by
    unfold WaveMetricGeometry.scalarCurvature
    apply Finset.analyticAt_fun_sum Finset.univ
    intro b _
    apply Finset.analyticAt_fun_sum Finset.univ
    intro c _
    exact (hi b c).fun_mul (hRic b c)
  have hSchouten (b c : Index) : AnalyticAt ℂ (fun z : P × Point =>
      WaveMetricGeometry.schouten (g z.1) (inv z.1) z.2 b c) u := by
    have h := ((hRic b c).fun_sub
      ((hScalar.div_const (c := (6 : ℂ))).fun_mul (hg b c))).div_const (c := (2 : ℂ))
    simpa only [WaveMetricGeometry.schouten] using! h
  have hWeyl (a b c d : Index) : AnalyticAt ℂ (fun z : P × Point =>
      WaveMetricGeometry.weyl (g z.1) (inv z.1) z.2 a b c d) u := by
    simpa only [WaveMetricGeometry.weyl] using!
      ((((hCurv a b c d).fun_sub ((hg a d).fun_mul (hSchouten b c))).fun_add
        ((hg b d).fun_mul (hSchouten a c))).fun_add
          ((hg a c).fun_mul (hSchouten b d))).fun_sub
            ((hg b c).fun_mul (hSchouten a d))
  refine ⟨hGamma, ?_⟩
  intro v
  exact hWeyl (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))

private theorem coord_partial_congr {f h : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] h) (a : Index) : coordPartial a f x = coordPartial a h x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    have h0 : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 (shift x a 0)) :=
      ((continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
    simpa only [shift_zero] using h0
  exact (he.comp_tendsto ht).deriv_eq

/-- Constant metric GERM suffices. No global flat extension and no
independent connection/curvature-zero witness is supplied to the caller. -/
private theorem geometry_zero_of_metric_germ (g inv : MetricField)
    (C : Matrix Index Index ℂ) (hG : g =ᶠ[𝓝 (0 : Point)] (fun _ => C)) :
    ∀ᶠ x : Point in 𝓝 0,
      (∀ b c m, connection g inv x b c m = 0) ∧
      ∀ a b c d, WaveMetricGeometry.weyl g inv x a b c d = 0 := by
  have hGamma : ∀ᶠ x : Point in 𝓝 0, ∀ b c m, connection g inv x b c m = 0 := by
    filter_upwards [hG.eventuallyEq_nhds] with x hx
    have hFirst (a b c : Index) : metricFirst g x a b c = 0 := by
      have he : (fun y => g y b c) =ᶠ[𝓝 x] (fun _ => C b c) :=
        hx.mono (fun y hy => congrArg (fun M : Matrix Index Index ℂ => M b c) hy)
      change coordPartial a (fun y => g y b c) x = 0
      rw [coord_partial_congr he a]
      simp only [coordPartial, deriv_const]
    intro b c m
    simp only [connection, Matrix.mulVec, dotProduct, lowerConnection, hFirst,
      zero_add, sub_zero, zero_div, mul_zero, Finset.sum_const_zero]
  filter_upwards [hGamma, hGamma.eventually_nhds] with x hx hn
  have hDGamma (a b c m : Index) :
      coordPartial a (fun y => connection g inv y b c m) x = 0 := by
    have he : (fun y => connection g inv y b c m) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) :=
      hn.mono (fun y hy => hy b c m)
    rw [coord_partial_congr he a]
    simp only [coordPartial, deriv_const]
  have hRaised (a b c m : Index) : raisedCurvature g inv x a b c m = 0 := by
    simp only [raisedCurvature, hDGamma, hx, zero_mul, sub_zero,
      Finset.sum_const_zero, zero_add]
  have hCurv (a b c d : Index) : curvature g inv x a b c d = 0 := by
    simp only [curvature, hRaised, mul_zero, Finset.sum_const_zero]
  have hRic (b c : Index) : WaveMetricGeometry.ricci g inv x b c = 0 := by
    simp only [WaveMetricGeometry.ricci, hCurv, mul_zero, Finset.sum_const_zero]
  have hScalar : WaveMetricGeometry.scalarCurvature g inv x = 0 := by
    simp only [WaveMetricGeometry.scalarCurvature, hRic, mul_zero, Finset.sum_const_zero]
  have hSchouten (b c : Index) : WaveMetricGeometry.schouten g inv x b c = 0 := by
    simp only [WaveMetricGeometry.schouten, hRic, hScalar, zero_div, zero_mul, sub_zero]
  refine ⟨hx, ?_⟩
  intro a b c d
  simp only [WaveMetricGeometry.weyl, hCurv, hSchouten, mul_zero, sub_zero, zero_add]

private def lineMap (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    JointPartials.Joint →L[ℂ]
      CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) :=
  ((ContinuousLinearMap.pi (fun j => w j •
      (ContinuousLinearMap.fst ℂ ℂ Point))).prod 0).prod
        (ContinuousLinearMap.snd ℂ ℂ Point)

private theorem lineMap_apply (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (z : JointPartials.Joint) :
    lineMap N w z = ((z.1 • w, 0), z.2) := by
  apply Prod.ext
  · apply Prod.ext
    · funext j
      change w j * z.1 = z.1 * w j
      exact mul_comm _ _
    · rfl
  · rfl

private theorem analyticAt_selected_line (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (F : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) → ℂ)
    (hF : AnalyticAt ℂ F 0) :
    AnalyticAt ℂ (fun z : JointPartials.Joint => F ((z.1 • w, 0), z.2)) (0, 0) := by
  have hPull : AnalyticAt ℂ (fun z : JointPartials.Joint => F (lineMap N w z)) (0, 0) := by
    simpa only [Function.comp_def] using!
      hF.comp_of_eq ((lineMap N w).analyticAt (0, 0)) (map_zero _)
  exact hPull.congr (Filter.Eventually.of_forall (fun z => congrArg F (lineMap_apply N w z)))

/-- SAME selected g and literal ordinary inverse:joint LC/Weyl/native
analyticity,background Gamma/Weyl zero germ,and all ordered native-jet
amplitude derivatives as partial jets of the SAME actual Weyl derivative.
No identification of deltaWeyl with the prescribed wave curvature is made. -/
theorem same_selected_geometry_and_native_variation (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    let g := metricFamily N VG
    let inv := inverseFamily N VG
    let gamma := recoveredGamma
      (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG)
    let gLine : ℂ → MetricField := fun s => g (s • w, 0)
    let iLine : ℂ → MetricField := fun s => inv (s • w, 0)
    (∀ u ∈ Metric.ball (0 : CoefficientBase
        (Parameter (ActualFiniteWaveConstraintData.parameterCount N))) r,
      inv u.1 u.2 = GaussianCoordinateResidual.inverse (gamma u.1) u.2 ∧
      (∀ a b m, AnalyticAt ℂ (fun z => connection (g z.1) (inv z.1) z.2 a b m) u) ∧
      (∀ v, AnalyticAt ℂ (fun z => weylField (g z.1) (inv z.1) z.2 v) u) ∧
      ∀ k v, AnalyticAt ℂ (fun z => nativeJet (g z.1) (inv z.1) k z.2 v) u) ∧
    (∀ᶠ x : Point in 𝓝 0,
      (∀ a b m, connection (g (0, 0)) (inv (0, 0)) x a b m = 0) ∧
      ∀ a b c d, WaveMetricGeometry.weyl (g (0, 0)) (inv (0, 0)) x a b c d = 0) ∧
    (∀ k : ℕ, (fun x : Point => fun v : Slots k → Index =>
        deriv (fun s : ℂ => nativeJet (gLine s) (iLine s) k x v) 0) =ᶠ[𝓝 (0 : Point)]
      partialJet (fun y v => deriv (fun s : ℂ => weylField (gLine s) (iLine s) y v) 0) k) ∧
    (∀ (k : ℕ) (v : Slots k → Index),
      deriv (fun s : ℂ => nativeJet (gLine s) (iLine s) k 0 v) 0 =
        partialJet (fun y a => deriv (fun s : ℂ => weylField (gLine s) (iLine s) y a) 0) k 0 v) := by
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let UG := actualFamily q 0 VG
  let gamma := recoveredGamma UG
  let g := metricFamily N VG
  let inv := inverseFamily N VG
  let gLine : ℂ → MetricField := fun s => g (s • w, 0)
  let iLine : ℂ → MetricField := fun s => inv (s • w, 0)
  obtain ⟨hInput, hBackground⟩ :=
    ActualGaussianSelectedMetricVariation.same_selected_metric_inverse_variation
      N rB VC r VG hr hContract w
  have hJoint (u : CoefficientBase (Parameter q)) (hu : u ∈ Metric.ball 0 r) :
      inv u.1 u.2 = GaussianCoordinateResidual.inverse (gamma u.1) u.2 ∧
      (∀ a b m, AnalyticAt ℂ (fun z : CoefficientBase (Parameter q) =>
        connection (g z.1) (inv z.1) z.2 a b m) u) ∧
      (∀ v, AnalyticAt ℂ (fun z : CoefficientBase (Parameter q) =>
        weylField (g z.1) (inv z.1) z.2 v) u) ∧
      ∀ k v, AnalyticAt ℂ (fun z : CoefficientBase (Parameter q) =>
        nativeJet (g z.1) (inv z.1) k z.2 v) u := by
    have hb := hInput u hu
    have hg : AnalyticAt ℂ (fun z : CoefficientBase (Parameter q) => g z.1 z.2) u := by
      simpa only [g, metricFamily] using! hb.2.2.1
    have hProd : g u.1 u.2 * GaussianCoordinateResidual.inverse (gamma u.1) u.2 = 1 :=
      hb.2.2.2.2.1
    have hd : (g u.1 u.2).det ≠ 0 := det_ne_zero_of_right_inverse _ _ hProd
    have hi : AnalyticAt ℂ (fun z : CoefficientBase (Parameter q) => inv z.1 z.2) u := by
      have hInv : AnalyticAt ℂ (fun z : CoefficientBase (Parameter q) =>
          (g z.1 z.2 : Matrix Index Index ℂ)⁻¹) u := by
        simpa only [Function.comp_def] using!
          AnalyticMatrixInverse.analyticAt_inverse_entries
            (fun z : CoefficientBase (Parameter q) => g z.1 z.2) (matrix_entries hg) hd
      exact hInv.congr (Filter.Eventually.of_forall (fun z => rfl))
    obtain ⟨hGamma, hWeyl⟩ := geometry_analytic g inv (matrix_entries hg) (matrix_entries hi)
    refine ⟨ordinary_inverse_eq _ _ hd hProd, hGamma, hWeyl, ?_⟩
    intro k v
    exact MultiParameterNativeJets.analyticAt_nativeJet g inv hWeyl hGamma k v
  have hMetric0 : (fun x : Point => g (0, 0) x) =ᶠ[𝓝 (0 : Point)]
      (fun _ => GaussianCoordinateResidual.metric ActualGaussianZeroAmplitudeBackground.flatGamma 0) := by
    filter_upwards [hBackground] with x hx
    exact hx.2.1.trans
      (show GaussianCoordinateResidual.metric ActualGaussianZeroAmplitudeBackground.flatGamma x =
        GaussianCoordinateResidual.metric ActualGaussianZeroAmplitudeBackground.flatGamma 0 from rfl)
  have hZero := geometry_zero_of_metric_germ (g (0, 0)) (inv (0, 0)) _ hMetric0
  have hAt := hJoint (0 : CoefficientBase (Parameter q)) (Metric.mem_ball_self hr)
  have hGammaLine (a b m : Index) : AnalyticAt ℂ (fun z : JointPartials.Joint =>
      connection (gLine z.1) (iLine z.1) z.2 a b m) (0, 0) := by
    exact analyticAt_selected_line N w
      (fun p : CoefficientBase (Parameter q) => connection (g p.1) (inv p.1) p.2 a b m)
      (hAt.2.1 a b m)
  have hWeylLine (v : Slots 0 → Index) : AnalyticAt ℂ (fun z : JointPartials.Joint =>
      weylField (gLine z.1) (iLine z.1) z.2 v) (0, 0) := by
    exact analyticAt_selected_line N w
      (fun p : CoefficientBase (Parameter q) => weylField (g p.1) (inv p.1) p.2 v)
      (hAt.2.2.1 v)
  have hGamma0 : ∀ᶠ x : Point in 𝓝 0, ∀ a b m, connection (gLine 0) (iLine 0) x a b m = 0 := by
    simpa only [gLine, iLine, zero_smul] using hZero.mono (fun x hx => hx.1)
  have hWeyl0 : ∀ᶠ x : Point in 𝓝 0, ∀ a b c d,
      WaveMetricGeometry.weyl (gLine 0) (iLine 0) x a b c d = 0 := by
    simpa only [gLine, iLine, zero_smul] using hZero.mono (fun x hx => hx.2)
  have hNative (k : ℕ) := NativeJetVariationGerm.deriv_nativeJet_zero_germ
    gLine iLine 0 hWeylLine hGammaLine hWeyl0 hGamma0 k
  refine ⟨hJoint, hZero, hNative, ?_⟩
  intro k v
  exact congrFun (hNative k).eq_of_nhds v

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedNativeJetVariation


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedTTExistence

set_option autoImplicit false

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open ActualConstraintJets
open GaussianCoordinateResidual GaussianCoordinateConnection
open ActualGaussianFirstOrderSystem ActualGaussianFiniteCKAdapter ActualGaussianHolonomicity
open scoped Topology
open Filter

/-- One SAME selected joint Einstein family,with all old data and the
specified amplitude variation for each w. The Point germ may depend on w. -/
theorem exists_same_selected_einstein_with_tt_variations (N : Nat) :
    ∃ rB : ℝ, 0 < rB ∧
    ∃ VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
        (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
    ∃ r : ℝ, 0 < r ∧ r ≤ rB ∧
    ∃ VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
      ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG ∧
      ActualGaussianSelectedZeroAmplitudeConstraint.ConstraintZeroSlice N VC r ∧
      ActualGaussianSelectedZeroAmplitudeFlow.InitialFlatSlice N VC VG ∧
      (let UG := actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
       let c : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) := ((0, 0), 0)
       (∀ v ∈ Metric.ball c r,
         ActualGaussianFirstOrderSystem.Equation v.1.2 (fun y => UG (v.1, y)) v.2) ∧
       ActualGaussianSelectedInitialResiduals.InitialResidualsOnPlane
         (ActualFiniteWaveConstraintData.parameterCount N) 0 UG r ∧
       (∀ v ∈ Metric.ball c r,
         hamiltonian (recoveredGamma UG v.1) v.1.2 v.2 = 0 ∧
           ∀ i, momentum (recoveredGamma UG v.1) v.2 i = 0) ∧
       ∀ v ∈ Metric.ball c r, ∀ a b : Index,
         WaveMetricGeometry.ricci
           (GaussianCoordinateResidual.metric (recoveredGamma UG v.1))
           (inverse (recoveredGamma UG v.1)) v.2 a b =
           v.1.2 * GaussianCoordinateResidual.metric (recoveredGamma UG v.1) v.2 a b) ∧
      ActualGaussianFlatInitializedUniqueness.WholePointFlatBackground N VG r ∧
      ∀ w : ActualFiniteWaveConstraintData.FiniteParameters N,
        ∀ᶠ x : Point in 𝓝 0,
          HasDerivAt
            (fun s : ℂ => actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG
              ((s • w, 0), x))
            (ActualTTGaussianLinearizedEquation.variationState N
              (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x) 0 := by
  obtain ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, hZero, hInitial, hRest, hWhole⟩ :=
    ActualGaussianFlatInitializedUniqueness.exists_same_selected_einstein_with_flat_background N
  refine ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, hZero, hInitial, hRest, hWhole, ?_⟩
  intro w
  exact ActualGaussianSelectedTTVariation.same_selected_tt_variation N rB VC r VG hr hContract w

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedTTExistence


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedWeylFirstVariation

set_option autoImplicit false

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature CoordinateCovariantJets
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintJets
open CKConstraintNormal
open ActualGaussianFirstOrderSystem ActualGaussianFiniteCKAdapter ActualGaussianHolonomicity
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

def modelGamma (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (s : ℂ) : SpatialField := fun x =>
  (1 : SpatialMatrix) + s • ActualTTGaussianWave.H N
    (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x

def modelMetric (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (s : ℂ) : MetricField := GaussianCoordinateResidual.metric (modelGamma N w s)

def modelInverse (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (s : ℂ) : MetricField := fun x => (modelMetric N w s x : Matrix Index Index ℂ)⁻¹

private abbrev Joint := JointPartials.Joint
private abbrev Param (N : Nat) := Parameter (ActualFiniteWaveConstraintData.parameterCount N)

/-- A PROVED-calculus relation,not an existence/closure witness:ordinary
joint analyticity,parameter0 values,and actual parameter derivatives. -/
private def FirstEq (f g : Joint → ℂ) : Prop :=
  AnalyticAt ℂ f ((0 : ℂ), (0 : Point)) ∧
  AnalyticAt ℂ g ((0 : ℂ), (0 : Point)) ∧
  (fun x : Point => f (0, x)) =ᶠ[𝓝 0] (fun x => g (0, x)) ∧
  (fun x : Point => deriv (fun s : ℂ => f (s, x)) 0) =ᶠ[𝓝 0]
    (fun x => deriv (fun s : ℂ => g (s, x)) 0)

private theorem analytic_near {f : Joint → ℂ} (h : AnalyticAt ℂ f (0, 0)) :
    ∀ᶠ x : Point in 𝓝 0, AnalyticAt ℂ f (0, x) := by
  have ht : Tendsto (fun x : Point => ((0 : ℂ), x)) (𝓝 0) (𝓝 ((0 : ℂ), (0 : Point))) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  exact ht.eventually h.eventually_analyticAt

private theorem derivative_near {f : Joint → ℂ} (h : AnalyticAt ℂ f (0, 0)) :
    ∀ᶠ x : Point in 𝓝 0,
      HasDerivAt (fun s : ℂ => f (s, x)) (deriv (fun s : ℂ => f (s, x)) 0) 0 := by
  filter_upwards [analytic_near h] with x hx
  exact (hx.comp (f := fun s : ℂ => (s, x))
    (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt

private theorem first_const (c : ℂ) : FirstEq (fun _ => c) (fun _ => c) :=
  ⟨analyticAt_const, analyticAt_const,
    Filter.Eventually.of_forall (fun _ => rfl), Filter.Eventually.of_forall (fun _ => rfl)⟩

private theorem first_add {f g F G : Joint → ℂ} (hf : FirstEq f F) (hg : FirstEq g G) :
    FirstEq (fun z => f z + g z) (fun z => F z + G z) := by
  refine ⟨hf.1.fun_add hg.1, hf.2.1.fun_add hg.2.1, ?_, ?_⟩
  · filter_upwards [hf.2.2.1, hg.2.2.1] with x hx hy
    rw [hx, hy]
  · filter_upwards [derivative_near hf.1, derivative_near hg.1,
      derivative_near hf.2.1, derivative_near hg.2.1, hf.2.2.2, hg.2.2.2]
      with x hdf hdg hdF hdG hx hy
    rw [(hdf.fun_add hdg).deriv, (hdF.fun_add hdG).deriv, hx, hy]

private theorem first_sub {f g F G : Joint → ℂ} (hf : FirstEq f F) (hg : FirstEq g G) :
    FirstEq (fun z => f z - g z) (fun z => F z - G z) := by
  refine ⟨hf.1.fun_sub hg.1, hf.2.1.fun_sub hg.2.1, ?_, ?_⟩
  · filter_upwards [hf.2.2.1, hg.2.2.1] with x hx hy
    rw [hx, hy]
  · filter_upwards [derivative_near hf.1, derivative_near hg.1,
      derivative_near hf.2.1, derivative_near hg.2.1, hf.2.2.2, hg.2.2.2]
      with x hdf hdg hdF hdG hx hy
    rw [(hdf.fun_sub hdg).deriv, (hdF.fun_sub hdG).deriv, hx, hy]

private theorem first_mul {f g F G : Joint → ℂ} (hf : FirstEq f F) (hg : FirstEq g G) :
    FirstEq (fun z => f z * g z) (fun z => F z * G z) := by
  refine ⟨hf.1.fun_mul hg.1, hf.2.1.fun_mul hg.2.1, ?_, ?_⟩
  · filter_upwards [hf.2.2.1, hg.2.2.1] with x hx hy
    rw [hx, hy]
  · filter_upwards [derivative_near hf.1, derivative_near hg.1,
      derivative_near hf.2.1, derivative_near hg.2.1,
      hf.2.2.1, hg.2.2.1, hf.2.2.2, hg.2.2.2]
      with x hdf hdg hdF hdG hxf hxg hdf0 hdg0
    rw [(hdf.fun_mul hdg).deriv, (hdF.fun_mul hdG).deriv, hxf, hxg, hdf0, hdg0]

private theorem first_div_const {f F : Joint → ℂ} (hf : FirstEq f F) (c : ℂ) :
    FirstEq (fun z => f z / c) (fun z => F z / c) := by
  simpa only [div_eq_mul_inv] using first_mul hf (first_const c⁻¹)

private theorem first_sum {ι : Type*} [Fintype ι] (f F : ι → Joint → ℂ)
    (h : ∀ i, FirstEq (f i) (F i)) :
    FirstEq (fun z => ∑ i, f i z) (fun z => ∑ i, F i z) := by
  classical
  have hh (s : Finset ι) : FirstEq (fun z => ∑ i ∈ s, f i z) (fun z => ∑ i ∈ s, F i z) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using first_const 0
    | @insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using first_add (h i) ih
  exact hh Finset.univ

private theorem coord_congr {f g : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] g) (a : Index) : coordPartial a f x = coordPartial a g x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    have h0 : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 (shift x a 0)) :=
      ((continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
    simpa only [shift_zero] using h0
  exact (he.comp_tendsto ht).deriv_eq

private theorem first_partial {f F : Joint → ℂ} (hf : FirstEq f F) (a : Index) :
    FirstEq (JointPartials.coordinatePartial a f) (JointPartials.coordinatePartial a F) := by
  refine ⟨JointPartials.analyticAt_coordinatePartial hf.1 a,
    JointPartials.analyticAt_coordinatePartial hf.2.1 a, ?_, ?_⟩
  · filter_upwards [hf.2.2.1.eventuallyEq_nhds] with x hx
    exact coord_congr hx a
  · filter_upwards [analytic_near hf.1, analytic_near hf.2.1,
      hf.2.2.2.eventuallyEq_nhds] with x hfx hFx hx
    have h1 := JointPartials.deriv_orderedPartial [a] hfx
    have h2 := JointPartials.deriv_orderedPartial [a] hFx
    calc
      _ = coordPartial a (fun y => deriv (fun s : ℂ => f (s, y)) 0) x := by
        simpa only [JointPartials.coordinatePartial, OrderedWaveJets.orderedPartial] using h1
      _ = coordPartial a (fun y => deriv (fun s : ℂ => F (s, y)) 0) x := coord_congr hx a
      _ = _ := by
        simpa only [JointPartials.coordinatePartial, OrderedWaveJets.orderedPartial] using h2.symm

/-- Actual finite formulas,including BOTH ordinary coordinate derivatives
of the LC connection. No curvature or closure witness is input. -/
private theorem geometry_first (g i G I : ℂ → MetricField)
    (hg : ∀ a b, FirstEq (fun z => g z.1 z.2 a b) (fun z => G z.1 z.2 a b))
    (hi : ∀ a b, FirstEq (fun z => i z.1 z.2 a b) (fun z => I z.1 z.2 a b)) :
    ∀ a b c d, FirstEq
      (fun z => WaveMetricGeometry.weyl (g z.1) (i z.1) z.2 a b c d)
      (fun z => WaveMetricGeometry.weyl (G z.1) (I z.1) z.2 a b c d) := by
  have hFirst (a b c : Index) : FirstEq
      (fun z => metricFirst (g z.1) z.2 a b c)
      (fun z => metricFirst (G z.1) z.2 a b c) := first_partial (hg b c) a
  have hLower (b c n : Index) : FirstEq
      (fun z => lowerConnection (metricFirst (g z.1) z.2) b c n)
      (fun z => lowerConnection (metricFirst (G z.1) z.2) b c n) := by
    simpa only [lowerConnection] using first_div_const
      (first_sub (first_add (hFirst b c n) (hFirst c b n)) (hFirst n b c)) 2
  have hConn (b c m : Index) : FirstEq
      (fun z => connection (g z.1) (i z.1) z.2 b c m)
      (fun z => connection (G z.1) (I z.1) z.2 b c m) := by
    simpa only [connection, Matrix.mulVec, dotProduct] using
      first_sum _ _ (fun n => first_mul (hi m n) (hLower b c n))
  have hDC (a b c m : Index) : FirstEq
      (fun z => coordPartial a (fun y => connection (g z.1) (i z.1) y b c m) z.2)
      (fun z => coordPartial a (fun y => connection (G z.1) (I z.1) y b c m) z.2) :=
    first_partial (hConn b c m) a
  have hRaised (a b c m : Index) : FirstEq
      (fun z => raisedCurvature (g z.1) (i z.1) z.2 a b c m)
      (fun z => raisedCurvature (G z.1) (I z.1) z.2 a b c m) := by
    simpa only [raisedCurvature] using first_add (first_sub (hDC a b c m) (hDC b a c m))
      (first_sum _ _ (fun n => first_sub
        (first_mul (hConn a n m) (hConn b c n)) (first_mul (hConn b n m) (hConn a c n))))
  have hCurv (a b c d : Index) : FirstEq
      (fun z => curvature (g z.1) (i z.1) z.2 a b c d)
      (fun z => curvature (G z.1) (I z.1) z.2 a b c d) := by
    simpa only [curvature] using first_sum _ _ (fun m => first_mul (hg d m) (hRaised a b c m))
  have hRic (b c : Index) : FirstEq
      (fun z => WaveMetricGeometry.ricci (g z.1) (i z.1) z.2 b c)
      (fun z => WaveMetricGeometry.ricci (G z.1) (I z.1) z.2 b c) := by
    simpa only [WaveMetricGeometry.ricci] using
      first_sum _ _ (fun a => first_sum _ _ (fun d => first_mul (hi a d) (hCurv a b c d)))
  have hScalar : FirstEq
      (fun z => WaveMetricGeometry.scalarCurvature (g z.1) (i z.1) z.2)
      (fun z => WaveMetricGeometry.scalarCurvature (G z.1) (I z.1) z.2) := by
    simpa only [WaveMetricGeometry.scalarCurvature] using
      first_sum _ _ (fun b => first_sum _ _ (fun c => first_mul (hi b c) (hRic b c)))
  have hSch (b c : Index) : FirstEq
      (fun z => WaveMetricGeometry.schouten (g z.1) (i z.1) z.2 b c)
      (fun z => WaveMetricGeometry.schouten (G z.1) (I z.1) z.2 b c) := by
    simpa only [WaveMetricGeometry.schouten] using first_div_const
      (first_sub (hRic b c) (first_mul (first_div_const hScalar 6) (hg b c))) 2
  intro a b c d
  simpa only [WaveMetricGeometry.weyl] using
    first_sub (first_add (first_add (first_sub (hCurv a b c d)
      (first_mul (hg a d) (hSch b c))) (first_mul (hg b d) (hSch a c)))
      (first_mul (hg a c) (hSch b d))) (first_mul (hg b c) (hSch a d))

private def matrixEntry (a b : Index) : Matrix Index Index ℂ →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) b : (Index → ℂ) →L[ℂ] ℂ).comp
    (ContinuousLinearMap.proj (R := ℂ) a : Matrix Index Index ℂ →L[ℂ] (Index → ℂ))

private theorem matrixEntry_apply (a b : Index) (M : Matrix Index Index ℂ) :
    matrixEntry a b M = M a b := by
  unfold matrixEntry
  rfl

private theorem matrix_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix Index Index ℂ} {u : E} (hM : AnalyticAt ℂ M u) (a b : Index) :
    AnalyticAt ℂ (fun z => M z a b) u := by
  have h : AnalyticAt ℂ (fun z : E => matrixEntry a b (M z)) u := by
    simpa only [Function.comp_def] using!
      ((matrixEntry a b).analyticAt (M u)).comp (f := M) hM
  exact h.congr (Filter.Eventually.of_forall (fun z => matrixEntry_apply a b (M z)))

private def spatialEntry (i j : SpatialIndex) : SpatialMatrix →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) j : (SpatialIndex → ℂ) →L[ℂ] ℂ).comp
    (ContinuousLinearMap.proj (R := ℂ) i : SpatialMatrix →L[ℂ] (SpatialIndex → ℂ))

private theorem spatialEntry_apply (i j : SpatialIndex) (M : SpatialMatrix) :
    spatialEntry i j M = M i j := rfl

private theorem spatial_entries_analytic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E → SpatialMatrix} {u : E} (hA : AnalyticAt ℂ A u) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun z => A z i j) u := by
  have h := ((spatialEntry i j).analyticAt (A u)).comp (f := A) hA
  simpa only [Function.comp_def, spatialEntry_apply] using! h

private theorem spatial_entry_derivative {A : ℂ → SpatialMatrix} {H : SpatialMatrix}
    (hA : HasDerivAt A H 0) (i j : SpatialIndex) :
    HasDerivAt (fun s : ℂ => A s i j) (H i j) 0 := by
  have h := (spatialEntry i j).hasFDerivAt.comp_hasDerivAt 0 hA
  simpa only [Function.comp_def, spatialEntry_apply] using! h

private def insertion : SpatialMatrix →L[ℂ] Matrix Index Index ℂ :=
  ContinuousLinearMap.pi (R := ℂ) (fun a : Index =>
    ContinuousLinearMap.pi (R := ℂ) (fun b : Index =>
      Fin.cases (0 : SpatialMatrix →L[ℂ] ℂ) (fun i : SpatialIndex => Fin.cases 0
        (fun j : SpatialIndex => spatialEntry i j) (chartIndex.symm b)) (chartIndex.symm a)))

private theorem insertion_chart (M : SpatialMatrix) (a b : Fin 4) :
    insertion M (chartIndex a) (chartIndex b) =
      Fin.cases (0 : ℂ) (fun i : SpatialIndex =>
        Fin.cases 0 (fun j : SpatialIndex => M i j) b) a := by
  have hEval : insertion M (chartIndex a) (chartIndex b) =
      (Fin.cases (motive := fun _ : Fin 4 => SpatialMatrix →L[ℂ] ℂ)
        (0 : SpatialMatrix →L[ℂ] ℂ)
        (fun i : SpatialIndex => Fin.cases (motive := fun _ : Fin 4 => SpatialMatrix →L[ℂ] ℂ)
          0 (fun j : SpatialIndex => spatialEntry i j)
          (chartIndex.symm (chartIndex b))) (chartIndex.symm (chartIndex a))) M := rfl
  have he : insertion M (chartIndex a) (chartIndex b) =
      (Fin.cases (motive := fun _ : Fin 4 => SpatialMatrix →L[ℂ] ℂ)
        (0 : SpatialMatrix →L[ℂ] ℂ)
        (fun i : SpatialIndex => Fin.cases (motive := fun _ : Fin 4 => SpatialMatrix →L[ℂ] ℂ)
          0 (fun j : SpatialIndex => spatialEntry i j) b) a) M := by
    simpa only [Equiv.symm_apply_apply] using! hEval
  refine he.trans ?_
  refine Fin.cases ?_ (fun i => ?_) a
  · rfl
  · refine Fin.cases ?_ (fun j => ?_) b
    · rfl
    · exact spatialEntry_apply i j M

private theorem insertion_neg (M : SpatialMatrix) : insertion (-M) = -insertion M := by
  ext a b
  obtain ⟨a, rfl⟩ := chartIndex.surjective a
  obtain ⟨b, rfl⟩ := chartIndex.surjective b
  change insertion (-M) (chartIndex a) (chartIndex b) =
    -(insertion M (chartIndex a) (chartIndex b))
  simp only [insertion_chart]
  refine Fin.cases ?_ (fun i => ?_) a
  · change (0 : ℂ) = -0
    exact (neg_zero : -(0 : ℂ) = 0).symm
  · refine Fin.cases ?_ (fun j => ?_) b
    · change (0 : ℂ) = -0
      exact (neg_zero : -(0 : ℂ) = 0).symm
    · rfl

private theorem affine_metric (gamma : SpatialField) (x : Point) :
    GaussianCoordinateResidual.metric gamma x =
      GaussianCoordinateResidual.metric (fun _ => (0 : SpatialMatrix)) 0 + insertion (gamma x) := by
  ext a b
  obtain ⟨a, rfl⟩ := chartIndex.surjective a
  obtain ⟨b, rfl⟩ := chartIndex.surjective b
  change GaussianCoordinateResidual.metric gamma x (chartIndex a) (chartIndex b) =
    GaussianCoordinateResidual.metric (fun _ => (0 : SpatialMatrix)) 0
      (chartIndex a) (chartIndex b) + insertion (gamma x) (chartIndex a) (chartIndex b)
  rw [insertion_chart]
  simp only [GaussianCoordinateResidual.metric, Equiv.symm_apply_apply]
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b <;> simp [blockMetric]
  · refine Fin.cases ?_ (fun j => ?_) b <;> simp [blockMetric]

private theorem insertion_wave (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (x : Point) :
    insertion (ActualTTGaussianWave.H N (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x) =
      ActualGaussianSelectedMetricVariation.metricPerturbation N w x := by
  ext a b
  obtain ⟨a, rfl⟩ := chartIndex.surjective a
  obtain ⟨b, rfl⟩ := chartIndex.surjective b
  have he := insertion_chart (ActualTTGaussianWave.H N
    (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x) a b
  simpa only [ActualGaussianSelectedMetricVariation.metricPerturbation,
    Equiv.symm_apply_apply] using! he

private theorem model_gamma_analytic (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (u : Joint) :
    AnalyticAt ℂ (fun z : Joint => modelGamma N w z.1 z.2) u := by
  have hH : AnalyticAt ℂ (fun z : Joint => ActualTTGaussianWave.H N
      (ActualFiniteWaveConstraintData.amplitudeIsometry N w) z.2) u := by
    apply AnalyticAt.pi
    intro i
    apply AnalyticAt.pi
    intro j
    exact ((ActualTTGaussianWave.analyticAt_H_L N
      (ActualFiniteWaveConstraintData.amplitudeIsometry N w, u.2) i j).1).comp
        (f := fun z : Joint => (ActualFiniteWaveConstraintData.amplitudeIsometry N w, z.2))
        (analyticAt_const.prod analyticAt_snd)
  exact analyticAt_const.fun_add (analyticAt_fst.fun_smul hH)

private theorem model_metric_analytic (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (u : Joint) :
    AnalyticAt ℂ (fun z : Joint => modelMetric N w z.1 z.2) u := by
  let C : Matrix Index Index ℂ :=
    GaussianCoordinateResidual.metric (fun _ => (0 : SpatialMatrix)) 0
  have hC : AnalyticAt ℂ (fun _ : Joint => C) u := analyticAt_const
  have hIns : AnalyticAt ℂ (fun z : Joint => insertion (modelGamma N w z.1 z.2)) u := by
    simpa only [Function.comp_def] using!
      (insertion.analyticAt (modelGamma N w u.1 u.2)).comp
        (f := fun z : Joint => modelGamma N w z.1 z.2) (model_gamma_analytic N w u)
  have h : AnalyticAt ℂ (fun z : Joint => C + insertion (modelGamma N w z.1 z.2)) u :=
    hC.fun_add hIns
  have he (z : Joint) : C + insertion (modelGamma N w z.1 z.2) = modelMetric N w z.1 z.2 := by
    simpa only [C, modelMetric] using! (affine_metric (modelGamma N w z.1) z.2).symm
  exact h.congr (Filter.Eventually.of_forall he)

private theorem det_ne_of_right_inverse (A B : Matrix Index Index ℂ) (h : A * B = 1) :
    A.det ≠ 0 := by
  have he : A.det * B.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det h
  intro hz
  rw [hz, zero_mul] at he
  exact zero_ne_one he

private theorem ordinary_inverse_eq (A B : Matrix Index Index ℂ) (h : A * B = 1) : A⁻¹ = B := by
  have hi := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (det_ne_of_right_inverse A B h))
  calc
    A⁻¹ = A⁻¹ * 1 := (mul_one _).symm
    _ = A⁻¹ * (A * B) := congrArg (fun Z : Matrix Index Index ℂ => A⁻¹ * Z) h.symm
    _ = (A⁻¹ * A) * B := (mul_assoc _ _ _).symm
    _ = B := by rw [hi, one_mul]

private theorem model_inverse_analytic (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    AnalyticAt ℂ (fun z : Joint => modelInverse N w z.1 z.2) (0, 0) := by
  have hd : (modelGamma N w 0 0).det ≠ 0 := by
    change ((1 : SpatialMatrix) + (0 : ℂ) • _).det ≠ 0
    simpa only [zero_smul, add_zero, Matrix.det_one] using (one_ne_zero : (1 : ℂ) ≠ 0)
  have hProd := (GaussianCoordinateResidual.metric_inverse (modelGamma N w 0) 0 hd).1
  exact AnalyticMatrixInverse.analyticAt_inverse_entries
    (fun z : Joint => modelMetric N w z.1 z.2)
    (matrix_entries (model_metric_analytic N w (0, 0)))
    (det_ne_of_right_inverse _ _ hProd)

/-- Entrywise inverse differentiation in the ORIGINAL Elementwise norm.
Private B259 helpers are not imported or assumed. -/
private theorem inverse_derivative_identity {A : ℂ → SpatialMatrix} {H : SpatialMatrix}
    (hA : AnalyticAt ℂ A 0) (hD : HasDerivAt A H 0) (h0 : A 0 = 1) :
    HasDerivAt (fun s : ℂ => (A s)⁻¹) (-H) 0 := by
  have heA (i j : SpatialIndex) : AnalyticAt ℂ (fun s => A s i j) 0 :=
    spatial_entries_analytic hA i j
  have hd : (A 0).det ≠ 0 := by rw [h0, Matrix.det_one]; exact one_ne_zero
  have hiA := AnalyticMatrixInverse.analyticAt_inverse_entries A heA hd
  let D := deriv (fun s : ℂ => (A s)⁻¹) 0
  have hI : HasDerivAt (fun s : ℂ => (A s)⁻¹) D 0 := hiA.differentiableAt.hasDerivAt
  have hUnit : ∀ᶠ s : ℂ in 𝓝 0, (A s).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det A heA).continuousAt.eventually_ne hd
  have hEntry (i j : SpatialIndex) : D i j = -H i j := by
    have hLeft (k : SpatialIndex) : HasDerivAt (fun s : ℂ => A s i k) (H i k) 0 :=
      spatial_entry_derivative hD i k
    have hRight (k : SpatialIndex) : HasDerivAt (fun s : ℂ => (A s)⁻¹ k j) (D k j) 0 :=
      spatial_entry_derivative hI k j
    have hp : HasDerivAt (fun s : ℂ => ∑ k : SpatialIndex, A s i k * (A s)⁻¹ k j)
        (∑ k : SpatialIndex, (H i k * (A 0)⁻¹ k j + A 0 i k * D k j)) 0 := by
      simpa only [] using! HasDerivAt.fun_sum (u := Finset.univ)
        (fun k _ => (hLeft k).fun_mul (hRight k))
    have he : (fun s : ℂ => ∑ k : SpatialIndex, A s i k * (A s)⁻¹ k j) =ᶠ[𝓝 0]
        (fun _ => (1 : SpatialMatrix) i j) := by
      filter_upwards [hUnit] with s hs
      simpa only [Matrix.mul_apply] using congrArg (fun M : SpatialMatrix => M i j)
        (Matrix.mul_nonsing_inv (A s) (isUnit_iff_ne_zero.mpr hs))
    have hc : HasDerivAt
        (fun s : ℂ => ∑ k : SpatialIndex, A s i k * (A s)⁻¹ k j) 0 0 :=
      (hasDerivAt_const (0 : ℂ) ((1 : SpatialMatrix) i j)).congr_of_eventuallyEq he
    have hz : H i j + D i j = 0 := by
      simpa [h0, Matrix.one_apply, Finset.sum_add_distrib, mul_ite, ite_mul] using! hp.unique hc
    calc
      D i j = (H i j + D i j) - H i j := by ring
      _ = -H i j := by rw [hz]; ring
  apply hI.congr_deriv
  ext i j
  exact hEntry i j

private theorem model_derivatives (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (x : Point) :
    HasDerivAt (fun s : ℂ => modelMetric N w s x)
      (ActualGaussianSelectedMetricVariation.metricPerturbation N w x) 0 ∧
    HasDerivAt (fun s : ℂ => modelInverse N w s x)
      (-(ActualGaussianSelectedMetricVariation.metricPerturbation N w x)) 0 := by
  let H := ActualTTGaussianWave.H N (ActualFiniteWaveConstraintData.amplitudeIsometry N w)
  let C := GaussianCoordinateResidual.metric (fun _ => (0 : SpatialMatrix)) 0
  have hGamma : HasDerivAt (fun s : ℂ => modelGamma N w s x) (H x) 0 :=
    DirectionalDerivatives.hasDerivAt_affine_line (1 : SpatialMatrix) (H x)
  have hGammaAn : AnalyticAt ℂ (fun s : ℂ => modelGamma N w s x) 0 :=
    (model_gamma_analytic N w (0, x)).comp (f := fun s : ℂ => (s, x))
      (analyticAt_id.prod analyticAt_const)
  have h0 : modelGamma N w 0 x = 1 := by
    simp only [modelGamma, zero_smul, add_zero]
  have hInv := inverse_derivative_identity hGammaAn hGamma h0
  have hM : HasDerivAt (fun s : ℂ => modelMetric N w s x)
      (ActualGaussianSelectedMetricVariation.metricPerturbation N w x) 0 := by
    have h := (insertion.hasFDerivAt.comp_hasDerivAt 0 hGamma).const_add C
    have he : (fun s : ℂ => modelMetric N w s x) =
        (fun s => C + insertion (modelGamma N w s x)) :=
      funext (fun s => affine_metric (modelGamma N w s) x)
    rw [he]
    exact h.congr_deriv (insertion_wave N w x)
  have hBlock : HasDerivAt
      (fun s : ℂ => GaussianCoordinateResidual.inverse (modelGamma N w s) x)
      (-(ActualGaussianSelectedMetricVariation.metricPerturbation N w x)) 0 := by
    have h := (insertion.hasFDerivAt.comp_hasDerivAt 0 hInv).const_add C
    have he : (fun s : ℂ => GaussianCoordinateResidual.inverse (modelGamma N w s) x) =
        (fun s => C + insertion ((modelGamma N w s x)⁻¹)) :=
      funext (fun s => affine_metric (fun y => (modelGamma N w s y)⁻¹) x)
    rw [he]
    have hNeg : insertion (-(H x)) =
        -(ActualGaussianSelectedMetricVariation.metricPerturbation N w x) :=
      (insertion_neg (H x)).trans
        (congrArg (fun M : Matrix Index Index ℂ => -M) (insertion_wave N w x))
    exact h.congr_deriv hNeg
  have hUnit : ∀ᶠ s : ℂ in 𝓝 0, (modelGamma N w s x).det ≠ 0 := by
    have he (i j : SpatialIndex) : AnalyticAt ℂ (fun s : ℂ => modelGamma N w s x i j) 0 :=
      spatial_entries_analytic hGammaAn i j
    apply (AnalyticMatrixInverse.analyticAt_det _ he).continuousAt.eventually_ne
    rw [h0, Matrix.det_one]
    exact one_ne_zero
  have hEq : (fun s : ℂ => modelInverse N w s x) =ᶠ[𝓝 0]
      (fun s => GaussianCoordinateResidual.inverse (modelGamma N w s) x) := by
    filter_upwards [hUnit] with s hs
    exact ordinary_inverse_eq _ _
      (GaussianCoordinateResidual.metric_inverse (modelGamma N w s) x hs).1
  exact ⟨hM, hBlock.congr_of_eventuallyEq hEq⟩

private theorem model_zero (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (x : Point) :
    modelMetric N w 0 x =
      GaussianCoordinateResidual.metric ActualGaussianZeroAmplitudeBackground.flatGamma x := by
  unfold modelMetric modelGamma
  simp only [zero_smul, add_zero]
  rfl

private def lineMap (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    Joint →L[ℂ] CoefficientBase (Param N) :=
  ((ContinuousLinearMap.pi (fun j => w j •
    (ContinuousLinearMap.fst ℂ ℂ Point))).prod 0).prod
      (ContinuousLinearMap.snd ℂ ℂ Point)

private theorem lineMap_apply (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (z : Joint) :
    lineMap N w z = ((z.1 • w, 0), z.2) := by
  apply Prod.ext
  · apply Prod.ext
    · funext j
      change w j * z.1 = z.1 * w j
      exact mul_comm _ _
    · rfl
  · rfl

private theorem analyticAt_line_pullback {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (F : CoefficientBase (Param N) → E) (x : Point)
    (hF : AnalyticAt ℂ F (((0, 0), x) : CoefficientBase (Param N))) :
    AnalyticAt ℂ (fun z : Joint => F ((z.1 • w, 0), z.2)) (0, x) := by
  have he : lineMap N w ((0 : ℂ), x) = (((0, 0), x) : CoefficientBase (Param N)) := by
    simp only [lineMap_apply, zero_smul]
  have hPull : AnalyticAt ℂ (fun z : Joint => F (lineMap N w z)) (0, x) := by
    simpa only [Function.comp_def] using! hF.comp_of_eq ((lineMap N w).analyticAt (0, x)) he
  exact hPull.congr (Filter.Eventually.of_forall (fun z => congrArg F (lineMap_apply N w z)))

private theorem matrix_derivative_entry {f : ℂ → Matrix Index Index ℂ}
    {D : Matrix Index Index ℂ} (h : HasDerivAt f D 0) (a b : Index) :
    deriv (fun s : ℂ => f s a b) 0 = D a b := by
  have he : HasDerivAt (fun s : ℂ => f s a b) (D a b) 0 := by
    simpa only [Function.comp_def, matrixEntry_apply] using!
      (matrixEntry a b).hasFDerivAt.comp_hasDerivAt 0 h
  exact he.deriv

/-- SAME selected metric/ordinary inverse versus the literal I+sH model.
Each w has a Point germ. There is no derivative,curvature,closure or
background witness among the final inputs. Physical/readout gates remain. -/
theorem same_selected_weyl_first_variation (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    let g := ActualGaussianSelectedNativeJetVariation.metricFamily N VG
    let inv := ActualGaussianSelectedNativeJetVariation.inverseFamily N VG
    ∀ᶠ x : Point in 𝓝 0, ∀ a b c d : Index,
      deriv (fun s : ℂ => WaveMetricGeometry.weyl (g (s • w, 0)) (inv (s • w, 0)) x a b c d) 0 =
        deriv (fun s : ℂ => WaveMetricGeometry.weyl
          (modelMetric N w s) (modelInverse N w s) x a b c d) 0 := by
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let UG := actualFamily q 0 VG
  let gamma := recoveredGamma UG
  let g := ActualGaussianSelectedNativeJetVariation.metricFamily N VG
  let inv := ActualGaussianSelectedNativeJetVariation.inverseFamily N VG
  let gLine : ℂ → MetricField := fun s => g (s • w, 0)
  let iLine : ℂ → MetricField := fun s => inv (s • w, 0)
  let center : CoefficientBase (Param N) := (((0, 0), 0) : CoefficientBase (Param N))
  obtain ⟨hInput, hBg⟩ :=
    ActualGaussianSelectedMetricVariation.same_selected_metric_inverse_variation
      N rB VC r VG hr hContract w
  have hGeometry := ActualGaussianSelectedNativeJetVariation.same_selected_geometry_and_native_variation
    N rB VC r VG hr hContract w
  have hAt := hInput center (by simpa only [center] using! Metric.mem_ball_self hr)
  have hGAn : AnalyticAt ℂ (fun z : Joint => gLine z.1 z.2) (0, 0) := by
    have hg : AnalyticAt ℂ (fun p : CoefficientBase (Param N) => g p.1 p.2)
        (((0, 0), (0 : Point)) : CoefficientBase (Param N)) := by
      simpa only [g, ActualGaussianSelectedNativeJetVariation.metricFamily, center] using! hAt.2.2.1
    exact analyticAt_line_pullback N w (fun p : CoefficientBase (Param N) => g p.1 p.2) 0 hg
  have hIAn : AnalyticAt ℂ (fun z : Joint => iLine z.1 z.2) (0, 0) := by
    have hd : (g (0, 0) 0).det ≠ 0 := det_ne_of_right_inverse _ _ hAt.2.2.2.2.1
    have hi : AnalyticAt ℂ (fun z : Joint => (gLine z.1 z.2 : Matrix Index Index ℂ)⁻¹) (0, 0) := by
      simpa only [Function.comp_def] using! AnalyticMatrixInverse.analyticAt_inverse_entries
        (fun z : Joint => gLine z.1 z.2) (matrix_entries hGAn)
        (by simpa only [gLine, zero_smul] using hd)
    exact hi.congr (Filter.Eventually.of_forall (fun _ => rfl))
  have hPointT : Tendsto (fun x : Point => (((0, 0), x) : CoefficientBase (Param N)))
      (𝓝 0) (𝓝 center) := by
    simpa only [center] using!
      ((continuous_const.prodMk continuous_id).tendsto (0 : Point) :
        Tendsto (fun x : Point => (((0, 0), x) : CoefficientBase (Param N)))
          (𝓝 0) (𝓝 (((0, 0), (0 : Point)) : CoefficientBase (Param N))))
  have hDomain : ∀ᶠ x : Point in 𝓝 0,
      (((0, 0), x) : CoefficientBase (Param N)) ∈ Metric.ball center r :=
    hPointT.eventually (Metric.ball_mem_nhds center hr)
  have hData : ∀ᶠ x : Point in 𝓝 0,
      gLine 0 x = modelMetric N w 0 x ∧
      HasDerivAt (fun s : ℂ => gLine s x)
        (ActualGaussianSelectedMetricVariation.metricPerturbation N w x) 0 ∧
      HasDerivAt (fun s : ℂ => iLine s x)
        (-(ActualGaussianSelectedMetricVariation.metricPerturbation N w x)) 0 := by
    filter_upwards [hBg, hDomain] with x hx hdx
    have hEq : (fun s : ℂ => iLine s x) =ᶠ[𝓝 0]
        (fun s => GaussianCoordinateResidual.inverse (gamma (s • w, 0)) x) := by
      have hLt : Tendsto (fun s : ℂ => (((s • w, 0), x) : CoefficientBase (Param N)))
          (𝓝 0) (𝓝 (((0, 0), x) : CoefficientBase (Param N))) := by
        have h := DirectionalDerivatives.hasDerivAt_affine_line
          (((0, 0), x) : CoefficientBase (Param N)) (((w, 0), 0) : CoefficientBase (Param N))
        simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, zero_add, add_zero, zero_smul] using!
          h.continuousAt.tendsto
      filter_upwards [hLt.eventually (Metric.isOpen_ball.mem_nhds hdx)] with s hs
      exact (hGeometry.1 ((s • w, 0), x) hs).1
    refine ⟨?_, ?_, ?_⟩
    · exact (show gLine 0 x = GaussianCoordinateResidual.metric
        ActualGaussianZeroAmplitudeBackground.flatGamma x by
          simpa only [gLine, g, ActualGaussianSelectedNativeJetVariation.metricFamily, zero_smul] using! hx.2.1).trans
            (model_zero N w x).symm
    · simpa only [gLine, g, ActualGaussianSelectedNativeJetVariation.metricFamily] using! hx.2.2.2.2.2.1
    · exact hx.2.2.2.2.2.2.congr_of_eventuallyEq hEq
  have hg (a b : Index) : FirstEq (fun z => gLine z.1 z.2 a b)
      (fun z => modelMetric N w z.1 z.2 a b) := by
    refine ⟨matrix_entries hGAn a b, matrix_entries (model_metric_analytic N w (0, 0)) a b, ?_, ?_⟩
    · filter_upwards [hData] with x hx
      exact congrArg (fun M : Matrix Index Index ℂ => M a b) hx.1
    · filter_upwards [hData] with x hx
      exact (matrix_derivative_entry hx.2.1 a b).trans
        (matrix_derivative_entry (model_derivatives N w x).1 a b).symm
  have hi (a b : Index) : FirstEq (fun z => iLine z.1 z.2 a b)
      (fun z => modelInverse N w z.1 z.2 a b) := by
    refine ⟨matrix_entries hIAn a b, matrix_entries (model_inverse_analytic N w) a b, ?_, ?_⟩
    · filter_upwards [hData] with x hx
      exact congrArg (fun M : Matrix Index Index ℂ => M⁻¹ a b) hx.1
    · filter_upwards [hData] with x hx
      exact (matrix_derivative_entry hx.2.2 a b).trans
        (matrix_derivative_entry (model_derivatives N w x).2 a b).symm
  have hW := geometry_first gLine iLine (modelMetric N w) (modelInverse N w) hg hi
  have hAll : ∀ᶠ x : Point in 𝓝 0, ∀ a b c d : Index,
      deriv (fun s : ℂ => WaveMetricGeometry.weyl (gLine s) (iLine s) x a b c d) 0 =
        deriv (fun s : ℂ => WaveMetricGeometry.weyl
          (modelMetric N w s) (modelInverse N w s) x a b c d) 0 :=
    Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (fun b =>
      Filter.eventually_all.mpr (fun c => Filter.eventually_all.mpr (fun d => (hW a b c d).2.2.2))))
  exact hAll

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedWeylFirstVariation


namespace ProjectiveTwistorEinsteinGerms.ActualTTGaussianWeylLinearization

set_option autoImplicit false

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature DirectionalDerivatives
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open CKConstraintNormal ActualConstraintPrincipal ActualGaussianSelectedMetricVariation
open ActualGaussianSelectedWeylFirstVariation
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private abbrev Weights (N : Nat) := ActualFiniteWaveConstraintData.FiniteParameters N

private theorem H_analytic (N : Nat) (w : Weights N) (x : Point)
    (i j : SpatialIndex) : AnalyticAt ℂ (fun y => ActualTTGaussianWave.H N
      (ActualFiniteWaveConstraintData.amplitudeIsometry N w) y i j) x :=
  ((ActualTTGaussianWave.analyticAt_H_L N
    (ActualFiniteWaveConstraintData.amplitudeIsometry N w, x) i j).1).comp
      (f := fun y : Point => (ActualFiniteWaveConstraintData.amplitudeIsometry N w, y))
      (analyticAt_const.prod analyticAt_id)

private theorem perturbation_chart (N : Nat) (w : Weights N) (x : Point)
    (a b : Fin 4) :
    metricPerturbation N w x (chartIndex a) (chartIndex b) =
      Fin.cases 0 (fun i : SpatialIndex => Fin.cases 0
        (fun j : SpatialIndex => ActualTTGaussianWave.H N
          (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x i j) b) a := by
  simp only [metricPerturbation, Equiv.symm_apply_apply]

private theorem perturbation_analytic (N : Nat) (w : Weights N) (x : Point)
    (a b : Index) : AnalyticAt ℂ (fun y => metricPerturbation N w y a b) x := by
  obtain ⟨a, rfl⟩ := chartIndex.surjective a
  obtain ⟨b, rfl⟩ := chartIndex.surjective b
  simp only [perturbation_chart]
  refine Fin.cases ?_ (fun i => ?_) a
  · exact analyticAt_const
  · refine Fin.cases ?_ (fun j => ?_) b
    · exact analyticAt_const
    · exact H_analytic N w x i j

private theorem perturbation_symmetric (N : Nat) (w : Weights N) (x : Point)
    (a b : Index) : metricPerturbation N w x a b = metricPerturbation N w x b a := by
  obtain ⟨a, rfl⟩ := chartIndex.surjective a
  obtain ⟨b, rfl⟩ := chartIndex.surjective b
  simp only [perturbation_chart]
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b <;> rfl
  · refine Fin.cases ?_ (fun j => ?_) b
    · rfl
    · exact (ActualTTGaussianWave.symmetric_TT N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x).1 i j

private theorem coord_analytic {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) : AnalyticAt ℂ (coordPartial a f) x := by
  have he : chartPartial (chartIndex.symm a) f = coordPartial a f := by
    funext y
    simp only [chartPartial, Equiv.apply_symm_apply]
  rw [← he]
  exact analyticAt_chartPartial hf (chartIndex.symm a)

private theorem coord_line {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    HasDerivAt (fun t : ℂ => f (shift x a t)) (coordPartial a f x) 0 := by
  have h := hf.comp_of_eq (FiniteWaveGeometry.analyticAt_shift x a) (shift_zero x a)
  exact h.differentiableAt.hasDerivAt

private theorem coord_directional {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    coordPartial a f x = directional (Pi.single a (1 : ℂ)) f x := by
  have hl : (fun t : ℂ => x + t • Pi.single a (1 : ℂ)) = shift x a := by
    funext t b
    by_cases hb : b = a
    · subst b; simp [shift]
    · simp [shift, hb]
  have he (t : ℂ) : x + t • Pi.single a (1 : ℂ) = shift x a t := congrFun hl t
  simpa only [he, coordPartial] using!
    line_deriv_eq_directional hf (Pi.single a (1 : ℂ))

private theorem coord_commute {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a b : Index) :
    coordPartial a (coordPartial b f) x = coordPartial b (coordPartial a f) x := by
  have he (c : Index) : coordPartial c f =ᶠ[𝓝 x]
      directional (Pi.single c (1 : ℂ)) f :=
    hf.eventually_analyticAt.mono (fun y hy => coord_directional hy c)
  rw [coord_directional (coord_analytic hf b) a,
    coord_directional (coord_analytic hf a) b]
  have hb := congrArg (fun D : Point →L[ℂ] ℂ => D (Pi.single a (1 : ℂ)))
    (he b).fderiv_eq
  have ha := congrArg (fun D : Point →L[ℂ] ℂ => D (Pi.single b (1 : ℂ)))
    (he a).fderiv_eq
  exact hb.trans ((directional_commute hf _ _).trans ha.symm)

private theorem model_entry (N : Nat) (w : Weights N) (s : ℂ) (x : Point)
    (a b : Index) : modelMetric N w s x a b =
      GaussianCoordinateResidual.metric ActualGaussianZeroAmplitudeBackground.flatGamma 0 a b +
        s * metricPerturbation N w x a b := by
  obtain ⟨a, rfl⟩ := chartIndex.surjective a
  obtain ⟨b, rfl⟩ := chartIndex.surjective b
  simp only [modelMetric, modelGamma, GaussianCoordinateResidual.metric,
    perturbation_chart, Equiv.symm_apply_apply]
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b <;>
      simp [blockMetric, ActualGaussianZeroAmplitudeBackground.flatGamma]
  · refine Fin.cases ?_ (fun j => ?_) b <;>
      simp [blockMetric, ActualGaussianZeroAmplitudeBackground.flatGamma, smul_eq_mul]

private theorem model_space_analytic (N : Nat) (w : Weights N) (s : ℂ)
    (x : Point) (a b : Index) : AnalyticAt ℂ (fun y => modelMetric N w s y a b) x := by
  simpa only [model_entry] using!
    analyticAt_const.fun_add (analyticAt_const.fun_mul (perturbation_analytic N w x a b))

private theorem model_path_analytic (N : Nat) (w : Weights N) (x : Point)
    (a b : Index) : AnalyticAt ℂ (fun s : ℂ => modelMetric N w s x a b) 0 := by
  simpa only [model_entry] using!
    analyticAt_const.fun_add (analyticAt_id.fun_mul analyticAt_const)

private theorem model_path_derivative (N : Nat) (w : Weights N) (x : Point)
    (a b : Index) : HasDerivAt (fun s : ℂ => modelMetric N w s x a b)
      (metricPerturbation N w x a b) 0 := by
  simpa only [model_entry, id_eq, one_mul] using!
    ((hasDerivAt_id (0 : ℂ)).mul_const (metricPerturbation N w x a b)).const_add
      (GaussianCoordinateResidual.metric ActualGaussianZeroAmplitudeBackground.flatGamma 0 a b)

private theorem model_first (N : Nat) (w : Weights N) (s : ℂ) (x : Point)
    (a b c : Index) : metricFirst (modelMetric N w s) x a b c =
      s * metricFirst (metricPerturbation N w) x a b c := by
  have h := ((coord_line (perturbation_analytic N w x b c) a).const_mul s).const_add
    (GaussianCoordinateResidual.metric ActualGaussianZeroAmplitudeBackground.flatGamma 0 b c)
  simpa only [metricFirst, model_entry] using! h.deriv

private theorem model_second (N : Nat) (w : Weights N) (s : ℂ) (x : Point)
    (a b c d : Index) : metricSecond (modelMetric N w s) x a b c d =
      s * metricSecond (metricPerturbation N w) x a b c d := by
  change coordPartial a (fun y => metricFirst (modelMetric N w s) y b c d) x = _
  simp_rw [model_first]
  exact WaveMetricGeometry.coordPartial_const_mul s
    (fun y => metricFirst (metricPerturbation N w) y b c d) x a

private theorem model_det_zero (N : Nat) (w : Weights N) (x : Point) :
    (modelMetric N w 0 x).det ≠ 0 := by
  have hd : (modelGamma N w 0 x).det ≠ 0 := by
    simpa only [modelGamma, zero_smul, add_zero, Matrix.det_one] using
      (one_ne_zero : (1 : ℂ) ≠ 0)
  have hp := (GaussianCoordinateResidual.metric_inverse (modelGamma N w 0) x hd).1
  have he : (modelMetric N w 0 x).det *
      (GaussianCoordinateResidual.inverse (modelGamma N w 0) x).det = 1 := by
    simpa only [modelMetric, Matrix.det_mul, Matrix.det_one] using! congrArg Matrix.det hp
  intro hz
  rw [hz, zero_mul] at he
  exact zero_ne_one he

private theorem inverse_path_analytic (N : Nat) (w : Weights N) (x : Point)
    (a b : Index) : AnalyticAt ℂ (fun s : ℂ => modelInverse N w s x a b) 0 :=
  AnalyticMatrixInverse.analyticAt_inverse_component
    (fun s : ℂ => modelMetric N w s x) (model_path_analytic N w x)
    (model_det_zero N w x) a b

private theorem model_curvature_jet (N : Nat) (w : Weights N) (x : Point)
    (a b c d : Index) :
    (fun s : ℂ => curvature (modelMetric N w s) (modelInverse N w s) x a b c d)
      =ᶠ[𝓝 0] (fun s : ℂ => fromLoweredConnection (modelInverse N w s x)
        (fun i j k => s * metricFirst (metricPerturbation N w) x i j k)
        (fun i j k l => s * metricSecond (metricPerturbation N w) x i j k l) a b c d) := by
  have hu : ∀ᶠ s : ℂ in 𝓝 0, (modelMetric N w s x).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (fun s : ℂ => modelMetric N w s x)
      (model_path_analytic N w x)).continuousAt.eventually_ne (model_det_zero N w x)
  filter_upwards [hu] with s hs
  have hUnit : ∀ᶠ y : Point in 𝓝 x, (modelMetric N w s y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det (modelMetric N w s)
      (model_space_analytic N w s x)).continuousAt.eventually_ne hs
  have hi : ∀ᶠ y : Point in 𝓝 x,
      modelMetric N w s y * modelInverse N w s y = 1 :=
    hUnit.mono (fun y hy => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hy))
  have hInv (i j : Index) : AnalyticAt ℂ (fun y => modelInverse N w s y i j) x :=
    AnalyticMatrixInverse.analyticAt_inverse_component (modelMetric N w s)
      (model_space_analytic N w s x) hs i j
  have hf : metricFirst (modelMetric N w s) x =
      (fun i j k => s * metricFirst (metricPerturbation N w) x i j k) := by
    funext i j k
    exact model_first N w s x i j k
  have hsecond : metricSecond (modelMetric N w s) x =
      (fun i j k l => s * metricSecond (metricPerturbation N w) x i j k l) := by
    funext i j k l
    exact model_second N w s x i j k l
  rw [curvature_eq_fromLoweredConnection _ _ x hi
    (fun i j k => (coord_line (model_space_analytic N w s x j k) i).differentiableAt)
    (fun i j k l => (coord_line
      (coord_analytic (model_space_analytic N w s x k l) j) i).differentiableAt)
    (fun i j k => (coord_line (hInv j k) i).differentiableAt) a b c d, hf, hsecond]

private theorem curvature_derivative (N : Nat) (w : Weights N) (x : Point)
    (a b c d : Index) :
    HasDerivAt (fun s : ℂ => curvature (modelMetric N w s) (modelInverse N w s) x a b c d)
      (linear (metricSecond (metricPerturbation N w) x) a b c d) 0 := by
  have hf (i j k : Index) : metricFirst (metricPerturbation N w) x i j k =
      metricFirst (metricPerturbation N w) x i k j := by
    change coordPartial i (fun y => metricPerturbation N w y j k) x =
      coordPartial i (fun y => metricPerturbation N w y k j) x
    rw [show (fun y => metricPerturbation N w y j k) =
      (fun y => metricPerturbation N w y k j) from
        funext (fun y => perturbation_symmetric N w y j k)]
  have hc (i j k l : Index) : metricSecond (metricPerturbation N w) x i j k l =
      metricSecond (metricPerturbation N w) x j i k l :=
    coord_commute (perturbation_analytic N w x k l) i j
  have hd := hasDerivAt_flat_curvature (fun s => modelInverse N w s x)
    (fun i j => deriv (fun s : ℂ => modelInverse N w s x i j) 0)
    (fun i j => (inverse_path_analytic N w x i j).differentiableAt.hasDerivAt)
    (metricFirst (metricPerturbation N w) x) (metricSecond (metricPerturbation N w) x)
    hf hc a b c d
  exact hd.congr_of_eventuallyEq (model_curvature_jet N w x a b c d)

private theorem curvature_zero (N : Nat) (w : Weights N) (x : Point)
    (a b c d : Index) : curvature (modelMetric N w 0) (modelInverse N w 0) x a b c d = 0 := by
  have h := (model_curvature_jet N w x a b c d).eq_of_nhds
  simpa only [zero_mul, fromLoweredConnection, derivativeLowerConnection, lowerConnection,
    zero_add, sub_zero, zero_div, mul_zero, Finset.sum_const_zero] using h

private def sign (a : Fin 4) : ℂ := Fin.cases (-1) (fun _ => 1) a

private def chartH (N : Nat) (w : Weights N) (a b : Fin 4) : Point → ℂ :=
  fun x => metricPerturbation N w x (chartIndex a) (chartIndex b)

private theorem chartH_analytic (N : Nat) (w : Weights N) (x : Point)
    (a b : Fin 4) : AnalyticAt ℂ (chartH N w a b) x :=
  perturbation_analytic N w x (chartIndex a) (chartIndex b)

private theorem chartH_symm (N : Nat) (w : Weights N) (a b : Fin 4) :
    chartH N w a b = chartH N w b a :=
  funext (fun x => perturbation_symmetric N w x (chartIndex a) (chartIndex b))

private theorem chart_weighted_partial {F : Fin 4 → Point → ℂ} {x : Point}
    (hF : ∀ a, AnalyticAt ℂ (F a) x) (b : Fin 4) :
    chartPartial b (fun y => ∑ a : Fin 4, sign a * F a y) x =
      ∑ a : Fin 4, sign a * chartPartial b (F a) x := by
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
    (coord_line (hF a) (chartIndex b)).const_mul (sign a))).deriv

private theorem weighted_partial_zero (F : Fin 4 → Point → ℂ) (x : Point)
    (hF : ∀ a, AnalyticAt ℂ (F a) x)
    (hz : ∀ y, (∑ a : Fin 4, sign a * F a y) = 0) (b : Fin 4) :
    (∑ a : Fin 4, sign a * chartPartial b (F a) x) = 0 := by
  rw [← chart_weighted_partial hF b,
    show (fun y => ∑ a : Fin 4, sign a * F a y) = (fun _ => (0 : ℂ)) from funext hz]
  simp only [chartPartial, coordPartial, deriv_const]

private theorem chart_trace_zero (N : Nat) (w : Weights N) (x : Point) :
    (∑ a : Fin 4, sign a * chartH N w a a x) = 0 := by
  simpa only [Fin.sum_univ_succ, sign, chartH, perturbation_chart,
    Fin.cases_zero, Fin.cases_succ, mul_zero, one_mul, zero_add] using!
    (ActualTTGaussianWave.symmetric_TT N
      (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x).2.2.1

private theorem chart_div_zero (N : Nat) (w : Weights N) (x : Point) (b : Fin 4) :
    (∑ a : Fin 4, sign a * chartPartial a (chartH N w a b) x) = 0 := by
  refine Fin.cases ?_ (fun j => ?_) b
  · simp [sign, chartH, perturbation_chart, chartPartial,
      coordPartial, deriv_const]
  · simpa only [Fin.sum_univ_succ, sign, chartH, perturbation_chart,
      Fin.cases_zero, Fin.cases_succ, chartPartial, coordPartial, deriv_const,
      mul_zero, one_mul, zero_add, spatialPartial] using!
      (ActualTTGaussianWave.symmetric_TT N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x).2.2.2.1 j

private theorem chart_wave_zero (N : Nat) (w : Weights N) (x : Point) (b c : Fin 4) :
    (∑ a : Fin 4, sign a * chartPartial a (chartPartial a (chartH N w b c)) x) = 0 := by
  refine Fin.cases ?_ (fun i => ?_) b
  · simp [sign, chartH, perturbation_chart, chartPartial, coordPartial, deriv_const]
  · refine Fin.cases ?_ (fun j => ?_) c
    · simp [sign, chartH, perturbation_chart, chartPartial, coordPartial, deriv_const]
    · have hw := (ActualTTGaussianWave.wave_eq N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N w) x i j).1
      let f : Point → ℂ := fun y => ActualTTGaussianWave.H N
        (ActualFiniteWaveConstraintData.amplitudeIsometry N w) y i j
      have hField : chartH N w i.succ j.succ = f := by
        funext y
        simp only [chartH, perturbation_chart, Fin.cases_succ, f]
      rw [hField]
      have hSplit :
          (∑ a : Fin 4, sign a * chartPartial a (chartPartial a f) x) =
            sign 0 * chartPartial 0 (chartPartial 0 f) x +
              ∑ a : SpatialIndex, sign a.succ *
                chartPartial a.succ (chartPartial a.succ f) x :=
        Fin.sum_univ_succ (fun a : Fin 4 => sign a * chartPartial a (chartPartial a f) x)
      rw [hSplit]
      simp only [sign, Fin.cases_zero, Fin.cases_succ, neg_one_mul, one_mul]
      change -chartPartial 0 (chartPartial 0 f) x +
        (∑ a : SpatialIndex, spatialPartial a (spatialPartial a f) x) = 0
      change chartPartial 0 (chartPartial 0 f) x =
        (∑ a : SpatialIndex, spatialPartial a (spatialPartial a f) x) at hw
      rw [hw]
      ring

private theorem ordinary_inverse_eq (A B : Matrix Index Index ℂ) (h : A * B = 1) : A⁻¹ = B := by
  have hd : A.det ≠ 0 := by
    have he : A.det * B.det = 1 := by
      simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det h
    intro hz; rw [hz, zero_mul] at he; exact zero_ne_one he
  have hi := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hd)
  calc
    A⁻¹ = A⁻¹ * (A * B) := by rw [h, mul_one]
    _ = B := by rw [← mul_assoc, hi, one_mul]

private theorem inverse_zero_chart (N : Nat) (w : Weights N) (x : Point) (a d : Fin 4) :
    modelInverse N w 0 x (chartIndex a) (chartIndex d) = if a = d then sign a else 0 := by
  have hd : (modelGamma N w 0 x).det ≠ 0 := by
    simpa only [modelGamma, zero_smul, add_zero, Matrix.det_one] using
      (one_ne_zero : (1 : ℂ) ≠ 0)
  have he := ordinary_inverse_eq _ _
    (GaussianCoordinateResidual.metric_inverse (modelGamma N w 0) x hd).1
  have heEntry : modelInverse N w 0 x (chartIndex a) (chartIndex d) =
      GaussianCoordinateResidual.inverse (modelGamma N w 0) x (chartIndex a) (chartIndex d) := by
    simpa only [modelInverse, modelMetric] using!
      congrArg (fun M : Matrix Index Index ℂ => M (chartIndex a) (chartIndex d)) he
  rw [heEntry]
  simp only [GaussianCoordinateResidual.inverse, GaussianCoordinateResidual.metric,
    modelGamma, zero_smul, add_zero, inv_one, Equiv.symm_apply_apply]
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) d
    · simp [blockMetric, sign]
    · simp [blockMetric, Ne.symm (Fin.succ_ne_zero j)]
  · refine Fin.cases ?_ (fun j => ?_) d <;> simp [blockMetric, sign, Matrix.one_apply]

private theorem linear_ricci_zero (N : Nat) (w : Weights N) (x : Point) (b c : Index) :
    (∑ a : Index, ∑ d : Index, modelInverse N w 0 x a d *
      linear (metricSecond (metricPerturbation N w) x) a b c d) = 0 := by
  obtain ⟨b, rfl⟩ := chartIndex.surjective b
  obtain ⟨c, rfl⟩ := chartIndex.surjective c
  let F := chartH N w
  have hF (a e : Fin 4) (y : Point) : AnalyticAt ℂ (F a e) y := chartH_analytic N w y a e
  have hD (j k : Fin 4) :
      (∑ a : Fin 4, sign a * chartPartial k (chartPartial a (F a j)) x) = 0 :=
    weighted_partial_zero (fun a => chartPartial a (F a j)) x
      (fun a => analyticAt_chartPartial (hF a j x) a)
      (fun y => chart_div_zero N w y j) k
  have hT1 (y : Point) : (∑ a : Fin 4, sign a * chartPartial c (F a a) y) = 0 :=
    weighted_partial_zero (fun a => F a a) y (fun a => hF a a y)
      (chart_trace_zero N w) c
  have hT : (∑ a : Fin 4, sign a * chartPartial b (chartPartial c (F a a)) x) = 0 :=
    weighted_partial_zero (fun a => chartPartial c (F a a)) x
      (fun a => analyticAt_chartPartial (hF a a x) c) hT1 b
  have hTerm (a : Fin 4) : sign a *
      linear (metricSecond (metricPerturbation N w) x)
        (chartIndex a) (chartIndex b) (chartIndex c) (chartIndex a) =
      (1 / 2 : ℂ) *
        (sign a * chartPartial c (chartPartial a (F a b)) x +
         sign a * chartPartial b (chartPartial a (F a c)) x -
         sign a * chartPartial a (chartPartial a (F b c)) x -
         sign a * chartPartial b (chartPartial c (F a a)) x) := by
    change sign a *
      ((chartPartial a (chartPartial c (F b a)) x +
        chartPartial b (chartPartial a (F a c)) x -
        chartPartial a (chartPartial a (F b c)) x -
        chartPartial b (chartPartial c (F a a)) x) / 2) = _
    rw [show F b a = F a b from chartH_symm N w b a]
    rw [show chartPartial a (chartPartial c (F a b)) x =
      chartPartial c (chartPartial a (F a b)) x from
        coord_commute (hF a b x) (chartIndex a) (chartIndex c)]
    ring
  calc
    _ = ∑ a : Fin 4, ∑ d : Fin 4,
        modelInverse N w 0 x (chartIndex a) (chartIndex d) *
          linear (metricSecond (metricPerturbation N w) x)
            (chartIndex a) (chartIndex b) (chartIndex c) (chartIndex d) := by
      calc
        _ = ∑ a : Fin 4, ∑ d : Index,
            modelInverse N w 0 x (chartIndex a) d *
              linear (metricSecond (metricPerturbation N w) x)
                (chartIndex a) (chartIndex b) (chartIndex c) d :=
          (chartIndex.sum_comp (fun a : Index => ∑ d : Index,
            modelInverse N w 0 x a d *
              linear (metricSecond (metricPerturbation N w) x)
                a (chartIndex b) (chartIndex c) d)).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          exact (chartIndex.sum_comp (fun d : Index =>
            modelInverse N w 0 x (chartIndex a) d *
              linear (metricSecond (metricPerturbation N w) x)
                (chartIndex a) (chartIndex b) (chartIndex c) d)).symm
    _ = ∑ a : Fin 4, sign a * linear (metricSecond (metricPerturbation N w) x)
        (chartIndex a) (chartIndex b) (chartIndex c) (chartIndex a) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [inverse_zero_chart, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]
    _ = (1 / 2 : ℂ) *
        ((∑ a : Fin 4, sign a * chartPartial c (chartPartial a (F a b)) x) +
         (∑ a : Fin 4, sign a * chartPartial b (chartPartial a (F a c)) x) -
         (∑ a : Fin 4, sign a * chartPartial a (chartPartial a (F b c)) x) -
         (∑ a : Fin 4, sign a * chartPartial b (chartPartial c (F a a)) x)) := by
      simp_rw [hTerm]
      rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = 0 := by rw [hD b c, hD c b, chart_wave_zero N w x b c, hT]; ring

/-- The literal Gaussian model's ACTUAL curvature/Weyl amplitude derivative
is the original CoordinateCurvature.linear of ACTUAL metricSecond(h).
Its actual Ricci and scalar derivatives vanish by the SAME H's full TT/wave
identities. Only N,w,x are inputs;there is no curvature/TT/derivative witness. -/
theorem model_curvature_ricci_scalar_weyl_variation (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (x : Point) :
    let g := modelMetric N w
    let inv := modelInverse N w
    let second := metricSecond (metricPerturbation N w) x
    (∀ a b c d, HasDerivAt (fun s : ℂ => curvature (g s) (inv s) x a b c d)
      (linear second a b c d) 0) ∧
    (∀ b c, HasDerivAt (fun s : ℂ => WaveMetricGeometry.ricci (g s) (inv s) x b c) 0 0) ∧
    HasDerivAt (fun s : ℂ => WaveMetricGeometry.scalarCurvature (g s) (inv s) x) 0 0 ∧
    ∀ a b c d, HasDerivAt (fun s : ℂ => WaveMetricGeometry.weyl (g s) (inv s) x a b c d)
      (linear second a b c d) 0 := by
  let g := modelMetric N w
  let inv := modelInverse N w
  have hCurv (a b c d : Index) :
      HasDerivAt (fun s : ℂ => curvature (g s) (inv s) x a b c d)
        (linear (metricSecond (metricPerturbation N w) x) a b c d) 0 :=
    curvature_derivative N w x a b c d
  have hCurv0 (a b c d : Index) : curvature (g 0) (inv 0) x a b c d = 0 :=
    curvature_zero N w x a b c d
  have hInv (a b : Index) : HasDerivAt (fun s : ℂ => inv s x a b)
      (deriv (fun s : ℂ => inv s x a b) 0) 0 :=
    (inverse_path_analytic N w x a b).differentiableAt.hasDerivAt
  have hMetric (a b : Index) : HasDerivAt (fun s : ℂ => g s x a b)
      (metricPerturbation N w x a b) 0 := model_path_derivative N w x a b
  have hLinearRicci (b c : Index) :
      (∑ a : Index, ∑ d : Index, inv 0 x a d *
        linear (metricSecond (metricPerturbation N w) x) a b c d) = 0 :=
    linear_ricci_zero N w x b c
  have hRic0 (b c : Index) : WaveMetricGeometry.ricci (g 0) (inv 0) x b c = 0 := by
    simp only [WaveMetricGeometry.ricci, hCurv0, mul_zero, Finset.sum_const_zero]
  have hScalar0 : WaveMetricGeometry.scalarCurvature (g 0) (inv 0) x = 0 := by
    simp only [WaveMetricGeometry.scalarCurvature, hRic0, mul_zero, Finset.sum_const_zero]
  have hSch0 (b c : Index) : WaveMetricGeometry.schouten (g 0) (inv 0) x b c = 0 := by
    simp only [WaveMetricGeometry.schouten, hRic0, hScalar0, zero_div, zero_mul, sub_zero]
  have hRic (b c : Index) : HasDerivAt
      (fun s : ℂ => WaveMetricGeometry.ricci (g s) (inv s) x b c) 0 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun d _ =>
        (hInv a d).fun_mul (hCurv a b c d)))
    simpa only [WaveMetricGeometry.ricci, hCurv0, mul_zero, zero_add, hLinearRicci] using! h
  have hScalar : HasDerivAt
      (fun s : ℂ => WaveMetricGeometry.scalarCurvature (g s) (inv s) x) 0 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ =>
      HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => (hInv b c).fun_mul (hRic b c)))
    simpa only [WaveMetricGeometry.scalarCurvature, hRic0, mul_zero, zero_mul,
      zero_add, Finset.sum_const_zero] using! h
  have hSch (b c : Index) : HasDerivAt
      (fun s : ℂ => WaveMetricGeometry.schouten (g s) (inv s) x b c) 0 0 := by
    have h := ((hRic b c).fun_sub
      ((hScalar.div_const 6).fun_mul (hMetric b c))).div_const 2
    simpa only [WaveMetricGeometry.schouten, hScalar0, zero_div, zero_mul, mul_zero,
      zero_add, sub_zero] using! h
  refine ⟨hCurv, hRic, hScalar, ?_⟩
  intro a b c d
  have h := ((((hCurv a b c d).fun_sub
    ((hMetric a d).fun_mul (hSch b c))).fun_add
      ((hMetric b d).fun_mul (hSch a c))).fun_add
        ((hMetric a c).fun_mul (hSch b d))).fun_sub
          ((hMetric b c).fun_mul (hSch a d))
  simpa only [WaveMetricGeometry.weyl, hSch0, mul_zero, zero_mul, add_zero, sub_zero] using! h

end ProjectiveTwistorEinsteinGerms.ActualTTGaussianWeylLinearization


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedNativeLinearization

set_option autoImplicit false

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature CoordinateCovariantJets
open NativeJetVariation GaussianCoordinateResidual ActualConstraintJets
open ActualGaussianFirstOrderSystem ActualGaussianFiniteCKAdapter ActualGaussianHolonomicity
open ActualGaussianSelectedMetricVariation ActualGaussianSelectedNativeJetVariation
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private theorem analyticAt_native_line (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (F : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) → ℂ)
    (x : Point)
    (hF : AnalyticAt ℂ F (((0, 0), x) : CoefficientBase
      (Parameter (ActualFiniteWaveConstraintData.parameterCount N)))) :
    AnalyticAt ℂ (fun z : JointPartials.Joint => F ((z.1 • w, 0), z.2)) (0, x) := by
  let L : JointPartials.Joint →L[ℂ] CoefficientBase
      (Parameter (ActualFiniteWaveConstraintData.parameterCount N)) :=
    ((ContinuousLinearMap.pi (fun j => w j •
      (ContinuousLinearMap.fst ℂ ℂ Point))).prod 0).prod
        (ContinuousLinearMap.snd ℂ ℂ Point)
  have hL (z : JointPartials.Joint) : L z = ((z.1 • w, 0), z.2) := by
    apply Prod.ext
    · apply Prod.ext
      · funext j
        change w j * z.1 = z.1 * w j
        exact mul_comm _ _
      · rfl
    · rfl
  have he : L ((0 : ℂ), x) = (((0, 0), x) : CoefficientBase
      (Parameter (ActualFiniteWaveConstraintData.parameterCount N))) := by
    simp only [hL, zero_smul]
  have hPull : AnalyticAt ℂ (fun z : JointPartials.Joint => F (L z)) (0, x) := by
    simpa only [Function.comp_def] using! hF.comp_of_eq (L.analyticAt (0, x)) he
  exact hPull.congr (Filter.Eventually.of_forall (fun z => congrArg F (hL z)))

private theorem coord_partial_congr {f F : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] F) (a : Index) : coordPartial a f x = coordPartial a F x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    have ht0 : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 (shift x a 0)) :=
      ((continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
    simpa only [shift_zero] using ht0
  exact (he.comp_tendsto ht).deriv_eq

/-- Full Point germ congruence;no global equality or common radius in k. -/
private theorem partialJet_germ_congr {F G : Field 0} {x0 : Point}
    (h : F =ᶠ[𝓝 x0] G) (k : ℕ) : partialJet F k =ᶠ[𝓝 x0] partialJet G k := by
  induction k with
  | zero => exact h
  | succ k ih =>
      filter_upwards [ih.eventuallyEq_nhds] with x hx
      funext v
      change coordPartial (v (.inl 0)) (fun y => partialJet F k y (tail v)) x =
        coordPartial (v (.inl 0)) (fun y => partialJet G k y (tail v)) x
      exact coord_partial_congr (hx.mono (fun y hy => congrFun hy (tail v))) (v (.inl 0))

/-- ANY SAME SelectedContract,hr,w only. Actual deltaWeyl is analytic,
has the computed linear value as its actual derivative germ,and EVERY
native derivative order/ordered slot agrees with partialJet of that field.
Each k has a germ;there is no assertion of one radius for all k or w. -/
theorem same_selected_native_linearization (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    let g := metricFamily N VG
    let inv := inverseFamily N VG
    let gLine : ℂ → MetricField := fun s => g (s • w, 0)
    let iLine : ℂ → MetricField := fun s => inv (s • w, 0)
    let linearField : Field 0 := fun x v =>
      linear (metricSecond (metricPerturbation N w) x)
        (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
    (∀ v : Slots 0 → Index, AnalyticAt ℂ
      (fun x : Point => deriv (fun s : ℂ => weylField (gLine s) (iLine s) x v) 0) 0) ∧
    (∀ᶠ x : Point in 𝓝 0, ∀ v : Slots 0 → Index,
      HasDerivAt (fun s : ℂ => weylField (gLine s) (iLine s) x v) (linearField x v) 0) ∧
    ∀ k : ℕ,
      ((fun x : Point => fun v : Slots k → Index =>
        deriv (fun s : ℂ => nativeJet (gLine s) (iLine s) k x v) 0)
        =ᶠ[𝓝 (0 : Point)] partialJet linearField k) ∧
      ∀ v : Slots k → Index,
        deriv (fun s : ℂ => nativeJet (gLine s) (iLine s) k 0 v) 0 =
          partialJet linearField k 0 v := by
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let g := metricFamily N VG
  let inv := inverseFamily N VG
  let gLine : ℂ → MetricField := fun s => g (s • w, 0)
  let iLine : ℂ → MetricField := fun s => inv (s • w, 0)
  let linearField : Field 0 := fun x v =>
    linear (metricSecond (metricPerturbation N w) x)
      (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  let deltaW : Field 0 := fun x v =>
    deriv (fun s : ℂ => weylField (gLine s) (iLine s) x v) 0
  have hGeometry := same_selected_geometry_and_native_variation N rB VC r VG hr hContract w
  have hCompare := ActualGaussianSelectedWeylFirstVariation.same_selected_weyl_first_variation
    N rB VC r VG hr hContract w
  have hLine (x : Point)
      (hx : (((0, 0), x) : CoefficientBase (Parameter q)) ∈ Metric.ball 0 r)
      (k : ℕ) (v : Slots k → Index) : AnalyticAt ℂ (fun z : JointPartials.Joint =>
        nativeJet (gLine z.1) (iLine z.1) k z.2 v) (0, x) := by
    exact analyticAt_native_line N w
      (fun p : CoefficientBase (Parameter q) => nativeJet (g p.1) (inv p.1) k p.2 v) x
      ((hGeometry.1 ((0, 0), x) hx).2.2.2 k v)
  have hAt0 : (((0, 0), (0 : Point)) : CoefficientBase (Parameter q)) ∈ Metric.ball 0 r :=
    Metric.mem_ball_self hr
  have hDeltaAnalytic (v : Slots 0 → Index) : AnalyticAt ℂ (fun x => deltaW x v) 0 := by
    have h := JointPartials.analyticAt_parameterPartial (hLine 0 hAt0 0 v)
    simpa only [deltaW, JointPartials.parameterPartial, Function.comp_def] using!
      h.comp (f := fun x : Point => ((0 : ℂ), x)) (analyticAt_const.prod analyticAt_id)
  have hDelta : deltaW =ᶠ[𝓝 (0 : Point)] linearField := by
    filter_upwards [hCompare] with x hx
    funext v
    have hModel :=
      (ActualTTGaussianWeylLinearization.model_curvature_ricci_scalar_weyl_variation N w x).2.2.2
    exact (hx (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))).trans
      (hModel (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))).deriv
  have hPointT : Tendsto
      (fun x : Point => (((0, 0), x) : CoefficientBase (Parameter q)))
      (𝓝 0) (𝓝 (0 : CoefficientBase (Parameter q))) := by
    simpa only [] using!
      ((continuous_const.prodMk continuous_id).tendsto (0 : Point) :
        Tendsto (fun x : Point => (((0, 0), x) : CoefficientBase (Parameter q)))
          (𝓝 0) (𝓝 (((0, 0), (0 : Point)) : CoefficientBase (Parameter q))))
  have hDomain : ∀ᶠ x : Point in 𝓝 0,
      (((0, 0), x) : CoefficientBase (Parameter q)) ∈ Metric.ball 0 r :=
    hPointT.eventually (Metric.ball_mem_nhds (0 : CoefficientBase (Parameter q)) hr)
  have hHD : ∀ᶠ x : Point in 𝓝 0, ∀ v : Slots 0 → Index,
      HasDerivAt (fun s : ℂ => weylField (gLine s) (iLine s) x v) (linearField x v) 0 := by
    filter_upwards [hDomain, hDelta] with x hx he
    intro v
    have h := ((hLine x hx 0 v).comp (f := fun s : ℂ => (s, x))
      (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
    exact h.congr_deriv (congrFun he v)
  refine ⟨hDeltaAnalytic, hHD, ?_⟩
  intro k
  have hNative : (fun x : Point => fun v : Slots k → Index =>
      deriv (fun s : ℂ => nativeJet (gLine s) (iLine s) k x v) 0)
      =ᶠ[𝓝 (0 : Point)] partialJet linearField k :=
    (hGeometry.2.2.1 k).trans (partialJet_germ_congr hDelta k)
  exact ⟨hNative, fun v => congrFun hNative.eq_of_nhds v⟩

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedNativeLinearization


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualTTGaussianPhysicalPullback

open FixedTangent PlaneWaves CoordinateFields PhysicalFrame PhysicalTT RealTT TimeGauge
open NormalizedRealWaves FiniteMoments NormalizedProfiles SelectedCoherentBasis SelectedLorentzPrefix
open GaussianCoordinateResidual CKConstraintNormal ComplexConjugate
open LorentzWavePair
open scoped BigOperators Topology Matrix.Norms.Elementwise

/-- SAME fixed paired waves as H,with the auxiliary negative sign removed.
The variable w is NEVER conjugated. No private computed helper is used in
this public body,and no inverse is evaluated at this variation. -/
def hPhys (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) : MetricField :=
  fun x a b => ∑ nu : ActualTTConstraintSeed.Mode N,
    ActualFiniteWaveConstraintData.amplitudeIsometry N w nu *
      (∑ l : Fin (N + 1),
        (wave (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1 l)
          (sourceFrequency N l) (nullCovector (point N nu.1.1 nu.1.2))
          (gaugedPolarization (point N nu.1.1 nu.1.2)) x a b +
        wave (conj (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1 l))
          (-sourceFrequency N l) (sigma (nullCovector (point N nu.1.1 nu.1.2)))
          (sigma (gaugedPolarization (point N nu.1.1 nu.1.2))) x a b))

private theorem contract_weighted_sum {I : Type*} [Fintype I]
    (c : I → ℂ) (F : I → Index → Index → ℂ) (a b : Fin 4) :
    (∑ i : Index, ∑ j : Index,
      (∑ nu : I, c nu * F nu i j) * frame a i * frame b j) =
      ∑ nu : I, c nu * (∑ i : Index, ∑ j : Index, F nu i j * frame a i * frame b j) := by
  simp only [Finset.sum_mul]
  calc
    _ = ∑ i : Index, ∑ nu : I, ∑ j : Index, c nu * F nu i j * frame a i * frame b j := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ nu : I, ∑ i : Index, ∑ j : Index, c nu * F nu i j * frame a i * frame b j :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro nu _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem physical_contraction (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (y : Point) (a b : Fin 4) :
    (∑ i : Index, ∑ j : Index, hPhys N w y i j * frame a i * frame b j) =
      ∑ nu : ActualTTConstraintSeed.Mode N,
        ActualFiniteWaveConstraintData.amplitudeIsometry N w nu *
          frameSum (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1)
            (sourceFrequency N) (nullCovector (point N nu.1.1 nu.1.2))
            (gaugedPolarization (point N nu.1.1 nu.1.2)) y a b := by
  unfold hPhys
  rw [contract_weighted_sum]
  apply Finset.sum_congr rfl
  intro nu _
  rw [NormalizedRealWaves.frameSum_actual]

private theorem frameSum_symmetric {I : Type*} [Fintype I]
    (amp : I → ℂ) (tau : I → ℝ) (k p : Covector) (y : Point) (a b : Fin 4) :
    frameSum amp tau k p y a b = frameSum amp tau k p y b a := by
  unfold frameSum pairedFrameWave
  apply Finset.sum_congr rfl
  intro l _
  simp only [frameWave_eq]
  ring

/-- All FOUR Gaussian slots,at EVERY complex Point. Only N/w are data.
The physical paired waves are pulled by the SAME T as H;its negative
sign is explicit. Time slots use actual gauged-polarization TT internally. -/
theorem metricPerturbation_eq_neg_physical_pullback (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    ∀ (x : Point) (a b : Fin 4),
      ActualGaussianSelectedMetricVariation.metricPerturbation N w x (chartIndex a) (chartIndex b) =
        -(∑ i : Index, ∑ j : Index,
          hPhys N w (ActualTTGaussianWave.T x) i j * frame a i * frame b j) := by
  intro x a b
  rw [physical_contraction]
  have hTime (nu : ActualTTConstraintSeed.Mode N) (j : Fin 4) :
      frameSum (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1)
        (sourceFrequency N) (nullCovector (point N nu.1.1 nu.1.2))
        (gaugedPolarization (point N nu.1.1 nu.1.2)) (ActualTTGaussianWave.T x) 0 j = 0 := by
    exact (frameSum_TT _ _ _ _
      (gaugedPolarization_null (point N nu.1.1 nu.1.2))
      (gaugedPolarization_transverse (point N nu.1.1 nu.1.2))
      (show physicalCovector (gaugedPolarization (point N nu.1.1 nu.1.2)) 0 = 0 from
        phase_gauged_time (point N nu.1.1 nu.1.2)) (ActualTTGaussianWave.T x)).1 j
  simp only [ActualGaussianSelectedMetricVariation.metricPerturbation, Equiv.symm_apply_apply]
  refine Fin.cases ?_ (fun i => ?_) a
  · simp only [Fin.cases_zero, hTime, mul_zero, Finset.sum_const_zero, neg_zero]
  · refine Fin.cases ?_ (fun j => ?_) b
    · have ht (nu : ActualTTConstraintSeed.Mode N) :
          frameSum (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1)
            (sourceFrequency N) (nullCovector (point N nu.1.1 nu.1.2))
            (gaugedPolarization (point N nu.1.1 nu.1.2))
            (ActualTTGaussianWave.T x) i.succ 0 = 0 :=
        (frameSum_symmetric _ _ _ _ _ _ _).trans (hTime nu i.succ)
      simp only [Fin.cases_succ, Fin.cases_zero, ht, mul_zero, Finset.sum_const_zero, neg_zero]
    · simp only [Fin.cases_succ, ActualTTGaussianWave.H, neg_mul, Finset.sum_neg_distrib]

end ProjectiveTwistorEinsteinGerms.ActualTTGaussianPhysicalPullback


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualTTGaussianFrameEquiv

open FixedTangent PlaneWaves PhysicalFrame GaussianCoordinateResidual
open scoped BigOperators Topology

/-- Reindex Gaussian slots by chartIndex,then use the SAME explicit
physical frame. Finite-dimensional continuity uses the ORIGINAL Pi norms.
All computed helpers used in this public definition are public. -/
def TEquiv : Point ≃L[ℂ] Point :=
  (((LinearEquiv.piCongrLeft ℂ (fun _ : Index => ℂ) chartIndex).symm).trans
    PhysicalFrame.complexFrameEquiv).toContinuousLinearEquiv

/-- The actual inverse CLM,with no frame-inverse witness input. -/
def S : Point →L[ℂ] Point := TEquiv.symm.toContinuousLinearMap

theorem TEquiv_toContinuousLinearMap :
    TEquiv.toContinuousLinearMap = ActualTTGaussianWave.T := by
  apply ContinuousLinearMap.ext
  intro x
  funext i
  change PhysicalFrame.coordinatesToPoint (fun a : Fin 4 => x (chartIndex a)) i = _
  simp only [PhysicalFrame.coordinatesToPoint, ActualTTGaussianWave.T,
    ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

/-- The inverse is the EXISTING explicit pointToCoordinates formula,
placed back in the Gaussian Index order. No inverse norm is prescribed. -/
theorem S_apply (x : Point) (i : Index) :
    S x i = PhysicalFrame.pointToCoordinates x (chartIndex.symm i) := by
  let c : Point := fun j => PhysicalFrame.pointToCoordinates x (chartIndex.symm j)
  have hc : TEquiv c = x := by
    change PhysicalFrame.coordinatesToPoint (fun a : Fin 4 => c (chartIndex a)) = x
    have hCoords : (fun a : Fin 4 => c (chartIndex a)) = PhysicalFrame.pointToCoordinates x := by
      funext a
      dsimp only [c]
      rw [Equiv.symm_apply_apply]
    rw [hCoords, PhysicalFrame.coordinates_right_inverse]
  have hi : S x = c := by
    change TEquiv.symm x = c
    rw [← hc]
    exact TEquiv.symm_apply_apply c
  exact congrFun hi i

/-- Pointwise inverse identities,CLM composition identities,the inverse
images of ALL four frame columns,and zero values. No N,w or extra data. -/
theorem inverse_identities :
    (∀ x : Point, S (ActualTTGaussianWave.T x) = x) ∧
    (∀ x : Point, ActualTTGaussianWave.T (S x) = x) ∧
    S.comp ActualTTGaussianWave.T = ContinuousLinearMap.id ℂ Point ∧
    ActualTTGaussianWave.T.comp S = ContinuousLinearMap.id ℂ Point ∧
    (∀ a : Fin 4, S (PhysicalFrame.frame a) = Pi.single (chartIndex a) (1 : ℂ)) ∧
    ActualTTGaussianWave.T 0 = 0 ∧ S 0 = 0 := by
  have hT (x : Point) : TEquiv x = ActualTTGaussianWave.T x :=
    congrArg (fun L : Point →L[ℂ] Point => L x) TEquiv_toContinuousLinearMap
  have hST (x : Point) : S (ActualTTGaussianWave.T x) = x := by
    rw [← hT x]
    exact TEquiv.symm_apply_apply x
  have hTS (x : Point) : ActualTTGaussianWave.T (S x) = x := by
    rw [← hT (S x)]
    exact TEquiv.apply_symm_apply x
  refine ⟨hST, hTS, ?_, ?_, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    exact hST x
  · apply ContinuousLinearMap.ext
    intro x
    exact hTS x
  · intro a
    rw [← ActualTTGaussianWave.T_direction a]
    exact hST (Pi.single (chartIndex a) (1 : ℂ))
  · exact map_zero ActualTTGaussianWave.T
  · exact map_zero S

end ProjectiveTwistorEinsteinGerms.ActualTTGaussianFrameEquiv


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CoordinateMetricNegation

open FixedTangent PlaneWaves CoordinateCurvature CoordinateFields
open scoped BigOperators

/-- The same ordinary total inverse used by the actual metric family. -/
def ordinaryInverse (g : MetricField) : MetricField := fun x => (g x)⁻¹

private theorem matrix_unit_neg_iff (A : Matrix Index Index ℂ) :
    IsUnit (-A).det ↔ IsUnit A.det :=
  (Matrix.isUnit_iff_isUnit_det (-A)).symm.trans
    ((IsUnit.neg_iff A).trans (Matrix.isUnit_iff_isUnit_det A))

/-- Unconditional for the total nonsingular inverse, including nonunit matrices. -/
theorem matrix_inv_neg (A : Matrix Index Index ℂ) : (-A)⁻¹ = -A⁻¹ := by
  classical
  by_cases h : IsUnit A.det
  · apply Matrix.inv_eq_right_inv
    simpa only [neg_mul_neg] using (Matrix.mul_nonsing_inv A h)
  · have hn : ¬ IsUnit (-A).det := fun hh => h ((matrix_unit_neg_iff A).mp hh)
    rw [Matrix.nonsing_inv_apply_not_isUnit (-A) hn,
      Matrix.nonsing_inv_apply_not_isUnit A h]
    simp only [neg_zero]

theorem ordinaryInverse_neg (g : MetricField) : ordinaryInverse (-g) = -ordinaryInverse g := by
  funext x
  exact matrix_inv_neg (g x)

private theorem partial_neg (i : Index) (f : Point → ℂ) (x : Point) :
    coordPartial i (fun y => -f y) x = -coordPartial i f x := by
  simpa only [neg_one_mul] using
    (WaveMetricGeometry.coordPartial_const_mul (-1 : ℂ) f x i)

private theorem first_neg (g : MetricField) (x : Point) :
    metricFirst (-g) x = -metricFirst g x := by
  funext i b c
  change coordPartial i (fun y => -(g y b c)) x =
    -coordPartial i (fun y => g y b c) x
  exact partial_neg i (fun y => g y b c) x

private theorem lower_neg (first : First) (a b c : Index) :
    lowerConnection (-first) a b c = -lowerConnection first a b c := by
  simp only [lowerConnection, Pi.neg_apply]
  ring

private theorem connection_neg (g gi : MetricField) (x : Point) (a b c : Index) :
    connection (-g) (-gi) x a b c = connection g gi x a b c := by
  unfold connection Matrix.mulVec dotProduct
  simp only [first_neg, lower_neg, Pi.neg_apply, Matrix.neg_apply, neg_mul_neg]

private theorem raised_neg (g gi : MetricField) (x : Point) (a b c d : Index) :
    raisedCurvature (-g) (-gi) x a b c d = raisedCurvature g gi x a b c d := by
  unfold raisedCurvature
  simp only [connection_neg]

private theorem curvature_neg (g gi : MetricField) (x : Point) (a b c d : Index) :
    curvature (-g) (-gi) x a b c d = -curvature g gi x a b c d := by
  unfold curvature
  simp only [raised_neg, Pi.neg_apply, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem ricci_neg (g gi : MetricField) (x : Point) (b c : Index) :
    WaveMetricGeometry.ricci (-g) (-gi) x b c = WaveMetricGeometry.ricci g gi x b c := by
  unfold WaveMetricGeometry.ricci
  simp only [curvature_neg, Pi.neg_apply, Matrix.neg_apply, neg_mul_neg]

private theorem scalar_neg (g gi : MetricField) (x : Point) :
    WaveMetricGeometry.scalarCurvature (-g) (-gi) x =
      -WaveMetricGeometry.scalarCurvature g gi x := by
  unfold WaveMetricGeometry.scalarCurvature
  simp only [ricci_neg, Pi.neg_apply, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

private theorem schouten_neg (g gi : MetricField) (x : Point) (b c : Index) :
    WaveMetricGeometry.schouten (-g) (-gi) x b c =
      WaveMetricGeometry.schouten g gi x b c := by
  unfold WaveMetricGeometry.schouten
  simp only [ricci_neg, scalar_neg, Pi.neg_apply, Matrix.neg_apply, neg_div, neg_mul_neg]

private theorem weyl_neg (g gi : MetricField) (x : Point) (a b c d : Index) :
    WaveMetricGeometry.weyl (-g) (-gi) x a b c d =
      -WaveMetricGeometry.weyl g gi x a b c d := by
  unfold WaveMetricGeometry.weyl
  simp only [curvature_neg, schouten_neg, Pi.neg_apply, Matrix.neg_apply]
  ring

private theorem step_neg (g gi : MetricField) {r : ℕ}
    (F : CoordinateCovariantJets.Field r) :
    CoordinateCovariantJets.step (-g) (-gi) (-F) =
      -CoordinateCovariantJets.step g gi F := by
  funext x v
  simp only [CoordinateCovariantJets.step, Pi.neg_apply, partial_neg, connection_neg,
    mul_neg, Finset.sum_neg_distrib]
  ring

private theorem native_neg (g gi : MetricField) (r : ℕ) :
    CoordinateCovariantJets.nativeJet (-g) (-gi) r =
      -CoordinateCovariantJets.nativeJet g gi r := by
  induction r with
  | zero =>
      funext x v
      change WaveMetricGeometry.weyl (-g) (-gi) x
          (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3)) =
        -WaveMetricGeometry.weyl g gi x
          (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
      exact weyl_neg g gi x _ _ _ _
  | succ r ih =>
      rw [CoordinateCovariantJets.nativeJet_succ, CoordinateCovariantJets.nativeJet_succ, ih]
      exact step_neg g gi (CoordinateCovariantJets.nativeJet g gi r)

/-- Actual ordinary inverse/connection/curvature/Weyl/native-jet identities.
No global or local unit/smoothness hypothesis is needed for these total
coordinate expressions; their geometric meaning requires the usual unit germ.
The all-order lowered jet has one minus sign, independently of derivative order.
-/
theorem ordinary_negation (g : MetricField) :
    ordinaryInverse (-g) = -ordinaryInverse g ∧
    (∀ x : Point, IsUnit (((-g) x).det) ↔ IsUnit ((g x).det)) ∧
    (∀ x a b c, connection (-g) (ordinaryInverse (-g)) x a b c =
      connection g (ordinaryInverse g) x a b c) ∧
    (∀ x a b c d, raisedCurvature (-g) (ordinaryInverse (-g)) x a b c d =
      raisedCurvature g (ordinaryInverse g) x a b c d) ∧
    (∀ x a b c d, curvature (-g) (ordinaryInverse (-g)) x a b c d =
      -curvature g (ordinaryInverse g) x a b c d) ∧
    (∀ x b c, WaveMetricGeometry.ricci (-g) (ordinaryInverse (-g)) x b c =
      WaveMetricGeometry.ricci g (ordinaryInverse g) x b c) ∧
    (∀ x, WaveMetricGeometry.scalarCurvature (-g) (ordinaryInverse (-g)) x =
      -WaveMetricGeometry.scalarCurvature g (ordinaryInverse g) x) ∧
    (∀ x b c, WaveMetricGeometry.schouten (-g) (ordinaryInverse (-g)) x b c =
      WaveMetricGeometry.schouten g (ordinaryInverse g) x b c) ∧
    (∀ x a b c d, WaveMetricGeometry.weyl (-g) (ordinaryInverse (-g)) x a b c d =
      -WaveMetricGeometry.weyl g (ordinaryInverse g) x a b c d) ∧
    (∀ r, CoordinateCovariantJets.nativeJet (-g) (ordinaryInverse (-g)) r =
      -CoordinateCovariantJets.nativeJet g (ordinaryInverse g) r) := by
  refine ⟨ordinaryInverse_neg g, ?_⟩
  simp_rw [ordinaryInverse_neg]
  exact ⟨(fun x => matrix_unit_neg_iff (g x)),
    (fun x a b c => connection_neg g (ordinaryInverse g) x a b c),
    (fun x a b c d => raised_neg g (ordinaryInverse g) x a b c d),
    (fun x a b c d => curvature_neg g (ordinaryInverse g) x a b c d),
    (fun x b c => ricci_neg g (ordinaryInverse g) x b c),
    (fun x => scalar_neg g (ordinaryInverse g) x),
    (fun x b c => schouten_neg g (ordinaryInverse g) x b c),
    (fun x a b c d => weyl_neg g (ordinaryInverse g) x a b c d),
    (fun r => native_neg g (ordinaryInverse g) r)⟩

/-- A conditional, pointwise cosmological-sign identity in these coordinate
definitions. This neither constructs an Einstein metric nor identifies a
physical pullback, real form, signature, frame, or prescribed mark.
-/
theorem einstein_sign_iff (g : MetricField) (Λ : ℂ) (x : Point) :
    (∀ b c, WaveMetricGeometry.ricci (-g) (ordinaryInverse (-g)) x b c =
      (-Λ) * ((-g) x b c)) ↔
    (∀ b c, WaveMetricGeometry.ricci g (ordinaryInverse g) x b c = Λ * g x b c) := by
  rw [ordinaryInverse_neg]
  simp only [ricci_neg, Pi.neg_apply, Matrix.neg_apply, neg_mul_neg]

end ProjectiveTwistorEinsteinGerms.CoordinateMetricNegation


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ConstantLinearCoordinatePullback

open FixedTangent PlaneWaves CoordinateFields DirectionalDerivatives CoordinateCovariantJets
open NativeJetVariation
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private theorem coord_analytic {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) : AnalyticAt ℂ (coordPartial a f) x := by
  have he : chartPartial (chartIndex.symm a) f = coordPartial a f := by
    funext y
    simp only [chartPartial, Equiv.apply_symm_apply]
  rw [← he]
  exact analyticAt_chartPartial hf (chartIndex.symm a)

private theorem coord_line {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    HasDerivAt (fun t : ℂ => f (shift x a t)) (coordPartial a f x) 0 := by
  have h := hf.comp_of_eq (FiniteWaveGeometry.analyticAt_shift x a) (shift_zero x a)
  exact h.differentiableAt.hasDerivAt

private theorem coord_fderiv {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) :
    coordPartial a f x = fderiv ℂ f x (Pi.single a (1 : ℂ)) := by
  have hl : (fun t : ℂ => x + t • Pi.single a (1 : ℂ)) = shift x a := by
    funext t b
    by_cases hb : b = a
    · subst b; simp [shift]
    · simp [shift, hb]
  have he (t : ℂ) : x + t • Pi.single a (1 : ℂ) = shift x a t := congrFun hl t
  simpa only [he, coordPartial, directional] using!
    line_deriv_eq_directional hf (Pi.single a (1 : ℂ))

private theorem basis_expand (v : Point) :
    v = ∑ b : Index, v b • (Pi.single b (1 : ℂ) : Point) := by
  funext i
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]

private theorem coord_congr {f F : Point → ℂ} {x : Point}
    (he : f =ᶠ[𝓝 x] F) (a : Index) : coordPartial a f x = coordPartial a F x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    have ht0 : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 (shift x a 0)) :=
      ((continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
    simpa only [shift_zero] using ht0
  exact (he.comp_tendsto ht).deriv_eq

private theorem coord_weighted_sum {I : Type*} [Fintype I]
    (c : I → ℂ) {F : I → Point → ℂ} {x : Point}
    (hF : ∀ i, AnalyticAt ℂ (F i) x) (a : Index) :
    coordPartial a (fun y => ∑ i : I, c i * F i y) x =
      ∑ i : I, c i * coordPartial a (F i) x :=
  (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (coord_line (hF i) a).const_mul (c i))).deriv

private theorem coord_twice_weighted_sum {I : Type*} [Fintype I]
    (c : I → ℂ) {F : I → Point → ℂ} {x : Point}
    (hF : ∀ i, AnalyticAt ℂ (F i) x) (a b : Index) :
    coordPartial a (coordPartial b (fun y => ∑ i : I, c i * F i y)) x =
      ∑ i : I, c i * coordPartial a (coordPartial b (F i)) x := by
  have hn : ∀ᶠ y : Point in 𝓝 x, ∀ i : I, AnalyticAt ℂ (F i) y :=
    Filter.eventually_all.mpr (fun i => (hF i).eventually_analyticAt)
  have he : coordPartial b (fun y => ∑ i : I, c i * F i y) =ᶠ[𝓝 x]
      (fun y => ∑ i : I, c i * coordPartial b (F i) y) :=
    hn.mono (fun y hy => coord_weighted_sum c hy b)
  rw [coord_congr he a]
  exact coord_weighted_sum c (fun i => coord_analytic (hF i) b) a

/-- The genuine scalar chain rule in the ORIGINAL finite Pi coordinates.
K need not be invertible or an isometry. -/
theorem coordPartial_comp (K : Point →L[ℂ] Point) {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f (K x)) (a : Index) :
    coordPartial a (fun y => f (K y)) x =
      ∑ b : Index, K (Pi.single a (1 : ℂ)) b * coordPartial b f (K x) := by
  have hComp : HasFDerivAt (fun y : Point => f (K y))
      ((fderiv ℂ f (K x)).comp K) x :=
    hf.differentiableAt.hasFDerivAt.comp x K.hasFDerivAt
  have hAn : AnalyticAt ℂ (fun y : Point => f (K y)) x := by
    simpa only [Function.comp_apply] using! hf.comp (f := K) (K.analyticAt x)
  rw [coord_fderiv (f := fun y : Point => f (K y)) hAn a,
    hComp.fderiv, ContinuousLinearMap.comp_apply]
  calc
    _ = fderiv ℂ f (K x)
        (∑ b : Index, K (Pi.single a (1 : ℂ)) b • (Pi.single b (1 : ℂ) : Point)) :=
      congrArg (fun v : Point => fderiv ℂ f (K x) v) (basis_expand (K (Pi.single a (1 : ℂ))))
    _ = ∑ b : Index, K (Pi.single a (1 : ℂ)) b *
        fderiv ℂ f (K x) (Pi.single b (1 : ℂ)) := by
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [coord_fderiv hf b]

/-- ACTUAL ordered second coordinate derivative. The inner first-chain
identity is used as a local germ,not differentiated from one-point data. -/
theorem coordSecond_comp (K : Point →L[ℂ] Point) {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f (K x)) (a b : Index) :
    coordPartial a (coordPartial b (fun y => f (K y))) x =
      ∑ i : Index, K (Pi.single a (1 : ℂ)) i *
        (∑ j : Index, K (Pi.single b (1 : ℂ)) j *
          coordPartial i (coordPartial j f) (K x)) := by
  have hn : ∀ᶠ y : Point in 𝓝 x, AnalyticAt ℂ f (K y) :=
    K.continuous.continuousAt.tendsto.eventually hf.eventually_analyticAt
  have he : coordPartial b (fun y => f (K y)) =ᶠ[𝓝 x]
      (fun y => ∑ j : Index, K (Pi.single b (1 : ℂ)) j * coordPartial j f (K y)) :=
    hn.mono (fun y hy => coordPartial_comp K hy b)
  rw [coord_congr he a]
  have hAn (j : Index) : AnalyticAt ℂ (fun y : Point => coordPartial j f (K y)) x := by
    simpa only [Function.comp_apply] using!
      (coord_analytic hf j).comp (f := K) (K.analyticAt x)
  rw [coord_weighted_sum (fun j : Index => K (Pi.single b (1 : ℂ)) j)
    (F := fun j (y : Point) => coordPartial j f (K y)) hAn a]
  have hChain (j : Index) : coordPartial a (fun y => coordPartial j f (K y)) x =
      ∑ i : Index, K (Pi.single a (1 : ℂ)) i * coordPartial i (coordPartial j f) (K x) :=
    coordPartial_comp K (coord_analytic hf j) a
  simp_rw [hChain]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Constant linear covariant two-slot pullback. This is a field
operation,not a metric/nondegeneracy/curvature-naturalness assertion. -/
def metricPullback (K : Point →L[ℂ] Point) (h : MetricField) : MetricField :=
  fun x c d => ∑ e : Index, K (Pi.single c (1 : ℂ)) e *
    (∑ f : Index, K (Pi.single d (1 : ℂ)) f * h (K x) e f)

/-- Actual metricSecond of the same computed pullback. The four genuine
K coefficients transport both derivative slots and both metric slots.
The nested order e,f,i,j is explicit and is not silently permuted. -/
theorem metricSecond_pullback (K : Point →L[ℂ] Point) (h : MetricField) (x : Point)
    (hh : ∀ e f, AnalyticAt ℂ (fun y => h y e f) (K x)) (a b c d : Index) :
    metricSecond (metricPullback K h) x a b c d =
      ∑ e : Index, K (Pi.single c (1 : ℂ)) e *
        (∑ f : Index, K (Pi.single d (1 : ℂ)) f *
          (∑ i : Index, K (Pi.single a (1 : ℂ)) i *
            (∑ j : Index, K (Pi.single b (1 : ℂ)) j * metricSecond h (K x) i j e f))) := by
  have he (e : Index) : AnalyticAt ℂ
      (fun y : Point => ∑ f : Index, K (Pi.single d (1 : ℂ)) f * h (K y) e f) x := by
    apply Finset.analyticAt_fun_sum Finset.univ
    intro f _
    exact analyticAt_const.fun_mul ((hh e f).comp (f := K) (K.analyticAt x))
  change coordPartial a (coordPartial b (fun y =>
    ∑ e : Index, K (Pi.single c (1 : ℂ)) e *
      (∑ f : Index, K (Pi.single d (1 : ℂ)) f * h (K y) e f))) x = _
  rw [coord_twice_weighted_sum (fun e : Index => K (Pi.single c (1 : ℂ)) e) he a b]
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  have hfAn (f : Index) : AnalyticAt ℂ (fun y : Point => h (K y) e f) x := by
    simpa only [Function.comp_apply] using! (hh e f).comp (f := K) (K.analyticAt x)
  rw [coord_twice_weighted_sum (fun f : Index => K (Pi.single d (1 : ℂ)) f)
    (F := fun f (y : Point) => h (K y) e f) hfAn a b]
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  exact coordSecond_comp K (hh e f) a b

/-- One actual coordinate derivative through a constant full-slot tensor
transform and a constant source CLM. No fresh-slot reindex is assumed. -/
theorem coord_transform_comp {r : ℕ} (K : Point →L[ℂ] Point) (A : Index → Point)
    (F : Field r) (x : Point)
    (hF : ∀ w, AnalyticAt ℂ (fun y => F y w) (K x)) (a : Index) (v : Slots r → Index) :
    coordPartial a (fun y => FrameContraction.transform A (F (K y)) v) x =
      ∑ b : Index, K (Pi.single a (1 : ℂ)) b *
        FrameContraction.transform A
          (fun w => coordPartial b (fun y => F y w) (K x)) v := by
  have hAn : AnalyticAt ℂ (fun y : Point =>
      ∑ w : Slots r → Index, (∏ s : Slots r, A (v s) (w s)) * F y w) (K x) := by
    apply Finset.analyticAt_fun_sum Finset.univ
    intro w _
    exact analyticAt_const.fun_mul (hF w)
  change coordPartial a (fun y : Point =>
    ∑ w : Slots r → Index, (∏ s : Slots r, A (v s) (w s)) * F (K y) w) x =
      ∑ b : Index, K (Pi.single a (1 : ℂ)) b *
        (∑ w : Slots r → Index, (∏ s : Slots r, A (v s) (w s)) *
          coordPartial b (fun y : Point => F y w) (K x))
  rw [coordPartial_comp K hAn a]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  exact coord_weighted_sum (fun w : Slots r → Index => ∏ s : Slots r, A (v s) (w s)) hF b

private def slotCons {r : ℕ} (b : Index) (w : Slots r → Index) : Slots (r + 1) → Index :=
  Sum.elim (Fin.cases b (fun i : Fin r => w (.inl i))) (fun j : Fin 4 => w (.inr j))

private theorem slotCons_head {r : ℕ} (b : Index) (w : Slots r → Index) :
    slotCons b w (.inl 0) = b := rfl

private theorem slotCons_tail {r : ℕ} (b : Index) (w : Slots r → Index) :
    tail (slotCons b w) = w := by
  funext s
  cases s <;> rfl

private def splitEquiv (r : ℕ) :
    (Slots (r + 1) → Index) ≃ Index × (Slots r → Index) where
  toFun w := (w (.inl 0), tail w)
  invFun w := slotCons w.1 w.2
  left_inv w := by
    funext s
    cases s with
    | inl i => exact Fin.cases rfl (fun _ => rfl) i
    | inr j => rfl
  right_inv w := by
    apply Prod.ext
    · exact slotCons_head w.1 w.2
    · exact slotCons_tail w.1 w.2

private theorem split_product {r : ℕ} (A : Index → Point)
    (v : Slots (r + 1) → Index) (b : Index) (w : Slots r → Index) :
    (∏ s : Slots (r + 1), A (v s) (slotCons b w s)) =
      A (v (.inl 0)) b * (∏ s : Slots r, A (tail v s) (w s)) := by
  simp only [Fintype.prod_sum_type]
  rw [Fin.prod_univ_succ]
  simp only [slotCons, tail, Sum.elim_inl, Sum.elim_inr, Fin.cases_zero, Fin.cases_succ]
  exact mul_assoc _ _ _

/-- The fresh-slot sum is PROVED by the actual head/tail equivalence. -/
private theorem transform_partialStep {r : ℕ} (A : Index → Point) (F : Field r)
    (x : Point) (v : Slots (r + 1) → Index) :
    FrameContraction.transform A (partialStep F x) v =
      ∑ b : Index, A (v (.inl 0)) b * FrameContraction.transform A
        (fun w => coordPartial b (fun y => F y w) x) (tail v) := by
  unfold FrameContraction.transform partialStep
  calc
    _ = ∑ p : Index × (Slots r → Index),
        (∏ s : Slots (r + 1), A (v s) (slotCons p.1 p.2 s)) *
          coordPartial p.1 (fun y => F y p.2) x := by
      have he := (splitEquiv r).symm.sum_comp (fun w : Slots (r + 1) → Index =>
          (∏ s : Slots (r + 1), A (v s) (w s)) *
            coordPartial (w (.inl 0)) (fun y => F y (tail w)) x)
      change (∑ p : Index × (Slots r → Index),
        (∏ s : Slots (r + 1), A (v s) (slotCons p.1 p.2 s)) *
          coordPartial (slotCons p.1 p.2 (.inl 0))
            (fun y => F y (tail (slotCons p.1 p.2))) x) = _ at he
      simpa only [slotCons_head, slotCons_tail] using! he.symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      rw [split_product]
      ring

/-- The new derivative slot and all existing tensor slots transform by
the SAME K. This is partialStep,not a nonlinear covariant derivative. -/
theorem partialStep_pullback {r : ℕ} (K : Point →L[ℂ] Point) (F : Field r)
    (x : Point) (hF : ∀ w, AnalyticAt ℂ (fun y => F y w) (K x))
    (v : Slots (r + 1) → Index) :
    partialStep (fun y => FrameContraction.transform
      (fun i => K (Pi.single i (1 : ℂ))) (F (K y))) x v =
      FrameContraction.transform (fun i => K (Pi.single i (1 : ℂ))) (partialStep F (K x)) v := by
  change coordPartial (v (.inl 0)) (fun y => FrameContraction.transform
    (fun i => K (Pi.single i (1 : ℂ))) (F (K y)) (tail v)) x = _
  rw [coord_transform_comp K (fun i => K (Pi.single i (1 : ℂ))) F x hF]
  exact (transform_partialStep (fun i => K (Pi.single i (1 : ℂ))) F (K x) v).symm

private theorem analyticAt_partialJet (F : Field 0) (x : Point)
    (hF : ∀ w, AnalyticAt ℂ (fun y => F y w) x) :
    ∀ k (v : Slots k → Index), AnalyticAt ℂ (fun y => partialJet F k y v) x := by
  intro k
  induction k with
  | zero => exact hF
  | succ k ih =>
      intro v
      exact coord_analytic (ih (tail v)) (v (.inl 0))

/-- All ordered slots and all k,using the ORIGINAL Slots/tail/partialJet.
Only local scalar analyticity is required;no common radius in k is asserted. -/
theorem partialJet_pullback (K : Point →L[ℂ] Point) (F : Field 0) :
    ∀ (k : ℕ) (x : Point)
      (_hF : ∀ w, AnalyticAt ℂ (fun y => F y w) (K x)) (v : Slots k → Index),
      partialJet (fun y => FrameContraction.transform
        (fun i => K (Pi.single i (1 : ℂ))) (F (K y))) k x v =
        FrameContraction.transform (fun i => K (Pi.single i (1 : ℂ))) (partialJet F k (K x)) v := by
  intro k
  induction k with
  | zero => intro x hF v; rfl
  | succ k ih =>
      intro x hF v
      have hNear : ∀ᶠ y : Point in 𝓝 x, ∀ w : Slots 0 → Index,
          AnalyticAt ℂ (fun z => F z w) (K y) :=
        K.continuous.continuousAt.tendsto.eventually
          (Filter.eventually_all.mpr (fun w => (hF w).eventually_analyticAt))
      have he : partialJet (fun y => FrameContraction.transform
          (fun i => K (Pi.single i (1 : ℂ))) (F (K y))) k =ᶠ[𝓝 x]
          (fun y => FrameContraction.transform
            (fun i => K (Pi.single i (1 : ℂ))) (partialJet F k (K y))) :=
        hNear.mono (fun y hy => funext (fun w => ih y hy w))
      change coordPartial (v (.inl 0)) (fun y => partialJet
        (fun z => FrameContraction.transform (fun i => K (Pi.single i (1 : ℂ))) (F (K z)))
          k y (tail v)) x = _
      rw [coord_congr (he.mono (fun y hy => congrFun hy (tail v))) (v (.inl 0))]
      exact partialStep_pullback K (fun y => partialJet F k y) x
        (analyticAt_partialJet F (K x) hF k) v

end ProjectiveTwistorEinsteinGerms.ConstantLinearCoordinatePullback


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ConstantLinearCurvaturePullback

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature CoordinateCovariantJets
open ConstantLinearCoordinatePullback
open scoped BigOperators Topology Matrix.Norms.Elementwise

private def tuple4 (a b c d : Index) : Slots 0 → Index :=
  Sum.elim (fun i : Fin 0 => Fin.elim0 i) ![a, b, c, d]

private theorem tuple4_of (v : Slots 0 → Index) :
    tuple4 (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3)) = v := by
  funext s
  cases s with
  | inl i => exact Fin.elim0 i
  | inr j => fin_cases j <;> rfl

private def tensorField (S : Second) : (Slots 0 → Index) → ℂ :=
  fun v => S (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))

private def pullTensor (A : Index → Point) (S : Second) : Second :=
  fun a b c d => FrameContraction.transform A (tensorField S) (tuple4 a b c d)

private theorem pullTensor_field (A : Index → Point) (S : Second) (v : Slots 0 → Index) :
    tensorField (pullTensor A S) v = FrameContraction.transform A (tensorField S) v := by
  change FrameContraction.transform A (tensorField S)
    (tuple4 (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))) =
      FrameContraction.transform A (tensorField S) v
  rw [tuple4_of]

private def tuplePerm {r : ℕ} (p : Equiv.Perm (Slots r)) :
    (Slots r → Index) ≃ (Slots r → Index) where
  toFun w := w ∘ p
  invFun w := w ∘ p.symm
  left_inv w := by funext s; simp only [Function.comp_apply, p.apply_symm_apply]
  right_inv w := by funext s; simp only [Function.comp_apply, p.symm_apply_apply]

/-- Permuting all covariant input slots commutes with the actual finite
tensor transform. The tuple reindex and product reindex are both proved. -/
private theorem transform_perm {r : ℕ} (A : Index → Point)
    (F : (Slots r → Index) → ℂ) (p : Equiv.Perm (Slots r)) (v : Slots r → Index) :
    FrameContraction.transform A (fun w => F (w ∘ p)) v =
      FrameContraction.transform A F (v ∘ p) := by
  have hp (w : Slots r → Index) :
      (∏ s : Slots r, A (v (p s)) (w (p s))) = (∏ s : Slots r, A (v s) (w s)) :=
    Equiv.prod_comp p (fun s : Slots r => A (v s) (w s))
  have hs := Equiv.sum_comp (tuplePerm p) (fun w : Slots r → Index =>
      (∏ s : Slots r, A ((v ∘ p) s) (w s)) * F w)
  change (∑ w : Slots r → Index,
    (∏ s : Slots r, A (v (p s)) (w (p s))) * F (w ∘ p)) =
      (∑ w : Slots r → Index, (∏ s : Slots r, A (v (p s)) (w s)) * F w) at hs
  change (∑ w : Slots r → Index,
    (∏ s : Slots r, A (v s) (w s)) * F (w ∘ p)) =
      (∑ w : Slots r → Index, (∏ s : Slots r, A (v (p s)) (w s)) * F w)
  calc
    _ = ∑ w : Slots r → Index,
        (∏ s : Slots r, A (v (p s)) (w (p s))) * F (w ∘ p) := by
      apply Finset.sum_congr rfl
      intro w _
      exact congrArg (fun z : ℂ => z * F (w ∘ p)) (hp w).symm
    _ = _ := hs

private def p1 : Equiv.Perm (Fin 4) where
  toFun := ![0, 2, 1, 3]
  invFun := ![0, 2, 1, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def p2 : Equiv.Perm (Fin 4) where
  toFun := ![1, 3, 0, 2]
  invFun := ![2, 0, 3, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def p3 : Equiv.Perm (Fin 4) where
  toFun := ![0, 3, 1, 2]
  invFun := ![0, 2, 3, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def p4 : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 0, 3]
  invFun := ![2, 0, 1, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def slotsPerm (p : Equiv.Perm (Fin 4)) : Equiv.Perm (Slots 0) :=
  Equiv.sumCongr (Equiv.refl (Fin 0)) p

/-- EXACT original linear(second)[a,b,c,d] slot order and signs. -/
private theorem field_linear (S : Second) (v : Slots 0 → Index) :
    tensorField (linear S) v =
      (tensorField S (v ∘ slotsPerm p1) + tensorField S (v ∘ slotsPerm p2) -
        tensorField S (v ∘ slotsPerm p3) - tensorField S (v ∘ slotsPerm p4)) / 2 := rfl

private theorem transform_combo (A : Index → Point)
    (F1 F2 F3 F4 : (Slots 0 → Index) → ℂ) (v : Slots 0 → Index) :
    FrameContraction.transform A (fun w => (F1 w + F2 w - F3 w - F4 w) / 2) v =
      (FrameContraction.transform A F1 v + FrameContraction.transform A F2 v -
        FrameContraction.transform A F3 v - FrameContraction.transform A F4 v) / 2 := by
  unfold FrameContraction.transform
  have ht (w : Slots 0 → Index) :
      (∏ s : Slots 0, A (v s) (w s)) * ((F1 w + F2 w - F3 w - F4 w) / 2) =
      ((∏ s : Slots 0, A (v s) (w s)) * F1 w +
       (∏ s : Slots 0, A (v s) (w s)) * F2 w -
       (∏ s : Slots 0, A (v s) (w s)) * F3 w -
       (∏ s : Slots 0, A (v s) (w s)) * F4 w) / 2 := by ring
  simp_rw [ht]
  rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem linear_pullTensor (A : Index → Point) (S : Second) :
    tensorField (linear (pullTensor A S)) = FrameContraction.transform A (tensorField (linear S)) := by
  funext v
  have he : tensorField (linear S) = fun w =>
      (tensorField S (w ∘ slotsPerm p1) + tensorField S (w ∘ slotsPerm p2) -
        tensorField S (w ∘ slotsPerm p3) - tensorField S (w ∘ slotsPerm p4)) / 2 :=
    funext (field_linear S)
  have hT : FrameContraction.transform A (tensorField (linear S)) v =
      (FrameContraction.transform A (tensorField S) (v ∘ slotsPerm p1) +
       FrameContraction.transform A (tensorField S) (v ∘ slotsPerm p2) -
       FrameContraction.transform A (tensorField S) (v ∘ slotsPerm p3) -
       FrameContraction.transform A (tensorField S) (v ∘ slotsPerm p4)) / 2 := by
    rw [he, transform_combo]
    rw [transform_perm A (tensorField S) (slotsPerm p1) v,
      transform_perm A (tensorField S) (slotsPerm p2) v,
      transform_perm A (tensorField S) (slotsPerm p3) v,
      transform_perm A (tensorField S) (slotsPerm p4) v]
  have hP := field_linear (pullTensor A S) v
  simp only [pullTensor_field] at hP
  exact hP.trans hT.symm

private abbrev Quad := Index × Index × Index × Index

private def quadEquiv : (Slots 0 → Index) ≃ Quad where
  toFun w := (w (.inr 0), w (.inr 1), w (.inr 2), w (.inr 3))
  invFun q := tuple4 q.1 q.2.1 q.2.2.1 q.2.2.2
  left_inv w := tuple4_of w
  right_inv q := by rcases q with ⟨i, j, e, f⟩; rfl

/-- Split exactly the three Quad products,without unfolding Index itself
(Index is ALSO a product). No recursive simp of all product sums. -/
private theorem sum_quad (F : Quad → ℂ) :
    (∑ q : Quad, F q) = ∑ i : Index, ∑ j : Index, ∑ e : Index, ∑ f : Index, F (i, j, e, f) := by
  calc
    _ = ∑ i : Index, ∑ q : Index × Index × Index, F (i, q) := Fintype.sum_prod_type _
    _ = ∑ i : Index, ∑ j : Index, ∑ q : Index × Index, F (i, j, q) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Fintype.sum_prod_type _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact Fintype.sum_prod_type _

private theorem transform_four (A : Index → Point) (S : Second) (a b c d : Index) :
    FrameContraction.transform A (tensorField S) (tuple4 a b c d) =
      ∑ i : Index, ∑ j : Index, ∑ e : Index, ∑ f : Index,
        A a i * A b j * A c e * A d f * S i j e f := by
  unfold FrameContraction.transform
  have hr :
      (∑ w : Slots 0 → Index, (∏ s : Slots 0, A (tuple4 a b c d s) (w s)) * tensorField S w) =
      ∑ q : Quad, (∏ s : Slots 0, A (tuple4 a b c d s)
        (tuple4 q.1 q.2.1 q.2.2.1 q.2.2.2 s)) * S q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    simpa only [quadEquiv, tensorField] using!
      (quadEquiv.symm.sum_comp (fun w : Slots 0 → Index =>
        (∏ s : Slots 0, A (tuple4 a b c d s) (w s)) * tensorField S w)).symm
  rw [hr, sum_quad]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  rw [Fintype.prod_sum_type, Fin.prod_univ_zero, one_mul, Fin.prod_univ_four]
  rfl

private theorem swap_pairs (F : Index → Index → Index → Index → ℂ) :
    (∑ e : Index, ∑ f : Index, ∑ i : Index, ∑ j : Index, F e f i j) =
      ∑ i : Index, ∑ j : Index, ∑ e : Index, ∑ f : Index, F e f i j := by
  calc
    _ = ∑ e : Index, ∑ i : Index, ∑ f : Index, ∑ j : Index, F e f i j := by
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_comm
    _ = ∑ i : Index, ∑ e : Index, ∑ f : Index, ∑ j : Index, F e f i j := Finset.sum_comm
    _ = ∑ i : Index, ∑ e : Index, ∑ j : Index, ∑ f : Index, F e f i j := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

private theorem actual_second_as_pullTensor (K : Point →L[ℂ] Point)
    (h : MetricField) (x : Point)
    (hh : ∀ e f, AnalyticAt ℂ (fun y => h y e f) (K x)) :
    metricSecond (metricPullback K h) x =
      pullTensor (fun a => K (Pi.single a (1 : ℂ))) (metricSecond h (K x)) := by
  funext a b c d
  rw [metricSecond_pullback K h x hh a b c d]
  change _ = FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
    (tensorField (metricSecond h (K x))) (tuple4 a b c d)
  rw [transform_four]
  simp only [Finset.mul_sum]
  calc
    _ = ∑ i : Index, ∑ j : Index, ∑ e : Index, ∑ f : Index,
        K (Pi.single c (1 : ℂ)) e *
          (K (Pi.single d (1 : ℂ)) f *
            (K (Pi.single a (1 : ℂ)) i *
              (K (Pi.single b (1 : ℂ)) j * metricSecond h (K x) i j e f))) :=
      swap_pairs _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      ring

/-- Actual metricSecond/linear pullback,then the original Field0 transform.
There is no independent Hessian or finite-permutation witness in the input.
K need NOT be an equivalence,isometry or metric-compatible map. -/
theorem linear_metricSecond_pullback (K : Point →L[ℂ] Point) (h : MetricField) (x : Point)
    (hh : ∀ e f, AnalyticAt ℂ (fun y => h y e f) (K x)) :
    (∀ a b c d : Index,
      linear (metricSecond (metricPullback K h) x) a b c d =
        ∑ i : Index, ∑ j : Index, ∑ e : Index, ∑ f : Index,
          K (Pi.single a (1 : ℂ)) i * K (Pi.single b (1 : ℂ)) j *
            K (Pi.single c (1 : ℂ)) e * K (Pi.single d (1 : ℂ)) f *
              linear (metricSecond h (K x)) i j e f) ∧
    ∀ v : Slots 0 → Index,
      linear (metricSecond (metricPullback K h) x)
        (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3)) =
      FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
        (fun w => linear (metricSecond h (K x))
          (w (.inr 0)) (w (.inr 1)) (w (.inr 2)) (w (.inr 3))) v := by
  have hSecond := actual_second_as_pullTensor K h x hh
  have hField : tensorField (linear (metricSecond (metricPullback K h) x)) =
      FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
        (tensorField (linear (metricSecond h (K x)))) := by
    rw [hSecond]
    exact linear_pullTensor _ _
  constructor
  · intro a b c d
    have he := congrFun hField (tuple4 a b c d)
    change linear (metricSecond (metricPullback K h) x) a b c d =
      FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
        (tensorField (linear (metricSecond h (K x)))) (tuple4 a b c d) at he
    exact he.trans (transform_four _ _ a b c d)
  · intro v
    exact congrFun hField v

end ProjectiveTwistorEinsteinGerms.ConstantLinearCurvaturePullback


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedNegatedFixedFrameVariation

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature CoordinateCovariantJets
open NativeJetVariation GaussianCoordinateResidual GaussianCoordinateConnection GaussianCoordinateRicci
open ActualConstraintJets LorentzWavePair
open ActualGaussianFirstOrderSystem ActualGaussianFiniteCKAdapter ActualGaussianHolonomicity
open ActualGaussianSelectedMetricVariation ActualGaussianSelectedNativeJetVariation
open ActualTTGaussianPhysicalPullback ActualTTGaussianFrameEquiv
open ConstantLinearCoordinatePullback ConstantLinearCurvaturePullback
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private def physicalLinearField (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) : Field 0 := fun x v =>
  linear (metricSecond (hPhys N w) x)
    (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))

private def auxiliaryLinearField (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) : Field 0 := fun x v =>
  linear (metricSecond (metricPerturbation N w) x)
    (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))

private theorem hPhys_analytic (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (x : Point) (a b : Index) :
    AnalyticAt ℂ (fun y => hPhys N w y a b) x := by
  unfold hPhys
  apply Finset.analyticAt_fun_sum Finset.univ
  intro nu _
  apply analyticAt_const.fun_mul
  apply Finset.analyticAt_fun_sum Finset.univ
  intro l _
  exact (analyticAt_wave _ _ _ _ x a b).fun_add (analyticAt_wave _ _ _ _ x a b)

private theorem coord_analytic {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) : AnalyticAt ℂ (coordPartial a f) x := by
  have he : chartPartial (chartIndex.symm a) f = coordPartial a f := by
    funext y
    simp only [chartPartial, Equiv.apply_symm_apply]
  rw [← he]
  exact analyticAt_chartPartial hf (chartIndex.symm a)

private theorem physicalLinear_analytic (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (x : Point) (v : Slots 0 → Index) :
    AnalyticAt ℂ (fun y => physicalLinearField N w y v) x := by
  have hSecond (i j a b : Index) : AnalyticAt ℂ
      (fun y => metricSecond (hPhys N w) y i j a b) x := by
    simpa only [metricSecond, metricFirst] using!
      coord_analytic (coord_analytic (hPhys_analytic N w x a b) j) i
  have h1 := hSecond (v (.inr 0)) (v (.inr 2)) (v (.inr 1)) (v (.inr 3))
  have h2 := hSecond (v (.inr 1)) (v (.inr 3)) (v (.inr 0)) (v (.inr 2))
  have h3 := hSecond (v (.inr 0)) (v (.inr 3)) (v (.inr 1)) (v (.inr 2))
  have h4 := hSecond (v (.inr 1)) (v (.inr 2)) (v (.inr 0)) (v (.inr 3))
  have h := (((h1.fun_add h2).fun_sub h3).fun_sub h4).div_const (c := (2 : ℂ))
  simpa only [physicalLinearField, linear] using! h

private theorem coord_neg (a : Index) (f : Point → ℂ) (x : Point) :
    coordPartial a (fun y => -f y) x = -coordPartial a f x := by
  simpa only [neg_one_mul] using WaveMetricGeometry.coordPartial_const_mul (-1 : ℂ) f x a

private theorem second_neg (h : MetricField) (x : Point) :
    metricSecond (-h) x = -metricSecond h x := by
  funext a b c d
  have he : (fun y => metricFirst (-h) y b c d) =
      (fun y => -metricFirst h y b c d) := by
    funext y
    change coordPartial b (fun z => -h z c d) y = -coordPartial b (fun z => h z c d) y
    exact coord_neg b (fun z => h z c d) y
  change coordPartial a (fun y => metricFirst (-h) y b c d) x =
    -coordPartial a (fun y => metricFirst h y b c d) x
  rw [he]
  exact coord_neg a (fun y => metricFirst h y b c d) x

private theorem linear_neg (second : Second) (a b c d : Index) :
    linear (-second) a b c d = -linear second a b c d := by
  simp only [linear, Pi.neg_apply]
  ring

private theorem partialJet_neg (F : Field 0) (k : ℕ) :
    partialJet (fun y v => -F y v) k = fun y v => -partialJet F k y v := by
  induction k with
  | zero => rfl
  | succ k ih =>
      funext x v
      change coordPartial (v (.inl 0))
        (fun y => partialJet (fun z w => -F z w) k y (tail v)) x =
        -coordPartial (v (.inl 0)) (fun y => partialJet F k y (tail v)) x
      rw [ih]
      exact coord_neg (v (.inl 0)) (fun y => partialJet F k y (tail v)) x

private theorem auxiliary_eq_neg_pullback (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    metricPerturbation N w = -metricPullback ActualTTGaussianWave.T (hPhys N w) := by
  funext x a b
  obtain ⟨a, rfl⟩ := chartIndex.surjective a
  obtain ⟨b, rfl⟩ := chartIndex.surjective b
  have hp : (∑ i : Index, ∑ j : Index,
      hPhys N w (ActualTTGaussianWave.T x) i j * PhysicalFrame.frame a i * PhysicalFrame.frame b j) =
      metricPullback ActualTTGaussianWave.T (hPhys N w) x (chartIndex a) (chartIndex b) := by
    simp only [metricPullback, ActualTTGaussianWave.T_direction, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact (metricPerturbation_eq_neg_physical_pullback N w x a b).trans (congrArg Neg.neg hp)

private theorem auxiliaryLinear_eq (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    auxiliaryLinearField N w = fun x v =>
      -FrameContraction.transform (fun a => ActualTTGaussianWave.T (Pi.single a (1 : ℂ)))
        (physicalLinearField N w (ActualTTGaussianWave.T x)) v := by
  funext x v
  have hn := (linear_metricSecond_pullback ActualTTGaussianWave.T (hPhys N w) x
    (hPhys_analytic N w (ActualTTGaussianWave.T x))).2 v
  change linear (metricSecond (metricPerturbation N w) x)
    (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3)) = _
  rw [auxiliary_eq_neg_pullback, second_neg, linear_neg]
  exact congrArg Neg.neg hn

private theorem auxiliary_partialJet (N : Nat)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) (k : ℕ) (v : Slots k → Index) :
    partialJet (auxiliaryLinearField N w) k 0 v =
      -FrameContraction.transform (fun a => ActualTTGaussianWave.T (Pi.single a (1 : ℂ)))
        (partialJet (physicalLinearField N w) k 0) v := by
  rw [auxiliaryLinear_eq, partialJet_neg]
  have hp := partialJet_pullback ActualTTGaussianWave.T (physicalLinearField N w) k 0
    (physicalLinear_analytic N w (ActualTTGaussianWave.T 0)) v
  simpa only [map_zero] using congrArg Neg.neg hp

private theorem basis_expand (x : Point) :
    x = ∑ j : Index, x j • (Pi.single j (1 : ℂ) : Point) := by
  funext i
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]

/-- ACTUAL finite product/sum identity for composition of two constant
full-slot contractions. No composition/transport witness is assumed. -/
private theorem transform_comp {k : ℕ} (A B : Index → Point)
    (F : (Slots k → Index) → ℂ) (v : Slots k → Index) :
    FrameContraction.transform B (FrameContraction.transform A F) v =
      FrameContraction.transform (fun i j => ∑ b : Index, B i b * A b j) F v := by
  unfold FrameContraction.transform
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  have hProd :
      (∑ w : Slots k → Index, ∏ s : Slots k, B (v s) (w s) * A (w s) (z s)) =
      ∏ s : Slots k, ∑ b : Index, B (v s) b * A b (z s) :=
    (Fintype.prod_sum (fun s : Slots k => fun b : Index => B (v s) b * A b (z s))).symm
  calc
    _ = (∑ w : Slots k → Index, ∏ s : Slots k, B (v s) (w s) * A (w s) (z s)) * F z := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by rw [hProd]

private theorem inverse_transform {k : ℕ} (F : (Slots k → Index) → ℂ)
    (v : Slots k → Index) :
    FrameContraction.transform (fun a => S (Pi.single a (1 : ℂ)))
      (FrameContraction.transform (fun a => ActualTTGaussianWave.T (Pi.single a (1 : ℂ))) F) v = F v := by
  have hc (i j : Index) : (∑ b : Index,
      S (Pi.single i (1 : ℂ)) b * ActualTTGaussianWave.T (Pi.single b (1 : ℂ)) j) =
      (Pi.single i (1 : ℂ) : Point) j := by
    have hb := congrArg (fun x : Point => ActualTTGaussianWave.T x j)
      (basis_expand (S (Pi.single i (1 : ℂ))))
    have hs : ActualTTGaussianWave.T (S (Pi.single i (1 : ℂ))) j =
        ∑ b : Index, S (Pi.single i (1 : ℂ)) b * ActualTTGaussianWave.T (Pi.single b (1 : ℂ)) j := by
      simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] using! hb
    exact hs.symm.trans (congrFun (inverse_identities.2.1 (Pi.single i (1 : ℂ))) j)
  have hFrame : (fun i j => ∑ b : Index,
      S (Pi.single i (1 : ℂ)) b * ActualTTGaussianWave.T (Pi.single b (1 : ℂ)) j) =
      (fun i => Pi.single i (1 : ℂ)) := by
    funext i j
    exact hc i j
  rw [transform_comp, hFrame, FrameContraction.transform_identity]

/-- SAME NEGATED auxiliary metric,ordinary inverse,CONSTANT S-frame.
No claim about a nonlinear coordinate-pullback metric or a perturbed
orthonormal/moving frame is made. Only SelectedContract,hr,w are inputs. -/
theorem same_selected_negated_fixed_frame_variation (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    let gLine : ℂ → MetricField := fun s => metricFamily N VG (s • w, 0)
    let FPhys : Field 0 := fun x a => linear (metricSecond (hPhys N w) x)
      (a (.inr 0)) (a (.inr 1)) (a (.inr 2)) (a (.inr 3))
    (∀ (k : ℕ) (v : Slots k → Index),
      nativeJet (-(gLine 0)) (CoordinateMetricNegation.ordinaryInverse (-(gLine 0))) k 0 v = 0) ∧
    ∀ (k : ℕ) (v : Slots k → Index),
      HasDerivAt (fun s : ℂ => FrameContraction.transform
        (fun a => S (Pi.single a (1 : ℂ)))
        (nativeJet (-(gLine s)) (CoordinateMetricNegation.ordinaryInverse (-(gLine s))) k 0) v)
        (partialJet FPhys k 0 v) 0 := by
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let g := metricFamily N VG
  let inv := inverseFamily N VG
  let gLine : ℂ → MetricField := fun s => g (s • w, 0)
  let iLine : ℂ → MetricField := fun s => inv (s • w, 0)
  have hGeometry := same_selected_geometry_and_native_variation N rB VC r VG hr hContract w
  have hLinear := ActualGaussianSelectedNativeLinearization.same_selected_native_linearization
    N rB VC r VG hr hContract w
  have hParam : AnalyticAt ℂ
      (fun s : ℂ => (((s • w, 0), (0 : Point)) : CoefficientBase (Parameter q))) 0 :=
    ((analyticAt_id.fun_smul analyticAt_const).prod analyticAt_const).prod analyticAt_const
  have hZero : (((0 : ℂ) • w, 0), (0 : Point)) = (0 : CoefficientBase (Parameter q)) := by
    simp only [zero_smul]
    rfl
  have hAuxHD (k : ℕ) (v : Slots k → Index) :
      HasDerivAt (fun s : ℂ => nativeJet (gLine s) (iLine s) k 0 v)
        (partialJet (auxiliaryLinearField N w) k 0 v) 0 := by
    have ha := (hGeometry.1 (0 : CoefficientBase (Parameter q)) (Metric.mem_ball_self hr)).2.2.2 k v
    have hl : AnalyticAt ℂ (fun s : ℂ => nativeJet (gLine s) (iLine s) k 0 v) 0 := by
      simpa only [gLine, iLine, g, inv, Function.comp_apply] using! ha.comp_of_eq hParam hZero
    exact hl.differentiableAt.hasDerivAt.congr_deriv ((hLinear.2.2 k).2 v)
  have hNeg (s : ℂ) (k : ℕ) (v : Slots k → Index) :
      nativeJet (-(gLine s)) (CoordinateMetricNegation.ordinaryInverse (-(gLine s))) k 0 v =
        -nativeJet (gLine s) (iLine s) k 0 v := by
    obtain ⟨_hI, _hU, _hC, _hR, _hLC, _hRic, _hSc, _hP, _hW, hN⟩ :=
      CoordinateMetricNegation.ordinary_negation (gLine s)
    have he := congrFun (congrFun (hN k) 0) v
    simpa only [CoordinateMetricNegation.ordinaryInverse, gLine, iLine, g, inv, inverseFamily,
      Pi.neg_apply] using! he
  have hW0 : ∀ᶠ x : Point in 𝓝 0, ∀ a b c d : Index,
      WaveMetricGeometry.weyl (gLine 0) (iLine 0) x a b c d = 0 := by
    simpa only [gLine, iLine, g, inv, zero_smul] using!
      hGeometry.2.1.mono (fun x hx => hx.2)
  have hBackground (k : ℕ) (v : Slots k → Index) :
      nativeJet (-(gLine 0)) (CoordinateMetricNegation.ordinaryInverse (-(gLine 0))) k 0 v = 0 := by
    have hGerm := NativeJetVariationGerm.nativeJet_zero_of_weyl_zero_germ
      (gLine 0) (iLine 0) (0 : Point) hW0 k
    have hp : nativeJet (gLine 0) (iLine 0) k 0 v = 0 := by
      simpa only [Pi.zero_apply] using congrFun hGerm.eq_of_nhds v
    exact (hNeg 0 k v).trans (by rw [hp, neg_zero])
  refine ⟨hBackground, ?_⟩
  intro k v
  have hNegHD (a : Slots k → Index) :
      HasDerivAt (fun s : ℂ =>
        nativeJet (-(gLine s)) (CoordinateMetricNegation.ordinaryInverse (-(gLine s))) k 0 a)
        (-partialJet (auxiliaryLinearField N w) k 0 a) 0 := by
    exact (hAuxHD k a).neg.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun s => hNeg s k a))
  have hFrameHD : HasDerivAt (fun s : ℂ => FrameContraction.transform
      (fun a => S (Pi.single a (1 : ℂ)))
      (nativeJet (-(gLine s)) (CoordinateMetricNegation.ordinaryInverse (-(gLine s))) k 0) v)
      (FrameContraction.transform (fun a => S (Pi.single a (1 : ℂ)))
        (fun a => -partialJet (auxiliaryLinearField N w) k 0 a) v) 0 := by
    simpa only [FrameContraction.transform] using!
      HasDerivAt.fun_sum (u := Finset.univ) (fun a _ => (hNegHD a).const_mul
        (∏ s : Slots k, S (Pi.single (v s) (1 : ℂ)) (a s)))
  have hValue : (fun a : Slots k → Index => -partialJet (auxiliaryLinearField N w) k 0 a) =
      FrameContraction.transform (fun a => ActualTTGaussianWave.T (Pi.single a (1 : ℂ)))
        (partialJet (physicalLinearField N w) k 0) := by
    funext a
    rw [auxiliary_partialJet, neg_neg]
  apply hFrameHD.congr_deriv
  rw [hValue]
  exact inverse_transform (partialJet (physicalLinearField N w) k 0) v

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedNegatedFixedFrameVariation


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedMovingFrameVariation

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature CoordinateCovariantJets
open NativeJetVariation GaussianCoordinateResidual CKConstraintNormal
open ActualConstraintJets
open ActualGaussianFirstOrderSystem ActualGaussianFiniteCKAdapter ActualGaussianHolonomicity
open ActualGaussianSelectedMetricVariation ActualGaussianSelectedNativeJetVariation
open ActualTTGaussianPhysicalPullback ActualTTGaussianFrameEquiv
open MetricFrameOperations IndefiniteMetricFrame
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- The SAME negative auxiliary metric at Gaussian Point0,in the computed
fixed S-coordinates. Both contractions are complex bilinear. -/
def originGram (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) : Matrix Index Index ℂ :=
  Matrix.of (fun a b => pair (-(metricFamily N VG p (0 : Point)))
    (S (Pi.single a (1 : ℂ))) (S (Pi.single b (1 : ℂ))))

/-- The vector solder for that SAME metric and origin. The total formula
uses only public computed definitions;admissibility is derived below. -/
def movingSolder (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) (u : Point) : Point :=
  S (MetricSolder.solder (originGram N VG p) u)

private theorem basis_expand (u : Point) :
    u = ∑ a : Index, u a • (Pi.single a (1 : ℂ) : Point) := by
  funext b
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]

private theorem pair_basis (B : Matrix Index Index ℂ) (a b : Index) :
    pair B (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) = B a b := by
  simp [pair, Pi.single_apply]

/-- Finite bilinearity,with the ORIGINAL Point norm and the actual CLM.
No pullback/finite-sum identity is supplied as a hypothesis. -/
private theorem pair_linear_pullback (B : Matrix Index Index ℂ)
    (K : Point →L[ℂ] Point) (u v : Point) :
    pair (Matrix.of (fun a b => pair B (K (Pi.single a (1 : ℂ)))
      (K (Pi.single b (1 : ℂ))))) u v = pair B (K u) (K v) := by
  have hu : K u = ∑ a : Index, u a • K (Pi.single a (1 : ℂ)) := by
    simpa only [map_sum, map_smul] using congrArg K (basis_expand u)
  have hv : K v = ∑ b : Index, v b • K (Pi.single b (1 : ℂ)) := by
    simpa only [map_sum, map_smul] using congrArg K (basis_expand v)
  symm
  calc
    pair B (K u) (K v) = ∑ a : Index, u a * pair B
        (K (Pi.single a (1 : ℂ))) (K v) := by
      simpa only [map_sum, map_smul, smul_eq_mul] using!
        congrArg (MetricFrameBasis.pairLeftLinear B (K v)) hu
    _ = ∑ a : Index, ∑ b : Index,
        pair B (K (Pi.single a (1 : ℂ))) (K (Pi.single b (1 : ℂ))) * u a * v b := by
      apply Finset.sum_congr rfl
      intro a _
      have hr : pair B (K (Pi.single a (1 : ℂ))) (K v) =
          ∑ b : Index, v b * pair B (K (Pi.single a (1 : ℂ)))
            (K (Pi.single b (1 : ℂ))) := by
        simpa only [map_sum, map_smul, smul_eq_mul] using!
          congrArg (MetricSolder.pairRightLinear B (K (Pi.single a (1 : ℂ)))) hv
      rw [hr, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := rfl

/-- The flat Gaussian (+---) Gram is the existing physical eta Gram after
T. The coordinate time slot is not identified with physical E0. -/
private theorem flat_gram_T :
    Matrix.of (fun a b => pair FixedTangent.metric
      (ActualTTGaussianWave.T (Pi.single a (1 : ℂ)))
      (ActualTTGaussianWave.T (Pi.single b (1 : ℂ)))) =
      -(GaussianCoordinateResidual.metric ActualGaussianZeroAmplitudeBackground.flatGamma 0) := by
  ext a b
  obtain ⟨i, rfl⟩ := chartIndex.surjective a
  obtain ⟨j, rfl⟩ := chartIndex.surjective b
  change pair FixedTangent.metric
    (ActualTTGaussianWave.T (Pi.single (chartIndex i) (1 : ℂ)))
    (ActualTTGaussianWave.T (Pi.single (chartIndex j) (1 : ℂ))) = _
  rw [ActualTTGaussianWave.T_direction, ActualTTGaussianWave.T_direction, pair_metric_frame]
  change (if i = j then (if i = 0 then (1 : ℂ) else -1) else 0) =
    -(blockMetric (1 : SpatialMatrix) (chartIndex.symm (chartIndex i)) (chartIndex.symm (chartIndex j)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j <;> simp [blockMetric, eq_comm]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [blockMetric]
    · by_cases h : i = j <;> simp [blockMetric, Matrix.one_apply, h]

private theorem flat_pair_S (u v : Point) :
    pair (-(GaussianCoordinateResidual.metric ActualGaussianZeroAmplitudeBackground.flatGamma 0))
      (S u) (S v) = pair FixedTangent.metric u v := by
  rw [← flat_gram_T, pair_linear_pullback]
  rw [inverse_identities.2.1 u, inverse_identities.2.1 v]

private def matrixEntry (a b : Index) : Matrix Index Index ℂ →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) b : (Index → ℂ) →L[ℂ] ℂ).comp
    (ContinuousLinearMap.proj (R := ℂ) a : (Matrix Index Index ℂ) →L[ℂ] (Index → ℂ))

private theorem metric_symmetric_of_rows (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hRows : ActualGaussianSymmetricRHS.SymmetricRows
      (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG (p, 0))) :
    ∀ a b, metricFamily N VG p 0 a b = metricFamily N VG p 0 b a := by
  intro a b
  obtain ⟨a, rfl⟩ := chartIndex.surjective a
  obtain ⟨b, rfl⟩ := chartIndex.surjective b
  simp only [metricFamily, GaussianCoordinateResidual.metric, Equiv.symm_apply_apply]
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b <;> rfl
  · refine Fin.cases ?_ (fun j => ?_) b
    · rfl
    · exact hRows (.inl 0) i j

/-- All data are read from the SAME contract. AnalyticAt of a CLM family,
origin flatness and Gram admissibility are not extra inputs. -/
private theorem origin_data (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    originGram N VG 0 = FixedTangent.metric ∧
    (∀ a b, AnalyticAt ℂ (fun p => originGram N VG p a b) 0) ∧
    ∀ᶠ p in 𝓝 (0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N)),
      Admissible (originGram N VG p) ∧
      (∀ a b, AnalyticAt ℂ (fun z => originGram N VG z a b) p) ∧
      (∀ a b, originGram N VG p a b = originGram N VG p b a) := by
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let P := Parameter q
  have hInput := same_selected_metric_inverse_variation N rB VC r VG hr hContract w
  have hFlat : metricFamily N VG 0 0 =
      GaussianCoordinateResidual.metric ActualGaussianZeroAmplitudeBackground.flatGamma 0 := by
    have he : metricFamily N VG 0 =ᶠ[𝓝 (0 : Point)]
        GaussianCoordinateResidual.metric ActualGaussianZeroAmplitudeBackground.flatGamma := by
      simpa only [metricFamily] using! hInput.2.mono (fun x hx => hx.2.1)
    exact he.eq_of_nhds
  have hM0 : originGram N VG 0 = FixedTangent.metric := by
    ext a b
    change pair (-(metricFamily N VG 0 0)) (S (Pi.single a (1 : ℂ)))
      (S (Pi.single b (1 : ℂ))) = FixedTangent.metric a b
    rw [hFlat, flat_pair_S, pair_basis]
  have hEmbed (p : P) : AnalyticAt ℂ (fun z : P => (z, (0 : Point))) p :=
    analyticAt_id.prod analyticAt_const
  have hAt (p : P) (hp : (p, (0 : Point)) ∈ Metric.ball
      (0 : CoefficientBase P) r) :
      ∀ a b, AnalyticAt ℂ (fun z => originGram N VG z a b) p := by
    have hg : AnalyticAt ℂ (fun z : P => metricFamily N VG z 0) p := by
      simpa only [metricFamily, Function.comp_apply] using!
        ((hInput.1 (p, 0) hp).2.2.1).comp
          (f := fun z : P => (z, (0 : Point))) (hEmbed p)
    intro a b
    change AnalyticAt ℂ (fun z : P => pair (-(metricFamily N VG z 0))
      (S (Pi.single a (1 : ℂ))) (S (Pi.single b (1 : ℂ)))) p
    apply analyticAt_pair
    · intro i j
      simpa only [matrixEntry, Function.comp_apply, Pi.neg_apply] using!
        (((matrixEntry i j).analyticAt (metricFamily N VG p 0)).comp
          (f := fun z : P => metricFamily N VG z 0) hg).neg
    · intro _
      exact analyticAt_const
    · intro _
      exact analyticAt_const
  have hAn := hAt 0 (Metric.mem_ball_self hr)
  have hAd := AnalyticMetricFrame.eventually_admissible_of_flat hAn hM0
  have hBall : ∀ᶠ p : P in 𝓝 0, (p, (0 : Point)) ∈ Metric.ball
      (0 : CoefficientBase P) r :=
    (hEmbed 0).continuousAt.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hRows := hContract.2.2.2.2.2.1
  refine ⟨hM0, hAn, ?_⟩
  filter_upwards [hAd, hBall] with p hpD hpBall
  refine ⟨hpD, hAt p hpBall, ?_⟩
  have hs := metric_symmetric_of_rows N VG p (hRows (p, 0) hpBall)
  intro a b
  change pair (-(metricFamily N VG p 0)) (S (Pi.single a (1 : ℂ)))
    (S (Pi.single b (1 : ℂ))) = pair (-(metricFamily N VG p 0))
      (S (Pi.single b (1 : ℂ))) (S (Pi.single a (1 : ℂ)))
  apply pair_symm
  intro i j
  change -(metricFamily N VG p 0 i j) = -(metricFamily N VG p 0 j i)
  rw [hs i j]

private theorem transform_comp {k : ℕ} (A B : Index → Point)
    (F : (Slots k → Index) → ℂ) (v : Slots k → Index) :
    FrameContraction.transform B (FrameContraction.transform A F) v =
      FrameContraction.transform (fun i j => ∑ b : Index, B i b * A b j) F v := by
  unfold FrameContraction.transform
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  have hProd :
      (∑ w : Slots k → Index, ∏ s : Slots k, B (v s) (w s) * A (w s) (z s)) =
      ∏ s : Slots k, ∑ b : Index, B (v s) b * A b (z s) :=
    (Fintype.prod_sum (fun s : Slots k => fun b : Index => B (v s) b * A b (z s))).symm
  calc
    _ = (∑ w : Slots k → Index, ∏ s : Slots k, B (v s) (w s) * A (w s) (z s)) * F z := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by rw [hProd]

private theorem transform_linear_comp {k : ℕ} (K : Point →L[ℂ] Point)
    (C : Index → Point) (F : (Slots k → Index) → ℂ) (v : Slots k → Index) :
    FrameContraction.transform (fun a => K (C a)) F v =
      FrameContraction.transform C
        (FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ))) F) v := by
  have hc : (fun i j => ∑ b : Index, C i b * K (Pi.single b (1 : ℂ)) j) =
      (fun i => K (C i)) := by
    funext i j
    have hb := congrArg (fun x : Point => K x j) (basis_expand (C i))
    simpa only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul] using! hb.symm
  rw [transform_comp, hc]

/-- SAME selected family,computed vector solder and moving native
contraction. No frame,inverse,flatness,derivative or Gram witness input.
The neighborhood is derived;no all-parameter admissibility is claimed.
Each k,w has its own ordinary derivative at amplitude=Lambda=0. -/
theorem same_selected_moving_frame_variation (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    let gLine : ℂ → MetricField := fun s => metricFamily N VG (s • w, 0)
    let FPhys : Field 0 := fun x a => linear (metricSecond (hPhys N w) x)
      (a (.inr 0)) (a (.inr 1)) (a (.inr 2)) (a (.inr 3))
    originGram N VG 0 = FixedTangent.metric ∧
    (∀ u : Point, movingSolder N VG 0 u = S u) ∧
    (∀ a b, AnalyticAt ℂ (fun p => originGram N VG p a b) 0) ∧
    (∀ᶠ p in 𝓝 (0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N)),
      Admissible (originGram N VG p) ∧
      (∀ a b, originGram N VG p a b = originGram N VG p b a) ∧
      (∀ u a, AnalyticAt ℂ (fun z => movingSolder N VG z u a) p) ∧
      ∀ u v : Point, pair (-(metricFamily N VG p 0))
        (movingSolder N VG p u) (movingSolder N VG p v) = pair FixedTangent.metric u v) ∧
    (∀ (k : ℕ) (v : Slots k → Index),
      nativeJet (-(gLine 0)) (CoordinateMetricNegation.ordinaryInverse (-(gLine 0))) k 0 v = 0) ∧
    ∀ (k : ℕ) (v : Slots k → Index), HasDerivAt (fun s : ℂ =>
      FrameContraction.transform (fun a => movingSolder N VG (s • w, 0) (Pi.single a (1 : ℂ)))
        (nativeJet (-(gLine s)) (CoordinateMetricNegation.ordinaryInverse (-(gLine s))) k 0) v)
      (partialJet FPhys k 0 v) 0 := by
  let P := Parameter (ActualFiniteWaveConstraintData.parameterCount N)
  let gLine : ℂ → MetricField := fun s => metricFamily N VG (s • w, 0)
  let FPhys : Field 0 := fun x a => linear (metricSecond (hPhys N w) x)
    (a (.inr 0)) (a (.inr 1)) (a (.inr 2)) (a (.inr 3))
  obtain ⟨hM0, hMAn, hNear⟩ := origin_data N rB VC r VG hr hContract w
  have hA0 (u : Point) : movingSolder N VG 0 u = S u := by
    simp only [movingSolder, hM0, MetricSolder.solder_metric]
  have hANear : ∀ᶠ p : P in 𝓝 0,
      Admissible (originGram N VG p) ∧
      (∀ a b, originGram N VG p a b = originGram N VG p b a) ∧
      (∀ u a, AnalyticAt ℂ (fun z => movingSolder N VG z u a) p) ∧
      ∀ u v : Point, pair (-(metricFamily N VG p 0))
        (movingSolder N VG p u) (movingSolder N VG p v) = pair FixedTangent.metric u v := by
    filter_upwards [hNear] with p hp
    refine ⟨hp.1, hp.2.2, ?_, ?_⟩
    · intro u a
      have hc : AnalyticAt ℂ (fun z : P => MetricSolder.solder (originGram N VG z) u) p :=
        AnalyticAt.pi (fun b => MetricSolder.analyticAt_solder_component hp.2.1 hp.1 u b)
      have hs := (S.analyticAt (MetricSolder.solder (originGram N VG p) u)).comp
        (f := fun z : P => MetricSolder.solder (originGram N VG z) u) hc
      simpa only [movingSolder, Function.comp_apply] using!
        ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt _).comp
          (f := fun z : P => S (MetricSolder.solder (originGram N VG z) u)) hs
    · intro u v
      change pair (-(metricFamily N VG p 0))
        (S (MetricSolder.solder (originGram N VG p) u))
        (S (MetricSolder.solder (originGram N VG p) v)) = _
      calc
        _ = pair (originGram N VG p)
            (MetricSolder.solder (originGram N VG p) u)
            (MetricSolder.solder (originGram N VG p) v) :=
          (pair_linear_pullback (-(metricFamily N VG p 0)) S
            (MetricSolder.solder (originGram N VG p) u)
            (MetricSolder.solder (originGram N VG p) v)).symm
        _ = _ := MetricSolder.solder_pair (originGram N VG p) hp.1 hp.2.2 u v
  have hFixed := ActualGaussianSelectedNegatedFixedFrameVariation.same_selected_negated_fixed_frame_variation
    N rB VC r VG hr hContract w
  refine ⟨hM0, hA0, hMAn, hANear, hFixed.1, ?_⟩
  intro k v
  let C : ℂ → Index → Point := fun s a =>
    MetricSolder.solder (originGram N VG (s • w, 0)) (Pi.single a (1 : ℂ))
  let J : ℂ → (Slots k → Index) → ℂ := fun s => FrameContraction.transform
    (fun a => S (Pi.single a (1 : ℂ)))
    (nativeJet (-(gLine s)) (CoordinateMetricNegation.ordinaryInverse (-(gLine s))) k 0)
  have hD0 : Admissible (originGram N VG 0) := by
    rw [hM0]
    exact admissible_metric
  have hLine : AnalyticAt ℂ (fun s : ℂ => ((s • w, 0) : P)) 0 :=
    (analyticAt_id.fun_smul analyticAt_const).prod analyticAt_const
  have hLine0 : (((0 : ℂ) • w, 0) : P) = 0 := Prod.ext (zero_smul ℂ w) rfl
  have hC (a b : Index) : AnalyticAt ℂ (fun s : ℂ => C s a b) 0 := by
    have hc := MetricSolder.analyticAt_solder_component hMAn hD0 (Pi.single a (1 : ℂ)) b
    simpa only [C, Function.comp_apply] using! hc.comp_of_eq hLine hLine0
  have hC0 : C 0 = fun a => Pi.single a (1 : ℂ) := by
    funext a
    simp only [C, zero_smul]
    change MetricSolder.solder (originGram N VG (0 : P)) (Pi.single a (1 : ℂ)) = Pi.single a (1 : ℂ)
    rw [hM0, MetricSolder.solder_metric]
  have hJ (a : Slots k → Index) : HasDerivAt (fun s : ℂ => J s a)
      (partialJet FPhys k 0 a) 0 := hFixed.2 k a
  have hJ0 (a : Slots k → Index) : J 0 a = 0 := by
    have hz : nativeJet (-(gLine 0))
        (CoordinateMetricNegation.ordinaryInverse (-(gLine 0))) k 0 = 0 := by
      funext b
      exact hFixed.1 k b
    change FrameContraction.transform _ _ a = 0
    rw [hz]
    exact FrameContraction.transform_zero _ a
  have hMove := FrameContraction.hasDerivAt_transform_identity_zero C J
    (partialJet FPhys k 0) hC hJ hJ0 hC0 v
  apply hMove.congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun s =>
    transform_linear_comp S (C s)
      (nativeJet (-(gLine s)) (CoordinateMetricNegation.ordinaryInverse (-(gLine s))) k 0) v)

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedMovingFrameVariation


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualTTGaussianSelectedWaveIdentity

open FixedTangent PlaneWaves TimeGauge LorentzWavePair ComplexConjugate
open SelectedCoherentBasis SelectedLorentzPrefix SelectedWaveFamily SelectedWaveAxes
open NormalizedProfiles FiniteMoments ActualTTGaussianPhysicalPullback
open scoped BigOperators

/-- Both fixed real axes are summed before taking the conjugate frequency
branch. Only the REAL scalar inputs are conjugation-fixed. -/
private theorem paired_real_axes (c0 c1 : ℝ) (A : ℂ) (tau : ℝ)
    (k p : Covector) (x : Point) (a b : Index) :
    ((c0 : ℂ) + Complex.I * (c1 : ℂ)) * wave A tau k p x a b +
      conj ((c0 : ℂ) + Complex.I * (c1 : ℂ)) *
        wave (conj A) (-tau) (sigma k) (sigma p) x a b =
    (c0 : ℂ) * (wave A tau k p x a b +
      wave (conj A) (-tau) (sigma k) (sigma p) x a b) +
    (c1 : ℂ) * (wave (Complex.I * A) tau k p x a b +
      wave (conj (Complex.I * A)) (-tau) (sigma k) (sigma p) x a b) := by
  simp only [wave_mul_amplitude, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private theorem coefficient_mode_axes (N : Nat) (c : SelectedLorentzPrefix.Parameters N)
    (nu : ComplexIndex N) (l : Fin (N + 1)) (x : Point) (a b : Index) :
    coefficientCLM N c (nu, l) *
        wave (amplitude N (nu, l)) (frequency N (nu, l)) (null N (nu, l))
          (SelectedWaveFamily.polarization N (nu, l)) x a b +
      conj (coefficientCLM N c (nu, l)) *
        wave (conj (amplitude N (nu, l))) (-frequency N (nu, l))
          (sigma (null N (nu, l))) (sigma (SelectedWaveFamily.polarization N (nu, l))) x a b =
    ∑ e : Fin 2, (c (nu, e) : ℂ) *
      (wave (sourceAmplitude N nu.1 (unitAmplitude e) 1 l) (sourceFrequency N l)
        (nullCovector (point N nu.1 nu.2)) (gaugedPolarization (point N nu.1 nu.2)) x a b +
      wave (conj (sourceAmplitude N nu.1 (unitAmplitude e) 1 l)) (-sourceFrequency N l)
        (sigma (nullCovector (point N nu.1 nu.2)))
        (sigma (gaugedPolarization (point N nu.1 nu.2))) x a b) := by
  have hc : coefficientCLM N c (nu, l) =
      (c (nu, 0) : ℂ) + Complex.I * (c (nu, 1) : ℂ) := rfl
  have hu0 : unitAmplitude (0 : Fin 2) = 1 := rfl
  have hu1 : unitAmplitude (1 : Fin 2) = Complex.I := by
    norm_num [unitAmplitude]
  rw [Fin.sum_univ_two]
  simp only [hc, amplitude, frequency, null, SelectedWaveFamily.polarization, hu0, hu1]
  simp only [sourceAmplitude_mul N nu.1 Complex.I 1 l]
  exact paired_real_axes (c (nu, 0)) (c (nu, 1)) (sourceAmplitude N nu.1 1 1 l)
    (sourceFrequency N l) (nullCovector (point N nu.1 nu.2))
    (gaugedPolarization (point N nu.1 nu.2)) x a b

/-- The actual selected finite-wave matrix is eta plus exactly the SAME
hPhys variation after the existing REAL coordinate embedding,at every
complex Point and in all four metric slots. No Einstein-family equality,
inverse,frame,derivative or positive-radius hypothesis is used. -/
theorem metric_eq_eta_add_hPhys (N : Nat) (c : SelectedLorentzPrefix.Parameters N)
    (x : Point) (a b : Index) :
    SelectedWaveFamily.metric N (c, x) a b = FixedTangent.metric a b +
      ActualTTGaussianPhysicalPullback.hPhys N
        (ActualFiniteWaveConstraintData.realCoordinates N c) x a b := by
  unfold SelectedWaveFamily.metric
  rw [pairedMetric_expansion]
  apply congrArg (fun z : ℂ => FixedTangent.metric a b + z)
  unfold ActualTTGaussianPhysicalPullback.hPhys
  rw [ActualFiniteWaveConstraintData.amplitude_of_real]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro nu _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  exact coefficient_mode_axes N c nu l x a b

end ProjectiveTwistorEinsteinGerms.ActualTTGaussianSelectedWaveIdentity


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedMovingReadouts

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets
open OrderZeroCurvature HighestSpinor SelectedLorentzPrefix
open GaussianCoordinateResidual ActualConstraintJets ActualGaussianFiniteCKAdapter
open ActualGaussianSelectedNativeJetVariation ActualGaussianSelectedMovingFrameVariation
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- All derivative and curvature slots use the SAME actual origin solder. -/
def tensor (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (k : ℕ) (D : Fin k → Index) : Tensor := fun a b c d =>
  FrameContraction.transform (fun i => movingSolder N VG p (Pi.single i (1 : ℂ)))
    (nativeJet (-(metricFamily N VG p))
      (CoordinateMetricNegation.ordinaryInverse (-(metricFamily N VG p))) k 0)
    (Sum.elim D ![a, b, c, d])

def plusArray (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) (k : ℕ) : Array k := fun u v =>
  readPlus (tensor N VG p k (fun i => (u (.inl i), v i)))
    (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))

def minusArray (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) (k : ℕ) : Array k := fun u v =>
  readMinus (tensor N VG p k (fun i => (v i, u (.inl i))))
    (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))

def plusRecords (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) : SelectedWaveReadouts.Records N :=
  fun k => record (average (plusArray N VG p k.val))

def minusRecords (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) : SelectedWaveReadouts.Records N :=
  fun k => record (average (minusArray N VG p k.val))

private theorem negative_native (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) (k : ℕ)
    (v : CoordinateCovariantJets.Slots k → Index) :
    nativeJet (-(metricFamily N VG p))
        (CoordinateMetricNegation.ordinaryInverse (-(metricFamily N VG p))) k 0 v =
      -nativeJet (metricFamily N VG p) (inverseFamily N VG p) k 0 v := by
  obtain ⟨_hI, _hU, _hC, _hR, _hLC, _hRic, _hSc, _hP, _hW, hN⟩ :=
    CoordinateMetricNegation.ordinary_negation (metricFamily N VG p)
  simpa only [CoordinateMetricNegation.ordinaryInverse, inverseFamily, Pi.neg_apply] using!
    congrFun (congrFun (hN k) 0) v

private theorem analytic_readouts (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hT : ∀ k D a b c d, AnalyticAt ℂ (fun z => tensor N VG z k D a b c d) p) :
    (∀ k u v, AnalyticAt ℂ (fun z => plusArray N VG z k u v) p) ∧
    (∀ k u v, AnalyticAt ℂ (fun z => minusArray N VG z k u v) p) ∧
    AnalyticAt ℂ (plusRecords N VG) p ∧ AnalyticAt ℂ (minusRecords N VG) p := by
  have hP (k : ℕ) (u : HighestSpinor.Slots k → SpinIndex) (v : Fin k → SpinIndex) :
      AnalyticAt ℂ (fun z => plusArray N VG z k u v) p := by
    unfold plusArray readPlus
    apply analyticAt_const.fun_mul
    apply Finset.analyticAt_fun_sum
    intro a _
    apply Finset.analyticAt_fun_sum
    intro b _
    apply Finset.analyticAt_fun_sum
    intro c _
    apply Finset.analyticAt_fun_sum
    intro d _
    exact analyticAt_const.fun_mul (hT k _ _ _ _ _)
  have hM (k : ℕ) (u : HighestSpinor.Slots k → SpinIndex) (v : Fin k → SpinIndex) :
      AnalyticAt ℂ (fun z => minusArray N VG z k u v) p := by
    unfold minusArray readMinus
    apply analyticAt_const.fun_mul
    apply Finset.analyticAt_fun_sum
    intro a _
    apply Finset.analyticAt_fun_sum
    intro b _
    apply Finset.analyticAt_fun_sum
    intro c _
    apply Finset.analyticAt_fun_sum
    intro d _
    exact analyticAt_const.fun_mul (hT k _ _ _ _ _)
  refine ⟨hP, hM, ?_, ?_⟩
  · apply AnalyticAt.pi
    intro k
    apply AnalyticAt.pi
    intro q
    unfold plusRecords record average
    apply analyticAt_const.fun_mul
    apply Finset.analyticAt_fun_sum
    intro _ _
    apply Finset.analyticAt_fun_sum
    intro _ _
    exact hP k.val _ _
  · apply AnalyticAt.pi
    intro k
    apply AnalyticAt.pi
    intro q
    unfold minusRecords record average
    apply analyticAt_const.fun_mul
    apply Finset.analyticAt_fun_sum
    intro _ _
    apply Finset.analyticAt_fun_sum
    intro _ _
    exact hM k.val _ _

/-- The actual REAL restriction,not an isomorphism onto the full complex
amplitude space. Lambda_aux is fixed0 for this real slice. -/
private def realParameterCLM (N : Nat) : SelectedLorentzPrefix.Parameters N →L[ℝ]
    Parameter (ActualFiniteWaveConstraintData.parameterCount N) :=
  (ContinuousLinearMap.pi (fun j => Complex.ofRealCLM.comp
    (ContinuousLinearMap.proj (ActualFiniteWaveConstraintData.modeEquiv N j)))).prod 0

private theorem realParameterCLM_apply (N : Nat) (c : SelectedLorentzPrefix.Parameters N) :
    realParameterCLM N c = (ActualFiniteWaveConstraintData.realCoordinates N c, 0) := rfl

/-- No additional family,analyticity,flatness,frame or convergence witnesses.
The same public moving-frame and geometry results are actually applied. -/
theorem same_selected_readouts_analytic_and_zero (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    (∀ᶠ p in 𝓝 (0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N)),
      (∀ k D a b c d, AnalyticAt ℂ (fun z => tensor N VG z k D a b c d) p) ∧
      (∀ k u v, AnalyticAt ℂ (fun z => plusArray N VG z k u v) p) ∧
      (∀ k u v, AnalyticAt ℂ (fun z => minusArray N VG z k u v) p) ∧
      AnalyticAt ℂ (plusRecords N VG) p ∧ AnalyticAt ℂ (minusRecords N VG) p) ∧
    (∀ k D, tensor N VG 0 k D = 0) ∧
    (∀ k, plusArray N VG 0 k = 0 ∧ minusArray N VG 0 k = 0) ∧
    plusRecords N VG 0 = 0 ∧ minusRecords N VG 0 = 0 ∧
    ∀ᶠ c : SelectedLorentzPrefix.Parameters N in 𝓝 0,
      AnalyticAt ℝ (fun d => plusRecords N VG (ActualFiniteWaveConstraintData.realCoordinates N d, 0)) c ∧
      AnalyticAt ℝ (fun d => minusRecords N VG (ActualFiniteWaveConstraintData.realCoordinates N d, 0)) c := by
  let P := Parameter (ActualFiniteWaveConstraintData.parameterCount N)
  have hMoving := same_selected_moving_frame_variation N rB VC r VG hr hContract
    (0 : ActualFiniteWaveConstraintData.FiniteParameters N)
  have hGeometry := same_selected_geometry_and_native_variation N rB VC r VG hr hContract
    (0 : ActualFiniteWaveConstraintData.FiniteParameters N)
  have hEmbed (p : P) : AnalyticAt ℂ (fun z : P => (z, (0 : Point))) p :=
    analyticAt_id.prod analyticAt_const
  have hBall : ∀ᶠ p : P in 𝓝 0, (p, (0 : Point)) ∈ Metric.ball
      (0 : CoefficientBase P) r :=
    (hEmbed 0).continuousAt.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hNear : ∀ᶠ p : P in 𝓝 0,
      (∀ k D a b c d, AnalyticAt ℂ (fun z => tensor N VG z k D a b c d) p) ∧
      (∀ k u v, AnalyticAt ℂ (fun z => plusArray N VG z k u v) p) ∧
      (∀ k u v, AnalyticAt ℂ (fun z => minusArray N VG z k u v) p) ∧
      AnalyticAt ℂ (plusRecords N VG) p ∧ AnalyticAt ℂ (minusRecords N VG) p := by
    filter_upwards [hMoving.2.2.2.1, hBall] with p hpFrame hpBall
    have hNative (k : ℕ) (v : CoordinateCovariantJets.Slots k → Index) : AnalyticAt ℂ
        (fun z : P => nativeJet (-(metricFamily N VG z))
          (CoordinateMetricNegation.ordinaryInverse (-(metricFamily N VG z))) k 0 v) p := by
      have ha := (hGeometry.1 (p, 0) hpBall).2.2.2 k v
      have hb : AnalyticAt ℂ (fun z : P =>
          nativeJet (metricFamily N VG z) (inverseFamily N VG z) k 0 v) p := by
        simpa only [Function.comp_apply] using!
          ha.comp (f := fun z : P => (z, (0 : Point))) (hEmbed p)
      exact hb.neg.congr (Filter.Eventually.of_forall (fun z => (negative_native N VG z k v).symm))
    have hT (k : ℕ) (D : Fin k → Index) (a b c d : Index) :
        AnalyticAt ℂ (fun z : P => tensor N VG z k D a b c d) p := by
      unfold tensor
      exact FrameContraction.analyticAt_transform
        (fun i j => hpFrame.2.2.1 (Pi.single i (1 : ℂ)) j) (hNative k) (Sum.elim D ![a, b, c, d])
    exact ⟨hT, analytic_readouts N VG p hT⟩
  have hT0 (k : ℕ) (D : Fin k → Index) : tensor N VG 0 k D = 0 := by
    have hz : nativeJet (-(metricFamily N VG 0))
        (CoordinateMetricNegation.ordinaryInverse (-(metricFamily N VG 0))) k 0 = 0 := by
      funext v
      simpa only [zero_smul] using! hMoving.2.2.2.2.1 k v
    funext a b c d
    unfold tensor
    rw [hz]
    exact FrameContraction.transform_zero _ _
  have hP0 (k : ℕ) : plusArray N VG 0 k = 0 := by
    funext u v
    simp only [plusArray, hT0, readPlus, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hM0 (k : ℕ) : minusArray N VG 0 k = 0 := by
    funext u v
    simp only [minusArray, hT0, readMinus, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hPR0 : plusRecords N VG 0 = 0 := by
    funext k q
    simp only [plusRecords, record, average, hP0, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hMR0 : minusRecords N VG 0 = 0 := by
    funext k q
    simp only [minusRecords, record, average, hM0, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  refine ⟨hNear, hT0, (fun k => ⟨hP0 k, hM0 k⟩), hPR0, hMR0, ?_⟩
  have ht : Tendsto (realParameterCLM N) (𝓝 0) (𝓝 (0 : P)) := by
    simpa only [map_zero] using
      ((realParameterCLM N).continuous.continuousAt (x := (0 : SelectedLorentzPrefix.Parameters N))).tendsto
  filter_upwards [ht.eventually hNear] with c hc
  constructor
  · simpa only [Function.comp_apply, realParameterCLM_apply] using!
      (hc.2.2.2.1.restrictScalars (𝕜 := ℝ)).comp
        (f := realParameterCLM N) ((realParameterCLM N).analyticAt c)
  · simpa only [Function.comp_apply, realParameterCLM_apply] using!
      (hc.2.2.2.2.restrictScalars (𝕜 := ℝ)).comp
        (f := realParameterCLM N) ((realParameterCLM N).analyticAt c)

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedMovingReadouts


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedReadoutFirstVariation

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature CoordinateCovariantJets
open NativeJetVariation OrderZeroCurvature HighestSpinor
open ActualGaussianFiniteCKAdapter ActualGaussianSelectedMovingFrameVariation
open ActualTTGaussianPhysicalPullback
open scoped BigOperators Topology Matrix.Norms.Elementwise

private theorem hasDerivAt_pi_components {ι : Type*} [Fintype ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    {f : ℂ → ∀ i, E i} {f' : ∀ i, E i} {x : ℂ} :
    HasDerivAt f f' x ↔ ∀ i, HasDerivAt (fun z => f z i) (f' i) x :=
  hasFDerivAtFilter_pi'

/-- Actual ordered partial jets of the actual physical metricSecond of
the SAME hPhys variation. The variation is never inverted. -/
def linearTensor (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (k : ℕ) (D : Fin k → Index) : Tensor := fun a b c d =>
  partialJet (fun x v => linear (metricSecond (hPhys N w) x)
    (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3)))
    k 0 (Sum.elim D ![a, b, c, d])

def linearPlusArray (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (k : ℕ) : Array k := fun u v =>
  readPlus (linearTensor N w k (fun i => (u (.inl i), v i)))
    (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))

def linearMinusArray (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N)
    (k : ℕ) : Array k := fun u v =>
  readMinus (linearTensor N w k (fun i => (v i, u (.inl i))))
    (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))

def LPlus (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    SelectedWaveReadouts.Records N :=
  fun k => record (average (linearPlusArray N w k.val))

def LMinus (N : Nat) (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    SelectedWaveReadouts.Records N :=
  fun k => record (average (linearMinusArray N w k.val))

/-- The existing SelectedWaveReadouts average lemma is REAL-parameter.
This is its identical finite proof for the required COMPLEX parameter;
no scalar restriction or conjugation is introduced into the derivative. -/
private theorem hasDerivAt_average_complex {k : ℕ} (A : ℂ → Array k) (B : Array k)
    (h : ∀ u v, HasDerivAt (fun s : ℂ => A s u v) (B u v) 0)
    (u : HighestSpinor.Slots k → SpinIndex) (v : Fin k → SpinIndex) :
    HasDerivAt (fun s : ℂ => average (A s) u v) (average B u v) 0 := by
  unfold average
  exact (HasDerivAt.fun_sum (fun _ _ =>
    HasDerivAt.fun_sum (fun _ _ => h _ _))).const_mul _

/-- SAME selected actual moving readouts. Only the SAME contract,positive
original radius and arbitrary complex direction w are inputs. Lambda_aux
is fixed0 along this amplitude curve. No synthesis/Jacobian claim. -/
theorem same_selected_readout_first_variation (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG)
    (w : ActualFiniteWaveConstraintData.FiniteParameters N) :
    HasDerivAt (fun s : ℂ => ActualGaussianSelectedMovingReadouts.plusRecords N VG (s • w, 0))
      (LPlus N w) 0 ∧
    HasDerivAt (fun s : ℂ => ActualGaussianSelectedMovingReadouts.minusRecords N VG (s • w, 0))
      (LMinus N w) 0 := by
  have hMoving := same_selected_moving_frame_variation N rB VC r VG hr hContract w
  have hTensor (k : ℕ) (D : Fin k → Index) (a b c d : Index) :
      HasDerivAt (fun s : ℂ =>
        ActualGaussianSelectedMovingReadouts.tensor N VG (s • w, 0) k D a b c d)
        (linearTensor N w k D a b c d) 0 := by
    simpa only [ActualGaussianSelectedMovingReadouts.tensor, linearTensor] using!
      hMoving.2.2.2.2.2 k (Sum.elim D ![a, b, c, d])
  have hPlus (k : ℕ) (u : HighestSpinor.Slots k → SpinIndex) (v : Fin k → SpinIndex) :
      HasDerivAt (fun s : ℂ =>
        ActualGaussianSelectedMovingReadouts.plusArray N VG (s • w, 0) k u v)
        (linearPlusArray N w k u v) 0 := by
    simpa only [ActualGaussianSelectedMovingReadouts.plusArray, linearPlusArray] using!
      WaveMetricGeometry.hasDerivAt_readPlus
        (fun s : ℂ => ActualGaussianSelectedMovingReadouts.tensor N VG (s • w, 0) k
          (fun i => (u (.inl i), v i)))
        (linearTensor N w k (fun i => (u (.inl i), v i)))
        (hTensor k (fun i => (u (.inl i), v i)))
        (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))
  have hMinus (k : ℕ) (u : HighestSpinor.Slots k → SpinIndex) (v : Fin k → SpinIndex) :
      HasDerivAt (fun s : ℂ =>
        ActualGaussianSelectedMovingReadouts.minusArray N VG (s • w, 0) k u v)
        (linearMinusArray N w k u v) 0 := by
    simpa only [ActualGaussianSelectedMovingReadouts.minusArray, linearMinusArray] using!
      WaveMetricGeometry.hasDerivAt_readMinus
        (fun s : ℂ => ActualGaussianSelectedMovingReadouts.tensor N VG (s • w, 0) k
          (fun i => (v i, u (.inl i))))
        (linearTensor N w k (fun i => (v i, u (.inl i))))
        (hTensor k (fun i => (v i, u (.inl i))))
        (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))
  constructor
  · apply hasDerivAt_pi_components.mpr
    intro k
    apply hasDerivAt_pi_components.mpr
    intro q
    simpa only [ActualGaussianSelectedMovingReadouts.plusRecords, LPlus, record] using!
      hasDerivAt_average_complex
        (fun s : ℂ => ActualGaussianSelectedMovingReadouts.plusArray N VG (s • w, 0) k.val)
        (linearPlusArray N w k.val) (hPlus k.val)
        (canonical q.1) (Spinor.canonicalSlots q.2)
  · apply hasDerivAt_pi_components.mpr
    intro k
    apply hasDerivAt_pi_components.mpr
    intro q
    simpa only [ActualGaussianSelectedMovingReadouts.minusRecords, LMinus, record] using!
      hasDerivAt_average_complex
        (fun s : ℂ => ActualGaussianSelectedMovingReadouts.minusArray N VG (s • w, 0) k.val)
        (linearMinusArray N w k.val) (hMinus k.val)
        (canonical q.1) (Spinor.canonicalSlots q.2)

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedReadoutFirstVariation


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedOriginSpinMark

open FixedTangent PlaneWaves MetricFrameOperations IndefiniteMetricFrame
open ActualGaussianFiniteCKAdapter ActualGaussianSelectedNativeJetVariation
open ActualGaussianSelectedMovingFrameVariation ActualTTGaussianFrameEquiv
open FullSpinGroup FullSpinSolder
open scoped Topology TensorProduct

/-- Total computed components, using the original ordered S and S' factors.
Their fixed bases are Pi.single 0 1 and Pi.single 1 1 in each Spinor space. -/
def spinSolder (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (g : FullSpinGroup.Spin) (t : FullSpinSolder.TensorSpace) : Point :=
  movingSolder N VG p (FullSpinGroup.vectorAction g (FullSpinSolder.tensorEquiv t))

/-- Computed equivalence on its actual local Gram domain. The proof arguments
are supplied INTERNALLY by the final same-contract theorem below. -/
def originSpinEquiv (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a)
    (g : FullSpinGroup.Spin) : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point :=
  (FullSpinSolder.frameEquiv (originGram N VG p) hD hSym g).trans
    ActualTTGaussianFrameEquiv.TEquiv.symm.toLinearEquiv

/-- Retain BOTH the actual full-spin label and its computed tangent solder.
The vector endpoint alone cannot retain the nontrivial central element. -/
def markedFrame (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a)
    (g : FullSpinGroup.Spin) :
    FullSpinGroup.Spin × (FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point) :=
  (g, originSpinEquiv N VG p hD hSym g)

private theorem originSpinEquiv_solder (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a)
    (g : FullSpinGroup.Spin) (t : FullSpinSolder.TensorSpace) :
    originSpinEquiv N VG p hD hSym g t = spinSolder N VG p g t := by
  change S (FullSpinSolder.frameEquiv (originGram N VG p) hD hSym g t) =
    S (MetricSolder.solder (originGram N VG p)
      (FullSpinGroup.vectorAction g (FullSpinSolder.tensorEquiv t)))
  apply congrArg S
  change MetricFrameBasis.frameEquiv (originGram N VG p) hD hSym
    (FullSpinGroup.vectorAction g (FullSpinSolder.tensorEquiv t)) = _
  exact MetricSolder.frameEquiv_apply (originGram N VG p) hD hSym _

private theorem flat_spin_apply (g : FullSpinGroup.Spin) (t : FullSpinSolder.TensorSpace) :
    FullSpinSolder.frameEquiv FixedTangent.metric admissible_metric
      FixedTangent.metric_symmetric g t =
      FullSpinGroup.vectorAction g (FullSpinSolder.tensorEquiv t) := by
  change MetricFrameBasis.frameEquiv FixedTangent.metric admissible_metric
    FixedTangent.metric_symmetric
    (FullSpinGroup.vectorAction g (FullSpinSolder.tensorEquiv t)) = _
  simp only [MetricSolder.frameEquiv_metric, LinearEquiv.refl_apply]

private theorem flat_spin_pair (g : FullSpinGroup.Spin) (t s : FullSpinSolder.TensorSpace) :
    pair FixedTangent.metric
      (FullSpinGroup.vectorAction g (FullSpinSolder.tensorEquiv t))
      (FullSpinGroup.vectorAction g (FullSpinSolder.tensorEquiv s)) =
      pair FixedTangent.metric (FullSpinSolder.tensorEquiv t) (FullSpinSolder.tensorEquiv s) := by
  simpa only [flat_spin_apply] using
    FullSpinSolder.frameEquiv_pair FixedTangent.metric admissible_metric
      FixedTangent.metric_symmetric g t s

private theorem originSpinEquiv_fiber (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a)
    (g : FullSpinGroup.Spin) :
    originSpinEquiv N VG p hD hSym g = originSpinEquiv N VG p hD hSym 1 ↔
      g = 1 ∨ g = FullSpinGroup.central := by
  constructor
  · intro he
    apply (FullSpinSolder.frameEquiv_fiber (originGram N VG p) hD hSym g).mp
    apply LinearEquiv.ext
    intro t
    apply ActualTTGaussianFrameEquiv.TEquiv.symm.injective
    have hv := congrArg (fun e : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point => e t) he
    change ActualTTGaussianFrameEquiv.TEquiv.symm
      (FullSpinSolder.frameEquiv (originGram N VG p) hD hSym g t) =
      ActualTTGaussianFrameEquiv.TEquiv.symm
        (FullSpinSolder.frameEquiv (originGram N VG p) hD hSym 1 t) at hv
    exact hv
  · intro he
    have hf := (FullSpinSolder.frameEquiv_fiber (originGram N VG p) hD hSym g).mpr he
    exact congrArg (fun e : FullSpinSolder.TensorSpace ≃ₗ[ℂ] Point =>
      e.trans ActualTTGaussianFrameEquiv.TEquiv.symm.toLinearEquiv) hf

/-- Same selected negative metric and original norms. No frame/admissibility/
symmetry/analyticity/lift witness is a final premise. The existing computed
moving solder supplies its local domain. Spin labels are retained explicitly;
central and identity have the same vector frame but distinct marked data.
No reality, general orthogonal-frame lift, radial frame or metric dilation. -/
theorem same_selected_origin_full_spin_mark (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    originGram N VG 0 = FixedTangent.metric ∧
    (∀ (g : FullSpinGroup.Spin) (t : FullSpinSolder.TensorSpace),
      spinSolder N VG 0 g t =
        S (FullSpinGroup.vectorAction g (FullSpinSolder.tensorEquiv t))) ∧
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ r ∧
      ∀ p ∈ Metric.ball (0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) rho,
      ∃ hD : Admissible (originGram N VG p),
      ∃ hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a,
        (∀ g : FullSpinGroup.Spin, (markedFrame N VG p hD hSym g).1 = g) ∧
        (∀ (g : FullSpinGroup.Spin) (t : FullSpinSolder.TensorSpace),
          (markedFrame N VG p hD hSym g).2 t = spinSolder N VG p g t) ∧
        (∀ (g : FullSpinGroup.Spin) (u v : FullSpinGroup.Spinor),
          (markedFrame N VG p hD hSym g).2 (u ⊗ₜ[ℂ] v) =
            movingSolder N VG p (spinCovector
              (FullSpinGroup.spinorAction g.1 u) (FullSpinGroup.spinorAction g.2 v))) ∧
        (∀ (g : FullSpinGroup.Spin) (t s : FullSpinSolder.TensorSpace),
          pair (-(metricFamily N VG p (0 : Point)))
            ((markedFrame N VG p hD hSym g).2 t) ((markedFrame N VG p hD hSym g).2 s) =
              pair FixedTangent.metric (FullSpinSolder.tensorEquiv t) (FullSpinSolder.tensorEquiv s)) ∧
        (∀ (g : FullSpinGroup.Spin) (t : FullSpinSolder.TensorSpace) (a : Index),
          AnalyticAt ℂ (fun z => spinSolder N VG z g t a) p) ∧
        (∀ g : FullSpinGroup.Spin,
          (markedFrame N VG p hD hSym g).2 = (markedFrame N VG p hD hSym 1).2 ↔
            g = 1 ∨ g = FullSpinGroup.central) ∧
        (markedFrame N VG p hD hSym FullSpinGroup.central).2 =
          (markedFrame N VG p hD hSym 1).2 ∧
        markedFrame N VG p hD hSym FullSpinGroup.central ≠ markedFrame N VG p hD hSym 1 := by
  obtain ⟨hGram0, hL0, _hGramAn, hNear, _hBack, _hVariation⟩ :=
    same_selected_moving_frame_variation N rB VC r VG hr hContract
      (0 : ActualFiniteWaveConstraintData.FiniteParameters N)
  refine ⟨hGram0, ?_, ?_⟩
  · intro g t
    exact hL0 (FullSpinGroup.vectorAction g (FullSpinSolder.tensorEquiv t))
  · rcases Metric.mem_nhds_iff.mp hNear with ⟨epsilon, hepsilon, hball⟩
    refine ⟨min epsilon r, lt_min hepsilon hr, min_le_right _ _, ?_⟩
    intro p hp
    have hpepsilon : p ∈ Metric.ball (0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) epsilon :=
      lt_of_lt_of_le hp (min_le_left epsilon r)
    rcases hball hpepsilon with ⟨hD, hSym, hAn, hIso⟩
    refine ⟨hD, hSym, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g; rfl
    · intro g t
      exact originSpinEquiv_solder N VG p hD hSym g t
    · intro g u v
      change S (FullSpinSolder.frameEquiv (originGram N VG p) hD hSym g (u ⊗ₜ[ℂ] v)) =
        S (MetricSolder.solder (originGram N VG p) (spinCovector
          (FullSpinGroup.spinorAction g.1 u) (FullSpinGroup.spinorAction g.2 v)))
      rw [FullSpinSolder.frameEquiv_tmul]
    · intro g t s
      change pair (-(metricFamily N VG p (0 : Point)))
        (originSpinEquiv N VG p hD hSym g t) (originSpinEquiv N VG p hD hSym g s) = _
      rw [originSpinEquiv_solder, originSpinEquiv_solder]
      exact (hIso (FullSpinGroup.vectorAction g (FullSpinSolder.tensorEquiv t))
        (FullSpinGroup.vectorAction g (FullSpinSolder.tensorEquiv s))).trans (flat_spin_pair g t s)
    · intro g t a
      exact hAn (FullSpinGroup.vectorAction g (FullSpinSolder.tensorEquiv t)) a
    · intro g
      exact originSpinEquiv_fiber N VG p hD hSym g
    · exact (originSpinEquiv_fiber N VG p hD hSym FullSpinGroup.central).mpr (Or.inr rfl)
    · intro he
      have hlabels := congrArg Prod.fst he
      change FullSpinGroup.central = 1 at hlabels
      exact FullSpinGroup.central_ne_one hlabels

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedOriginSpinMark


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSelectedSeedReflection

open FixedTangent PlaneWaves PhysicalFrame PhysicalTT RealTT LorentzWavePair ComplexConjugate
open NormalizedRealWaves CKConstraintNormal GaussianCoordinateResidual ActualTTConstraintSeed
open ActualFiniteWaveConstraintData
open scoped BigOperators Matrix.Norms.Elementwise

/-- Componentwise Gaussian/finite-parameter conjugation. This is not physical
spin-index sigma and not a complex-linear coordinate transformation. -/
def coordinateConjugate {ι : Type*} (x : ι → ℂ) : ι → ℂ := fun a => conj (x a)

/-- Involution and the ORIGINAL finite-Pi sup norm, including an empty index. -/
theorem coordinateConjugate_involutive_and_norm {ι : Type*} [Fintype ι] :
    Function.Involutive (coordinateConjugate (ι := ι)) ∧
      ∀ x : ι → ℂ, ‖coordinateConjugate x‖ = ‖x‖ := by
  constructor
  · intro x
    funext a
    simp only [coordinateConjugate, starRingEnd_self_apply]
  · intro x
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
      intro a
      simpa only [coordinateConjugate, Complex.norm_conj] using norm_le_pi_norm x a
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (coordinateConjugate x))).mpr
      intro a
      have h := norm_le_pi_norm (coordinateConjugate x) a
      simpa only [coordinateConjugate, Complex.norm_conj] using h

private theorem seedPoint_apply (x : Point) (a : Index) :
    seedPointCLM x a = ∑ i : SpatialIndex, frame i.succ a * x (chartIndex i.succ) := by
  simp [seedPointCLM, physicalSpatialCLM, gaussianSpatialCLM, smul_eq_mul]

/-- The ACTUAL seed chart intertwines Gaussian componentwise conjugation
with physical Hermitian/Lorentz sigma on every complex Point. -/
theorem seedPoint_conjugate (x : Point) :
    seedPointCLM (coordinateConjugate x) = sigma (seedPointCLM x) := by
  funext a
  change seedPointCLM (coordinateConjugate x) a = conj (seedPointCLM x a.swap)
  rw [seedPoint_apply, seedPoint_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hf : conj (frame i.succ a.swap) = frame i.succ a :=
    congrFun (frame_sigma i.succ) a
  simp only [coordinateConjugate, map_mul, hf]

private theorem frameWave_reflection (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i j : Fin 4) :
    frameWave (conj amplitude) (-τ) (sigma k) (sigma p) (sigma x) i j =
      conj (frameWave amplitude τ k p x i j) := by
  have he : Complex.I * ((-τ : ℝ) : ℂ) * conj (phase k x) =
      conj (Complex.I * (τ : ℂ) * phase k x) := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  simp only [frameWave_eq, physicalCovector_sigma, phase_sigma_sigma]
  rw [he, Complex.exp_conj]
  simp only [map_mul]

private theorem pairedFrameWave_reflection (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i j : Fin 4) :
    pairedFrameWave amplitude τ k p (sigma x) i j =
      conj (pairedFrameWave amplitude τ k p x i j) := by
  have h1 := frameWave_reflection amplitude τ k p x i j
  have h2 : frameWave amplitude τ k p (sigma x) i j =
      conj (frameWave (conj amplitude) (-τ) (sigma k) (sigma p) x i j) := by
    simpa only [starRingEnd_self_apply, neg_neg, sigma_sigma] using
      frameWave_reflection (conj amplitude) (-τ) (sigma k) (sigma p) x i j
  change frameWave amplitude τ k p (sigma x) i j +
      frameWave (conj amplitude) (-τ) (sigma k) (sigma p) (sigma x) i j =
    conj (frameWave amplitude τ k p x i j +
      frameWave (conj amplitude) (-τ) (sigma k) (sigma p) x i j)
  rw [h1, h2, map_add]
  exact add_comm _ _

private theorem frameSum_reflection {ι : Type*} [Fintype ι]
    (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : Covector) (x : Point) (i j : Fin 4) :
    frameSum amplitude τ k p (sigma x) i j = conj (frameSum amplitude τ k p x i j) := by
  simp only [frameSum, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  exact pairedFrameWave_reflection (amplitude l) (τ l) k p x i j

private theorem A_reflection (N : Nat) (nu : ActualTTConstraintSeed.Mode N)
    (x : Point) (i j : SpatialIndex) :
    ActualTTConstraintSeed.A N nu (coordinateConjugate x) i j =
      conj (ActualTTConstraintSeed.A N nu x i j) := by
  simp only [ActualTTConstraintSeed.A, physicalA, seedPoint_conjugate,
    frameSum_reflection, map_neg]

private theorem B_reflection (N : Nat) (nu : ActualTTConstraintSeed.Mode N)
    (x : Point) (i j : SpatialIndex) :
    ActualTTConstraintSeed.B N nu (coordinateConjugate x) i j =
      conj (ActualTTConstraintSeed.B N nu x i j) := by
  simp only [ActualTTConstraintSeed.B, physicalB, seedPoint_conjugate,
    frameSum_reflection, map_neg]

/-- Explicit componentwise conjugation, never Matrix.star/adjoint. -/
private def conjugateMatrix (M : SpatialMatrix) : SpatialMatrix := fun i j => conj (M i j)

private theorem conjugateMatrix_eq (M : SpatialMatrix) :
    conjugateMatrix M = M.conjTranspose.transpose := by
  ext i j
  rfl

/-- Both transposes cancel: this is the ordinary total nonsingular inverse,
also when the determinant vanishes. No invertibility witness is assumed. -/
private theorem conjugateMatrix_inverse (M : SpatialMatrix) :
    conjugateMatrix (M⁻¹) = (conjugateMatrix M)⁻¹ := by
  rw [conjugateMatrix_eq, conjugateMatrix_eq,
    Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv]

private theorem amplitude_reflection (N : Nat) (c : FiniteParameters N)
    (nu : ActualTTConstraintSeed.Mode N) :
    amplitudeIsometry N (coordinateConjugate c) nu = conj (amplitudeIsometry N c nu) := by
  change conj (c ((modeEquiv N).symm nu)) = conj (c ((modeEquiv N).symm nu))
  rfl

private theorem one_entry_conj (i j : SpatialIndex) :
    conj ((1 : SpatialMatrix) i j) = (1 : SpatialMatrix) i j := by
  simp [Matrix.one_apply]

private theorem Mbar_reflection (N : Nat) (c : FiniteParameters N) (x : Point) :
    Mbar N (coordinateConjugate c) (coordinateConjugate x) = conjugateMatrix (Mbar N c x) := by
  ext i j
  change (1 : SpatialMatrix) i j +
      (∑ nu : ActualTTConstraintSeed.Mode N,
        amplitudeIsometry N (coordinateConjugate c) nu *
          ActualTTConstraintSeed.A N nu (coordinateConjugate x) i j) =
    conj ((1 : SpatialMatrix) i j +
      (∑ nu : ActualTTConstraintSeed.Mode N,
        amplitudeIsometry N c nu * ActualTTConstraintSeed.A N nu x i j))
  simp only [map_add, map_sum, map_mul, one_entry_conj]
  congr 1
  apply Finset.sum_congr rfl
  intro nu _
  rw [amplitude_reflection, A_reflection]

private theorem rawS_reflection (N : Nat) (c : FiniteParameters N) (x : Point) :
    rawS N (coordinateConjugate c) (coordinateConjugate x) = conjugateMatrix (rawS N c x) := by
  ext i j
  change (∑ nu : ActualTTConstraintSeed.Mode N,
      amplitudeIsometry N (coordinateConjugate c) nu *
        ActualTTConstraintSeed.B N nu (coordinateConjugate x) i j) =
    conj (∑ nu : ActualTTConstraintSeed.Mode N,
      amplitudeIsometry N c nu * ActualTTConstraintSeed.B N nu x i j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro nu _
  rw [amplitude_reflection, B_reflection, map_mul]

private theorem Sigma_reflection (N : Nat) (c : FiniteParameters N) (x : Point) :
    selectedSigma N (coordinateConjugate c) (coordinateConjugate x) =
      conjugateMatrix (selectedSigma N c x) := by
  have hm := Mbar_reflection N c x
  have hs := rawS_reflection N c x
  have hi : (Mbar N (coordinateConjugate c) (coordinateConjugate x))⁻¹ =
      conjugateMatrix ((Mbar N c x)⁻¹) := by
    calc
      _ = (conjugateMatrix (Mbar N c x))⁻¹ :=
        congrArg (fun M : SpatialMatrix => M⁻¹) hm
      _ = _ := (conjugateMatrix_inverse (Mbar N c x)).symm
  have ht : ActualTTConstraintSeed.inverseTrace N
      (amplitudeIsometry N (coordinateConjugate c)) (coordinateConjugate x) =
      conj (ActualTTConstraintSeed.inverseTrace N (amplitudeIsometry N c) x) := by
    change (∑ i : SpatialIndex, ∑ j : SpatialIndex,
        (Mbar N (coordinateConjugate c) (coordinateConjugate x))⁻¹ i j *
          rawS N (coordinateConjugate c) (coordinateConjugate x) i j) =
      conj (∑ i : SpatialIndex, ∑ j : SpatialIndex, (Mbar N c x)⁻¹ i j * rawS N c x i j)
    rw [hi, hs]
    simp only [conjugateMatrix, map_sum, map_mul]
  ext i j
  change rawS N (coordinateConjugate c) (coordinateConjugate x) i j -
      Mbar N (coordinateConjugate c) (coordinateConjugate x) i j *
        ActualTTConstraintSeed.inverseTrace N
          (amplitudeIsometry N (coordinateConjugate c)) (coordinateConjugate x) / 3 =
    conj (rawS N c x i j - Mbar N c x i j *
      ActualTTConstraintSeed.inverseTrace N (amplitudeIsometry N c) x / 3)
  rw [hs, hm, ht]
  simp [conjugateMatrix, map_ofNat]

/-- Same literal selected Mbar/rawS/Sigma at EVERY complex point and
finite amplitude. No seed/unit/solution/reality/derivative witness is an input.
The inverse is the original total ordinary matrix inverse; no claim of
holomorphy at singular points or nonlinear VC/VG reality is made. -/
theorem literal_selected_seed_reflection (N : Nat) (c : FiniteParameters N) (x : Point) :
    Mbar N (coordinateConjugate c) (coordinateConjugate x) =
      (fun i j => conj (Mbar N c x i j)) ∧
    rawS N (coordinateConjugate c) (coordinateConjugate x) =
      (fun i j => conj (rawS N c x i j)) ∧
    selectedSigma N (coordinateConjugate c) (coordinateConjugate x) =
      (fun i j => conj (selectedSigma N c x i j)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := Mbar_reflection N c x
    unfold conjugateMatrix at h
    exact h
  · have h := rawS_reflection N c x
    unfold conjugateMatrix at h
    exact h
  · have h := Sigma_reflection N c x
    unfold conjugateMatrix at h
    exact h

end ProjectiveTwistorEinsteinGerms.ActualSelectedSeedReflection


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualPhysicalLinearReadoutSynthesis

open FixedTangent PlaneWaves TimeGauge LorentzWavePair ComplexConjugate
open CoordinateFields CoordinateCurvature CoordinateCovariantJets NativeJetVariation
open SelectedCoherentBasis SelectedLorentzPrefix SelectedWaveFamily SelectedWaveAxes
open HighestSpinor FiniteWaveGeometry
open ActualTTGaussianPhysicalPullback ActualTTGaussianSelectedWaveIdentity
open ActualGaussianSelectedReadoutFirstVariation
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private def weightedAmplitude (N : Nat) (c : SelectedLorentzPrefix.Parameters N) : Modes N → ℂ :=
  fun m => coefficientCLM N c m * amplitude N m

private def kap (N : Nat) (m : Modes N) : SpinIndex → ℂ := kappa (point N m.1.1 m.1.2)
private def lam (N : Nat) (m : Modes N) : SpinIndex → ℂ := lambda (point N m.1.1 m.1.2)
private def mu (N : Nat) (m : Modes N) : SpinIndex → ℂ := gaugedMu (point N m.1.1 m.1.2)

private def K (N : Nat) : Modes N ⊕ Modes N → Covector :=
  MixedWaveWeyl.mixedK (kap N) (lam N)
    (fun m a => conj (kap N m a)) (fun m a => conj (lam N m a))
private def P (N : Nat) : Modes N ⊕ Modes N → Covector :=
  MixedWaveWeyl.mixedP (kap N) (mu N)
    (fun m a => conj (kap N m a)) (fun m a => conj (mu N m a))

private def gLine (N : Nat) (c : SelectedLorentzPrefix.Parameters N) (s : ℂ) : MetricField :=
  PairedNativeJets.complexMetricField (weightedAmplitude N c) (frequency N) (kap N) (lam N) (mu N) s
private def iLine (N : Nat) (c : SelectedLorentzPrefix.Parameters N) (s : ℂ) : MetricField :=
  PairedNativeJets.complexInverseField (weightedAmplitude N c) (frequency N) (kap N) (lam N) (mu N) s

private def computedSecond (N : Nat) (c : SelectedLorentzPrefix.Parameters N) (x : Point) : Second :=
  FiniteWaveGeometry.second (pairedParameters (weightedAmplitude N c)) (pairedFrequency (frequency N))
    (K N) (P N) (fun _ => 1) x

private theorem coefficient_real_smul (N : Nat) (c : SelectedLorentzPrefix.Parameters N)
    (t : ℝ) (m : Modes N) :
    coefficientCLM N (t • c) m = (t : ℂ) * coefficientCLM N c m := by
  simpa only [Pi.smul_apply, Complex.real_smul] using!
    congrFun ((coefficientCLM N).map_smul t c) m

/-- Whole metric-field equality ONLY on the REAL parameter curve;the
independent complex extension never conjugates its scalar parameter. -/
private theorem real_metric_eq (N : Nat) (c : SelectedLorentzPrefix.Parameters N) (t : ℝ) :
    gLine N c (t : ℂ) = fun x => SelectedWaveFamily.metric N (t • c, x) := by
  funext x a b
  unfold gLine
  rw [PairedNativeJets.complexMetricField_ofReal]
  unfold NormalizedRealWaves.pairedMetricField SelectedWaveFamily.metric
  rw [pairedMetric_expansion, pairedMetric_expansion]
  apply congrArg (fun z : ℂ => FixedTangent.metric a b + z)
  apply Finset.sum_congr rfl
  intro m _
  simp only [weightedAmplitude, kap, lam, mu, SelectedWaveFamily.null,
    SelectedWaveFamily.polarization, nullCovector, ← gaugedPolarization_spin,
    coefficient_real_smul, Complex.conj_ofReal, map_mul, wave_mul_amplitude]
  ring

private theorem real_inverse_eq (N : Nat) (c : SelectedLorentzPrefix.Parameters N) (t : ℝ) :
    iLine N c (t : ℂ) = fun x => SelectedWaveFamily.inverse N (t • c, x) := by
  funext x
  change (gLine N c (t : ℂ) x)⁻¹ = (SelectedWaveFamily.metric N (t • c, x))⁻¹
  exact congrArg (fun A : Matrix Index Index ℂ => A⁻¹) (congrFun (real_metric_eq N c t) x)

/-- The SAME actual second derivative,not a free Hessian proxy. -/
private theorem computedSecond_eq (N : Nat) (c : SelectedLorentzPrefix.Parameters N) (x : Point) :
    computedSecond N c x =
      metricSecond (hPhys N (ActualFiniteWaveConstraintData.realCoordinates N c)) x := by
  have hField : gLine N c 1 = fun y a b => FixedTangent.metric a b +
      hPhys N (ActualFiniteWaveConstraintData.realCoordinates N c) y a b := by
    funext y a b
    have hg : gLine N c 1 y a b = SelectedWaveFamily.metric N (c, y) a b := by
      simpa only [one_smul] using!
        congrFun (congrFun (congrFun (real_metric_eq N c 1) y) a) b
    exact hg.trans (metric_eq_eta_add_hPhys N c y a b)
  have hSecond : metricSecond (gLine N c 1) x = computedSecond N c x := by
    funext i j a b
    change metricSecond (metricField (pairedParameters (weightedAmplitude N c))
      (pairedFrequency (frequency N)) (K N) (P N) (parameterLine (fun _ => 1) 1)) x i j a b = _
    rw [FiniteWaveGeometry.metricSecond_eq]
    have hp : parameterLine (fun _ : Modes N ⊕ Modes N => (1 : ℂ)) 1 =
        (fun _ => (1 : ℂ)) := by
      funext m
      exact one_mul (1 : ℂ)
    rw [hp]
    rfl
  rw [← hSecond, hField]
  funext i j a b
  simp only [metricSecond, metricFirst, coordPartial, deriv_const_add]

private theorem weyl_hd (N : Nat) (c : SelectedLorentzPrefix.Parameters N)
    (x : Point) (a b d e : Index) :
    HasDerivAt (fun s : ℂ => WaveMetricGeometry.weyl (gLine N c s) (iLine N c s) x a b d e)
      (linear (metricSecond (hPhys N (ActualFiniteWaveConstraintData.realCoordinates N c)) x) a b d e) 0 := by
  have h := MixedWaveWeyl.mixed_hasDerivAt_weyl
    (pairedParameters (weightedAmplitude N c)) (pairedFrequency (frequency N))
    (kap N) (lam N) (mu N)
    (fun m a => conj (kap N m a)) (fun m a => conj (lam N m a))
    (fun m a => conj (mu N m a)) (fun _ => 1) x a b d e
  apply h.congr_deriv
  change linear (computedSecond N c x) a b d e = _
  rw [computedSecond_eq]

private theorem moving_jet_hd (N : Nat) (c : SelectedLorentzPrefix.Parameters N)
    (k : ℕ) (v : CoordinateCovariantJets.Slots k → Index) :
    HasDerivAt (fun s : ℂ => MovingPairedFrameJets.complexJet
      (weightedAmplitude N c) (frequency N) (kap N) (lam N) (mu N) (s, 0) k v)
      (partialJet (fun x a => linear
        (metricSecond (hPhys N (ActualFiniteWaveConstraintData.realCoordinates N c)) x)
        (a (.inr 0)) (a (.inr 1)) (a (.inr 2)) (a (.inr 3))) k 0 v) 0 := by
  have hW : (fun x a => deriv (fun s : ℂ => weylField (gLine N c s) (iLine N c s) x a) 0) =
      (fun x a => linear (metricSecond (hPhys N (ActualFiniteWaveConstraintData.realCoordinates N c)) x)
        (a (.inr 0)) (a (.inr 1)) (a (.inr 2)) (a (.inr 3))) := by
    funext x a
    exact (weyl_hd N c x (a (.inr 0)) (a (.inr 1)) (a (.inr 2)) (a (.inr 3))).deriv
  have hn : deriv (fun s : ℂ => nativeJet (gLine N c s) (iLine N c s) k 0 v) 0 =
      partialJet (fun x a => linear
        (metricSecond (hPhys N (ActualFiniteWaveConstraintData.realCoordinates N c)) x)
        (a (.inr 0)) (a (.inr 1)) (a (.inr 2)) (a (.inr 3))) k 0 v := by
    have h := FiniteNativeVariation.deriv_nativeJet_line_zero
      (pairedParameters (weightedAmplitude N c)) (pairedFrequency (frequency N))
      (K N) (P N) (fun _ => 1) k 0 v
    change deriv (fun s : ℂ => nativeJet (gLine N c s) (iLine N c s) k 0 v) 0 =
      partialJet (fun x a => deriv (fun s : ℂ => weylField (gLine N c s) (iLine N c s) x a) 0)
        k 0 v at h
    rw [hW] at h
    exact h
  exact (MovingPairedFrameJets.hasDerivAt_complexJet
    (weightedAmplitude N c) (frequency N) (kap N) (lam N) (mu N) k 0 v).congr_deriv hn

private theorem real_moving_jet_eq (N : Nat) (c : SelectedLorentzPrefix.Parameters N)
    (t : ℝ) (k : ℕ) (v : CoordinateCovariantJets.Slots k → Index) :
    MovingPairedFrameJets.complexJet (weightedAmplitude N c) (frequency N)
      (kap N) (lam N) (mu N) ((t : ℂ), 0) k v =
      SelectedWaveFamily.movingJet N (t • c, 0) k v := by
  unfold MovingPairedFrameJets.complexJet MovingPairedFrameJets.columns PairedAnalyticFrame.metric
  change FrameContraction.transform (fun a => MetricSolder.solder (gLine N c (t : ℂ) 0)
    (Pi.single a 1)) (nativeJet (gLine N c (t : ℂ)) (iLine N c (t : ℂ)) k 0) v = _
  rw [real_metric_eq, real_inverse_eq]
  rfl

private def complexTensor (N : Nat) (c : SelectedLorentzPrefix.Parameters N)
    (s : ℂ) (k : ℕ) (D : Fin k → Index) : OrderZeroCurvature.Tensor := fun a b d e =>
  MovingPairedFrameJets.complexJet (weightedAmplitude N c) (frequency N)
    (kap N) (lam N) (mu N) (s, 0) k (Sum.elim D ![a, b, d, e])

private theorem real_tensor_eq (N : Nat) (c : SelectedLorentzPrefix.Parameters N)
    (t : ℝ) (k : ℕ) (D : Fin k → Index) :
    SelectedWaveReadouts.tensor N (t • c) k D = complexTensor N c (t : ℂ) k D := by
  funext a b d e
  exact (real_moving_jet_eq N c t k (Sum.elim D ![a, b, d, e])).symm

private theorem literal_arrays_hd (N : Nat) (c : SelectedLorentzPrefix.Parameters N)
    (k : ℕ) (u : HighestSpinor.Slots k → SpinIndex) (v : Fin k → SpinIndex) :
    HasDerivAt (fun t : ℝ => SelectedWaveReadouts.plusArray N (t • c) k u v)
      (linearPlusArray N (ActualFiniteWaveConstraintData.realCoordinates N c) k u v) 0 ∧
    HasDerivAt (fun t : ℝ => SelectedWaveReadouts.minusArray N (t • c) k u v)
      (linearMinusArray N (ActualFiniteWaveConstraintData.realCoordinates N c) k u v) 0 := by
  have hT (D : Fin k → Index) (a b d e : Index) : HasDerivAt
      (fun s : ℂ => complexTensor N c s k D a b d e)
      (linearTensor N (ActualFiniteWaveConstraintData.realCoordinates N c) k D a b d e) 0 := by
    exact moving_jet_hd N c k (Sum.elim D ![a, b, d, e])
  constructor
  · have h := (WaveMetricGeometry.hasDerivAt_readPlus
      (fun s => complexTensor N c s k (fun i => (u (.inl i), v i)))
      (linearTensor N (ActualFiniteWaveConstraintData.realCoordinates N c) k
        (fun i => (u (.inl i), v i)))
      (hT (fun i => (u (.inl i), v i)))
      (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))).comp_ofReal
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun t => by
      unfold SelectedWaveReadouts.plusArray
      dsimp only
      rw [real_tensor_eq])
  · have h := (WaveMetricGeometry.hasDerivAt_readMinus
      (fun s => complexTensor N c s k (fun i => (v i, u (.inl i))))
      (linearTensor N (ActualFiniteWaveConstraintData.realCoordinates N c) k
        (fun i => (v i, u (.inl i))))
      (hT (fun i => (v i, u (.inl i))))
      (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))).comp_ofReal
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun t => by
      unfold SelectedWaveReadouts.minusArray
      dsimp only
      rw [real_tensor_eq])

private theorem literal_records_hd (N : Nat) (c : SelectedLorentzPrefix.Parameters N)
    (r : Fin (N + 1)) (q : Fin (r.val + 5) × Fin (r.val + 1)) :
    HasDerivAt (fun t : ℝ => SelectedWaveReadouts.plusRecords N (t • c) r q)
      (LPlus N (ActualFiniteWaveConstraintData.realCoordinates N c) r q) 0 ∧
    HasDerivAt (fun t : ℝ => SelectedWaveReadouts.minusRecords N (t • c) r q)
      (LMinus N (ActualFiniteWaveConstraintData.realCoordinates N c) r q) 0 := by
  constructor
  · simpa only [SelectedWaveReadouts.plusRecords, LPlus, record] using!
      SelectedWaveReadouts.hasDerivAt_average
        (fun t : ℝ => SelectedWaveReadouts.plusArray N (t • c) r.val)
        (linearPlusArray N (ActualFiniteWaveConstraintData.realCoordinates N c) r.val)
        (fun u v => (literal_arrays_hd N c r.val u v).1)
        (canonical q.1) (Spinor.canonicalSlots q.2)
  · simpa only [SelectedWaveReadouts.minusRecords, LMinus, record] using!
      SelectedWaveReadouts.hasDerivAt_average
        (fun t : ℝ => SelectedWaveReadouts.minusArray N (t • c) r.val)
        (linearMinusArray N (ActualFiniteWaveConstraintData.realCoordinates N c) r.val)
        (fun u v => (literal_arrays_hd N c r.val u v).2)
        (canonical q.1) (Spinor.canonicalSlots q.2)

/-- The negative record derivative on the ORIGINAL real domain is the
conjugate of synthesis. This does not impose reality on a nonlinear family. -/
private theorem minus_fderiv (N : Nat) (c : SelectedLorentzPrefix.Parameters N)
    (r : Fin (N + 1)) (q : Fin (r.val + 5) × Fin (r.val + 1)) :
    fderiv ℝ (SelectedWaveReadouts.minusRecords N) 0 c r q =
      conj (SelectedWaveJacobian.recordSynthesis N c r q) := by
  let L := fderiv ℝ (SelectedWaveReadouts.minusRecords N) 0
  have hAn := SelectedWaveReadouts.analyticAt_minusRecords N 0 (SelectedWaveFamily.zero_mem_domain N 0)
  have hAxis (j : RealIndex N) :
      L (axis N j 1) r q = conj (SelectedWaveJacobian.recordSynthesis N (axis N j 1) r q) := by
    have hf := (hasFDerivAt_pi'.mp ((hasFDerivAt_pi'.mp hAn.differentiableAt.hasFDerivAt) r)) q
    have h := hf.comp_hasDerivAt_of_eq 0 (SelectedWaveReadouts.hasDerivAt_axis N j)
      (SelectedWaveReadouts.axis_zero N j).symm
    have he := h.unique (SelectedWaveReadouts.hasDerivAt_minusRecords_axis N j r q)
    change L (axis N j 1) r q = _ at he
    rw [SelectedWaveJacobian.recordSynthesis_axis]
    by_cases hh : r.val = j.1.1.val
    · simpa only [hh, ite_true, map_mul, map_pow, starRingEnd_self_apply] using! he
    · simpa only [hh, ite_false, map_zero, zero_mul] using! he
  have hBasis : ∑ j : RealIndex N, c j • axis N j 1 = c := by
    funext j
    simp [axis, Pi.single_apply]
  change L c r q = _
  rw [← hBasis, map_sum, map_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, map_smul, map_sum,
    map_mul, Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro j _
  rw [hAxis]

/-- SAME physical hPhys/actual metricSecond/all ordered partial jets,with
the original -1/4 and separate factorial averages. REAL coordinate input
only;no independent complex q/2 is substituted for that real input. -/
theorem linear_records_of_real_coordinates (N : Nat) (c : SelectedLorentzPrefix.Parameters N) :
    LPlus N (ActualFiniteWaveConstraintData.realCoordinates N c) =
      SelectedWaveJacobian.recordSynthesis N c ∧
    ∀ (r : Fin (N + 1)) (q : Fin (r.val + 5) × Fin (r.val + 1)),
      LMinus N (ActualFiniteWaveConstraintData.realCoordinates N c) r q =
        conj (SelectedWaveJacobian.recordSynthesis N c r q) := by
  have hCurve : HasDerivAt (fun t : ℝ => t • c) c 0 := by
    simpa only [one_smul] using! (hasDerivAt_id (0 : ℝ)).smul_const c
  constructor
  · funext r q
    have hf := (hasFDerivAt_pi'.mp ((hasFDerivAt_pi'.mp
      (SelectedWaveJacobian.hasFDerivAt_plusRecords N)) r)) q
    have h := hf.comp_hasDerivAt_of_eq 0 hCurve (zero_smul ℝ c).symm
    exact (literal_records_hd N c r q).1.unique h
  · intro r q
    have hf := (SelectedWaveReadouts.analyticAt_minusRecords N 0
      (SelectedWaveFamily.zero_mem_domain N 0)).differentiableAt.hasFDerivAt
    have hs := (hasFDerivAt_pi'.mp ((hasFDerivAt_pi'.mp hf) r)) q
    have h := hs.comp_hasDerivAt_of_eq 0 hCurve (zero_smul ℝ c).symm
    exact ((literal_records_hd N c r q).2.unique h).trans (minus_fderiv N c r q)

end ProjectiveTwistorEinsteinGerms.ActualPhysicalLinearReadoutSynthesis


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedRealJacobian

open FixedTangent PlaneWaves ComplexConjugate ActualGaussianFiniteCKAdapter
open ActualGaussianSelectedReadoutFirstVariation ActualPhysicalLinearReadoutSynthesis
open scoped Topology
open Filter

/-- The SAME actual negative-metric moving readout on the original REAL
coordinate space. This public body uses no private realParameterCLM. -/
def realPlusRecords (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (c : SelectedLorentzPrefix.Parameters N) : SelectedWaveReadouts.Records N :=
  ActualGaussianSelectedMovingReadouts.plusRecords N VG
    (ActualFiniteWaveConstraintData.realCoordinates N c, 0)

def realMinusRecords (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (c : SelectedLorentzPrefix.Parameters N) : SelectedWaveReadouts.Records N :=
  ActualGaussianSelectedMovingReadouts.minusRecords N VG
    (ActualFiniteWaveConstraintData.realCoordinates N c, 0)

private theorem real_coordinates_smul (N : Nat) (t : ℝ)
    (c : SelectedLorentzPrefix.Parameters N) :
    ActualFiniteWaveConstraintData.realCoordinates N (t • c) =
      (t : ℂ) • ActualFiniteWaveConstraintData.realCoordinates N c := by
  funext j
  change ((t * c (ActualFiniteWaveConstraintData.modeEquiv N j) : ℝ) : ℂ) =
    (t : ℂ) * (c (ActualFiniteWaveConstraintData.modeEquiv N j) : ℂ)
  exact Complex.ofReal_mul _ _

private theorem actual_real_direction (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG)
    (c : SelectedLorentzPrefix.Parameters N) :
    HasDerivAt (fun t : ℝ => realPlusRecords N VG (t • c))
      (LPlus N (ActualFiniteWaveConstraintData.realCoordinates N c)) 0 ∧
    HasDerivAt (fun t : ℝ => realMinusRecords N VG (t • c))
      (LMinus N (ActualFiniteWaveConstraintData.realCoordinates N c)) 0 := by
  have h := same_selected_readout_first_variation N rB VC r VG hr hContract
    (ActualFiniteWaveConstraintData.realCoordinates N c)
  have hP : HasDerivAt (fun t : ℝ =>
      ActualGaussianSelectedMovingReadouts.plusRecords N VG
        ((t : ℂ) • ActualFiniteWaveConstraintData.realCoordinates N c, 0))
      (LPlus N (ActualFiniteWaveConstraintData.realCoordinates N c)) 0 := by
    have hR := (h.1.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq
      (0 : ℝ) Complex.ofRealCLM.hasFDerivAt.hasDerivAt (by rfl)
    change HasDerivAt (fun t : ℝ =>
      ActualGaussianSelectedMovingReadouts.plusRecords N VG
        ((t : ℂ) • ActualFiniteWaveConstraintData.realCoordinates N c, 0))
      ((1 : ℂ) • LPlus N (ActualFiniteWaveConstraintData.realCoordinates N c)) 0 at hR
    simpa only [one_smul] using! hR
  have hM : HasDerivAt (fun t : ℝ =>
      ActualGaussianSelectedMovingReadouts.minusRecords N VG
        ((t : ℂ) • ActualFiniteWaveConstraintData.realCoordinates N c, 0))
      (LMinus N (ActualFiniteWaveConstraintData.realCoordinates N c)) 0 := by
    have hR := (h.2.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq
      (0 : ℝ) Complex.ofRealCLM.hasFDerivAt.hasDerivAt (by rfl)
    change HasDerivAt (fun t : ℝ =>
      ActualGaussianSelectedMovingReadouts.minusRecords N VG
        ((t : ℂ) • ActualFiniteWaveConstraintData.realCoordinates N c, 0))
      ((1 : ℂ) • LMinus N (ActualFiniteWaveConstraintData.realCoordinates N c)) 0 at hR
    simpa only [one_smul] using! hR
  constructor
  · apply hP.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun t => by
      unfold realPlusRecords
      dsimp only
      rw [real_coordinates_smul])
  · apply hM.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun t => by
      unfold realMinusRecords
      dsimp only
      rw [real_coordinates_smul])

/-- Same actual VG/mark/readouts,original real parameter and literal record
norms. AnalyticAt supplies the Frechet derivative,all real directions come
from the actual complex HasDerivAt,then the literal physical synthesis is
applied. The minus formula is REAL-linear pointwise conjugate synthesis.
This is not a complex-independent negative-input Jacobian or Lambda claim. -/
theorem same_selected_real_jacobian (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    HasFDerivAt (realPlusRecords N VG)
      (SelectedWaveJacobian.recordSynthesis N).toContinuousLinearEquiv.toContinuousLinearMap 0 ∧
    Function.Bijective (fderiv ℝ (realPlusRecords N VG) 0) ∧
    (∀ (c : SelectedLorentzPrefix.Parameters N) (k : Fin (N + 1))
      (q : Fin (k.val + 5) × Fin (k.val + 1)),
      fderiv ℝ (realMinusRecords N VG) 0 c k q =
        conj (SelectedWaveJacobian.recordSynthesis N c k q)) ∧
    (∀ᶠ c : SelectedLorentzPrefix.Parameters N in 𝓝 0,
      AnalyticAt ℝ (realPlusRecords N VG) c ∧ AnalyticAt ℝ (realMinusRecords N VG) c) ∧
    realPlusRecords N VG 0 = 0 ∧ realMinusRecords N VG 0 = 0 := by
  obtain ⟨_hComplex, _hTensor0, _hArray0, hP0, hM0, hNearReal⟩ :=
    ActualGaussianSelectedMovingReadouts.same_selected_readouts_analytic_and_zero
      N rB VC r VG hr hContract
  have hNear : ∀ᶠ c : SelectedLorentzPrefix.Parameters N in 𝓝 0,
      AnalyticAt ℝ (realPlusRecords N VG) c ∧ AnalyticAt ℝ (realMinusRecords N VG) c := by
    simpa only [realPlusRecords, realMinusRecords] using! hNearReal
  have hAt := hNear.self_of_nhds
  have hP := hAt.1.differentiableAt.hasFDerivAt
  have hM := hAt.2.differentiableAt.hasFDerivAt
  have hDirection (c : SelectedLorentzPrefix.Parameters N) :=
    actual_real_direction N rB VC r VG hr hContract c
  have hPlus : fderiv ℝ (realPlusRecords N VG) 0 =
      (SelectedWaveJacobian.recordSynthesis N).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro c
    have hCurve : HasDerivAt (fun t : ℝ => t • c) c 0 := by
      simpa only [one_smul] using! (hasDerivAt_id (0 : ℝ)).smul_const c
    have hChain := hP.comp_hasDerivAt_of_eq 0 hCurve (zero_smul ℝ c).symm
    have hEqual := hChain.unique (hDirection c).1
    exact hEqual.trans (linear_records_of_real_coordinates N c).1
  have hBijective : Function.Bijective (fderiv ℝ (realPlusRecords N VG) 0) := by
    rw [hPlus]
    exact (SelectedWaveJacobian.recordSynthesis N).bijective
  have hMinus (c : SelectedLorentzPrefix.Parameters N) (k : Fin (N + 1))
      (q : Fin (k.val + 5) × Fin (k.val + 1)) :
      fderiv ℝ (realMinusRecords N VG) 0 c k q =
        conj (SelectedWaveJacobian.recordSynthesis N c k q) := by
    have hCurve : HasDerivAt (fun t : ℝ => t • c) c 0 := by
      simpa only [one_smul] using! (hasDerivAt_id (0 : ℝ)).smul_const c
    have hChain := hM.comp_hasDerivAt_of_eq 0 hCurve (zero_smul ℝ c).symm
    have hEqual := hChain.unique (hDirection c).2
    exact (congrFun (congrFun hEqual k) q).trans
      ((linear_records_of_real_coordinates N c).2 k q)
  have hReal0 : ActualFiniteWaveConstraintData.realCoordinates N
      (0 : SelectedLorentzPrefix.Parameters N) = 0 := by
    funext j
    simp only [ActualFiniteWaveConstraintData.realCoordinates, Pi.zero_apply, Complex.ofReal_zero]
  refine ⟨hP.congr_fderiv hPlus, hBijective, hMinus, hNear, ?_, ?_⟩
  · simpa only [realPlusRecords, hReal0] using! hP0
  · simpa only [realMinusRecords, hReal0] using! hM0

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedRealJacobian


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FinitePiAnalyticReflection

open scoped BigOperators Topology ComplexConjugate
open Filter

private def kappa {N : Nat} (z : Fin N → ℂ) : Fin N → ℂ := fun i => conj (z i)

private theorem analyticAt_reflection_zero (N : Nat) (f : (Fin N → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f (0 : Fin N → ℂ)) :
    AnalyticAt ℂ (fun z => conj (f (kappa z))) (0 : Fin N → ℂ) := by
  obtain ⟨M, R, hM, hR, C, hC, hValues, _hCanonical, hBall⟩ :=
    FiniteCoordinateTaylor.exists_canonical_geometric_taylor N 1 (fun _ => f) (fun _ => hf)
  let D : MvPowerSeries (Fin N) ℂ := MvPowerSeries.map (starRingEnd ℂ) (C 0)
  have hD (a : Fin N →₀ ℕ) : ‖MvPowerSeries.coeff a D‖ ≤
      M * (a.multinomial : ℝ) / R ^ a.sum (fun _ k => k) := by
    simpa only [D, MvPowerSeries.coeff_map, Complex.norm_conj] using! hC 0 a
  obtain ⟨hr, g, p, _hOn, _hAt, hAnalytic, _hCan, _hPNorm, hSum⟩ :=
    FiniteCoordinateTaylor.CKGeometricSeriesReconstruction.exists_analytic_of_geometric_coefficients
      N D M R hM hR hD
  have hEq (x : Fin N → ℂ) (hx : ‖x‖ < R / ((N : ℝ) + 1)) :
      g x = conj (f (kappa x)) := by
    have hxK : (∑ i : Fin N, ‖kappa x i‖) < R := by
      simpa only [kappa, Complex.norm_conj] using hBall x hx
    have hOriginal := (hValues 0 (kappa x) hxK).2
    have hConj := Complex.hasSum_conj'.mpr hOriginal
    have hTerm (a : Fin N →₀ ℕ) :
        MvPowerSeries.coeff a D * a.prod (fun i k => x i ^ k) =
        conj (MvPowerSeries.coeff a (C 0) * a.prod (fun i k => kappa x i ^ k)) := by
      simp only [D, MvPowerSeries.coeff_map, map_mul, Finsupp.prod, map_prod, map_pow,
        kappa, starRingEnd_self_apply]
    have hReflected : HasSum (fun a : Fin N →₀ ℕ =>
        MvPowerSeries.coeff a D * a.prod (fun i k => x i ^ k)) (conj (f (kappa x))) := by
      simpa only [hTerm] using! hConj
    exact (hSum x hx).2.unique hReflected
  apply (hAnalytic 0 (Metric.mem_ball_self hr)).congr
  filter_upwards [Metric.ball_mem_nhds (0 : Fin N → ℂ) hr] with x hx
  exact hEq x (by simpa only [Metric.mem_ball, dist_zero_right] using hx)

/-- ACTUAL joint complex analyticity of the double reflection,at an
arbitrary finite-Pi point. The original germ is required at kappa z.
No real-analytic-to-complex-analytic implication is used. -/
theorem analyticAt_conjugate_reflection (N : Nat) (f : (Fin N → ℂ) → ℂ)
    (z : Fin N → ℂ) (hf : AnalyticAt ℂ f (fun i => conj (z i))) :
    AnalyticAt ℂ (fun w => conj (f (fun i => conj (w i)))) z := by
  let h : (Fin N → ℂ) → ℂ := fun v => f (kappa z + v)
  have hInner : AnalyticAt ℂ (fun v : Fin N → ℂ => kappa z + v) 0 :=
    analyticAt_const.fun_add analyticAt_id
  have hAn : AnalyticAt ℂ h 0 := by
    simpa only [h, Function.comp_apply] using! hf.comp_of_eq hInner (add_zero (kappa z))
  let H : (Fin N → ℂ) → ℂ := fun v => conj (h (kappa v))
  have hH : AnalyticAt ℂ H 0 := analyticAt_reflection_zero N h hAn
  have hSub : AnalyticAt ℂ (fun w : Fin N → ℂ => w - z) z :=
    analyticAt_id.fun_sub analyticAt_const
  have hAt : AnalyticAt ℂ (fun w => H (w - z)) z := by
    simpa only [Function.comp_apply] using! hH.comp_of_eq hSub (sub_self z)
  apply hAt.congr
  exact Filter.Eventually.of_forall (fun w => by
    change conj (f (kappa z + kappa (w - z))) = conj (f (fun i => conj (w i)))
    apply congrArg (fun v : Fin N → ℂ => conj (f v))
    funext i
    simp only [kappa, Pi.add_apply, Pi.sub_apply, map_sub]
    abel)

/-- The existing SEMILINEAR star-star derivative formula,in explicit
finite-Pi component coordinates. The two semilinear factors compose to an
ordinary complex-linear derivative. Matrix adjoint is not being used. -/
theorem hasFDerivAt_conjugate_reflection (N : Nat) (f : (Fin N → ℂ) → ℂ)
    (z : Fin N → ℂ) (L : (Fin N → ℂ) →L[ℂ] ℂ)
    (hf : HasFDerivAt f L (fun i => conj (z i))) :
    HasFDerivAt (fun w => conj (f (fun i => conj (w i))))
      ((starL ℂ).toContinuousLinearMap.comp (L.comp (starL ℂ).toContinuousLinearMap)) z := by
  have h := hf.star_star
  have hPoint : star (fun i => conj (z i)) = z := by
    funext i
    change conj (conj (z i)) = z i
    exact starRingEnd_self_apply (z i)
  rw [hPoint] at h
  simpa only [Function.comp_def] using! h

end ProjectiveTwistorEinsteinGerms.FinitePiAnalyticReflection


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedJointLambdaJacobian

open ActualGaussianFiniteCKAdapter
open scoped Topology Matrix.Norms.Elementwise
open Filter

/-- SAME actual readout,with BOTH original real amplitudes and REAL
auxiliary Lambda. The output records are regarded as a REAL normed space. -/
def jointRealPlusRecords (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (u : SelectedLorentzPrefix.Parameters N × ℝ) : SelectedWaveReadouts.Records N :=
  ActualGaussianSelectedMovingReadouts.plusRecords N VG
    (ActualFiniteWaveConstraintData.realCoordinates N u.1, (u.2 : ℂ))

def jointReadoutWithLambda (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (u : SelectedLorentzPrefix.Parameters N × ℝ) : SelectedWaveReadouts.Records N × ℝ :=
  (jointRealPlusRecords N VG u, u.2)

/-- The actual,possibly nonzero,Lambda column at the SAME background. -/
def lambdaColumn (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) :
    SelectedWaveReadouts.Records N :=
  fderiv ℝ (jointRealPlusRecords N VG) 0 (0, 1)

/-- Computed triangular equivalence. Its inverse is
(y,l)↦(recordSynthesis.symm(y-l•lambdaColumn),l). No private computed helper. -/
def triangularDerivative (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) :
    (SelectedLorentzPrefix.Parameters N × ℝ) ≃L[ℝ] (SelectedWaveReadouts.Records N × ℝ) :=
  let e := SelectedWaveJacobian.recordSynthesis N
  let b := lambdaColumn N VG
  ({ toFun := fun u => (e u.1 + u.2 • b, u.2)
     invFun := fun v => (e.symm (v.1 - v.2 • b), v.2)
     left_inv := fun u => by
       apply Prod.ext
       · change e.symm (e u.1 + u.2 • b - u.2 • b) = u.1
         simp only [add_sub_cancel_right, LinearEquiv.symm_apply_apply]
       · rfl
     right_inv := fun v => by
       apply Prod.ext
       · change e (e.symm (v.1 - v.2 • b)) + v.2 • b = v.1
         simp only [LinearEquiv.apply_symm_apply, sub_add_cancel]
       · rfl
     map_add' := fun u v => by
       apply Prod.ext
       · change e (u.1 + v.1) + (u.2 + v.2) • b =
           (e u.1 + u.2 • b) + (e v.1 + v.2 • b)
         rw [map_add, add_smul]
         abel
       · rfl
     map_smul' := fun t u => by
       apply Prod.ext
       · change e (t • u.1) + (t * u.2) • b = t • (e u.1 + u.2 • b)
         simp only [map_smul, smul_add, smul_smul]
       · rfl } :
    (SelectedLorentzPrefix.Parameters N × ℝ) ≃ₗ[ℝ] (SelectedWaveReadouts.Records N × ℝ)
    ).toContinuousLinearEquiv

private def realAmplitudeCLM (N : Nat) : SelectedLorentzPrefix.Parameters N →L[ℝ]
    ActualFiniteWaveConstraintData.FiniteParameters N :=
  ContinuousLinearMap.pi (fun j => Complex.ofRealCLM.comp
    (ContinuousLinearMap.proj (ActualFiniteWaveConstraintData.modeEquiv N j)))

private def embedding (N : Nat) : (SelectedLorentzPrefix.Parameters N × ℝ) →L[ℝ]
    Parameter (ActualFiniteWaveConstraintData.parameterCount N) :=
  (realAmplitudeCLM N).prodMap Complex.ofRealCLM

private theorem embedding_apply (N : Nat) (u : SelectedLorentzPrefix.Parameters N × ℝ) :
    embedding N u = (ActualFiniteWaveConstraintData.realCoordinates N u.1, (u.2 : ℂ)) := rfl

/-- N/SAME contract/hr only. The derivative is an actual real CLE,with
the computed Lambda column retained. IFT/local inverse is a later gate. -/
theorem same_selected_joint_lambda_jacobian (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    AnalyticAt ℝ (jointReadoutWithLambda N VG) 0 ∧
    HasFDerivAt (jointReadoutWithLambda N VG)
      (triangularDerivative N VG).toContinuousLinearMap 0 ∧
    Function.Bijective (fderiv ℝ (jointReadoutWithLambda N VG) 0) ∧
    jointReadoutWithLambda N VG 0 = 0 := by
  let A := SelectedLorentzPrefix.Parameters N
  let Rcd := SelectedWaveReadouts.Records N
  let F := jointRealPlusRecords N VG
  have hReadouts := ActualGaussianSelectedMovingReadouts.same_selected_readouts_analytic_and_zero
    N rB VC r VG hr hContract
  have hComplex := hReadouts.1.self_of_nhds
  have hAn : AnalyticAt ℝ F (0 : A × ℝ) := by
    simpa only [F, jointRealPlusRecords, Function.comp_apply, embedding_apply] using!
      (hComplex.2.2.2.1.restrictScalars (𝕜 := ℝ)).comp_of_eq
        ((embedding N).analyticAt 0) (map_zero (embedding N))
  have hF := hAn.differentiableAt.hasFDerivAt
  have hAmplitude := (ActualGaussianSelectedRealJacobian.same_selected_real_jacobian
    N rB VC r VG hr hContract).1
  let I : A →L[ℝ] A × ℝ := ContinuousLinearMap.inl ℝ A ℝ
  have hRestrict : HasFDerivAt (ActualGaussianSelectedRealJacobian.realPlusRecords N VG)
      ((fderiv ℝ F 0).comp I) 0 := by
    simpa only [F, I, jointRealPlusRecords,
      ActualGaussianSelectedRealJacobian.realPlusRecords, Function.comp_apply,
      ContinuousLinearMap.inl_apply, Complex.ofReal_zero] using!
      hF.comp (f := (I : A → A × ℝ)) 0 I.hasFDerivAt
  have hLeft (c : A) : fderiv ℝ F 0 (c, 0) = SelectedWaveJacobian.recordSynthesis N c := by
    exact congrArg (fun L : A →L[ℝ] Rcd => L c) (hRestrict.unique hAmplitude)
  have hSplit (u : A × ℝ) : fderiv ℝ F 0 u =
      SelectedWaveJacobian.recordSynthesis N u.1 + u.2 • lambdaColumn N VG := by
    have hu : u = (u.1, 0) + u.2 • ((0 : A), (1 : ℝ)) := by
      apply Prod.ext <;> simp
    calc
      fderiv ℝ F 0 u = fderiv ℝ F 0 ((u.1, 0) + u.2 • ((0 : A), (1 : ℝ))) := congrArg _ hu
      _ = fderiv ℝ F 0 (u.1, 0) + u.2 • fderiv ℝ F 0 (0, 1) := by rw [map_add, map_smul]
      _ = _ := by
        simpa only [F, lambdaColumn] using
          congrArg (fun a : Rcd => a + u.2 • fderiv ℝ F 0 (0, 1)) (hLeft u.1)
  have hG : HasFDerivAt (jointReadoutWithLambda N VG)
      (triangularDerivative N VG).toContinuousLinearMap 0 := by
    have hp := hF.prodMk (ContinuousLinearMap.snd ℝ A ℝ).hasFDerivAt
    apply hp.congr_fderiv
    apply ContinuousLinearMap.ext
    intro u
    change (fderiv ℝ F 0 u, u.2) =
      (SelectedWaveJacobian.recordSynthesis N u.1 + u.2 • lambdaColumn N VG, u.2)
    exact Prod.ext (hSplit u) rfl
  have hZero : F 0 = 0 := by
    have hj : (ActualFiniteWaveConstraintData.realCoordinates N (0 : A), ((0 : ℝ) : ℂ)) =
        (0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) := by
      simpa only [embedding_apply] using! (map_zero (embedding N) : embedding N (0 : A × ℝ) = 0)
    simpa only [F, jointRealPlusRecords, hj] using! hReadouts.2.2.2.1
  refine ⟨?_, hG, ?_, ?_⟩
  · simpa only [jointReadoutWithLambda, F] using! hAn.prod
      (analyticAt_snd : AnalyticAt ℝ (Prod.snd : A × ℝ → ℝ) 0)
  · rw [hG.fderiv]
    exact (triangularDerivative N VG).bijective
  · exact Prod.ext hZero rfl

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedJointLambdaJacobian


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedJointLambdaInverse

open ActualGaussianFiniteCKAdapter ActualGaussianSelectedJointLambdaJacobian
open scoped Topology Matrix.Norms.Elementwise
open Filter

/-- An ACTUAL analytic local inverse of the SAME joint readout. Both
inverse laws are on actual source/target sets. Near0,the inverse lies
inside the given original real product ball;no whole-space inverse claim. -/
theorem exists_same_selected_joint_analytic_inverse (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    ∃ e : OpenPartialHomeomorph (SelectedLorentzPrefix.Parameters N × ℝ)
        (SelectedWaveReadouts.Records N × ℝ),
      (e : (SelectedLorentzPrefix.Parameters N × ℝ) → (SelectedWaveReadouts.Records N × ℝ)) =
        jointReadoutWithLambda N VG ∧
      (0 : SelectedLorentzPrefix.Parameters N × ℝ) ∈ e.source ∧
      (0 : SelectedWaveReadouts.Records N × ℝ) ∈ e.target ∧
      e.symm 0 = 0 ∧
      (∀ x ∈ e.source, e.symm (jointReadoutWithLambda N VG x) = x) ∧
      (∀ y ∈ e.target, jointReadoutWithLambda N VG (e.symm y) = y) ∧
      AnalyticAt ℝ (e.symm : (SelectedWaveReadouts.Records N × ℝ) →
        (SelectedLorentzPrefix.Parameters N × ℝ)) 0 ∧
      ∀ᶠ y in 𝓝 (0 : SelectedWaveReadouts.Records N × ℝ),
        AnalyticAt ℝ (e.symm : (SelectedWaveReadouts.Records N × ℝ) →
          (SelectedLorentzPrefix.Parameters N × ℝ)) y ∧
        e.symm y ∈ Metric.ball (0 : SelectedLorentzPrefix.Parameters N × ℝ) r := by
  let E := SelectedLorentzPrefix.Parameters N × ℝ
  let F := SelectedWaveReadouts.Records N × ℝ
  let G := jointReadoutWithLambda N VG
  let T := triangularDerivative N VG
  obtain ⟨hAn, hDerivative, _hBijective, hG0⟩ :=
    same_selected_joint_lambda_jacobian N rB VC r VG hr hContract
  have hStrict : HasStrictFDerivAt G T.toContinuousLinearMap (0 : E) := by
    have h := hAn.hasStrictFDerivAt
    rw [hDerivative.fderiv] at h
    exact h
  let e : OpenPartialHomeomorph E F := hStrict.toOpenPartialHomeomorph G
  have hForward : (e : E → F) = G := rfl
  have hSource : (0 : E) ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
  have hE0 : e (0 : E) = (0 : F) := by
    change G 0 = 0
    exact hG0
  have hTarget : (0 : F) ∈ e.target := by
    simpa only [hE0] using e.map_source hSource
  have hInv0 : e.symm (0 : F) = (0 : E) := by
    simpa only [hE0] using e.left_inv hSource
  have hInvAn : AnalyticAt ℝ (e.symm : F → E) (0 : F) := by
    have ha : AnalyticAt ℝ (e : E → F) (0 : E) := by
      simpa only [hForward] using! hAn
    have hd : fderiv ℝ (e : E → F) (0 : E) = T.toContinuousLinearMap := by
      simpa only [hForward] using! hDerivative.fderiv
    have h := e.analyticAt_symm' (i := T) hSource ha hd
    simpa only [hE0] using! h
  have hInvBall : ∀ᶠ y in 𝓝 (0 : F), e.symm y ∈ Metric.ball (0 : E) r := by
    have hmem : e.symm (0 : F) ∈ Metric.ball (0 : E) r := by
      simpa only [hInv0] using Metric.mem_ball_self hr
    exact (e.continuousAt_symm hTarget).eventually (Metric.isOpen_ball.mem_nhds hmem)
  refine ⟨e, hForward, hSource, hTarget, hInv0, ?_, ?_, hInvAn, ?_⟩
  · intro x hx
    simpa only [hForward] using e.left_inv hx
  · intro y hy
    simpa only [hForward] using e.right_inv hy
  · exact hInvAn.eventually_analyticAt.and hInvBall

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedJointLambdaInverse


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualConstraintChartConjugation

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual ActualConstraintJets
open ActualConstraintFirstOrderSystem ActualConstraintFiniteCKAdapter
open ActualConstraintGradientLinearData ActualConstraintFiniteParameterChart
open scoped ComplexConjugate

private theorem finitePi_star_norm {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖star v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
    intro i
    change ‖conj (v i)‖ ≤ ‖v‖
    simpa only [Complex.norm_conj] using norm_le_pi_norm v i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (star v))).mpr
    intro i
    have h := norm_le_pi_norm (star v) i
    change ‖conj (v i)‖ ≤ ‖star v‖ at h
    simpa only [Complex.norm_conj] using h

/-- The ACTUAL CK point chart commutes with Gaussian component conjugation.
Its time,normal and two tangent coordinates retain their original slots. -/
theorem ckPoint_conjugate (t z : ℂ) (y : TangentPoint) :
    ckPoint (star t) (star z) (star y) = star (ckPoint t z y) := by
  have h := ckPoint_coordinates (star t) (star z) (star y)
  have k := ckPoint_coordinates t z y
  funext a
  obtain ⟨b, rfl⟩ := chartIndex.surjective a
  change ckPoint (star t) (star z) (star y) (chartIndex b) =
    star (ckPoint t z y (chartIndex b))
  refine Fin.cases ?_ (fun j : Fin 3 => ?_) b
  · exact h.1.trans (congrArg star k.1).symm
  · refine Fin.cases ?_ (fun i : Fin 2 => ?_) j
    · exact h.2.1.trans (congrArg star k.2.1).symm
    · exact (h.2.2 i).trans (congrArg star (k.2.2 i)).symm

private theorem encode_star (U : State) :
    stateIsometry (star U) = star (stateIsometry U) := by
  funext j
  obtain ⟨⟨r, c⟩, rfl⟩ := indexEquiv.surjective j
  calc
    stateIsometry (star U) (indexEquiv (r, c)) = star (U r c) :=
      stateIsometry_apply_index (star U) r c
    _ = star (stateIsometry U (indexEquiv (r, c))) :=
      congrArg star (stateIsometry_apply_index U r c).symm
    _ = star (stateIsometry U) (indexEquiv (r, c)) := rfl

private theorem decode_star (u : FiniteState) :
    decodeStateCLM (star u) = star (decodeStateCLM u) := by
  apply stateIsometry.injective
  have h (v : FiniteState) : stateIsometry (decodeStateCLM v) = v := by
    change stateIsometry (stateIsometry.symm v) = v
    exact stateIsometry.apply_symm_apply v
  calc
    stateIsometry (decodeStateCLM (star u)) = star u := h (star u)
    _ = star (stateIsometry (decodeStateCLM u)) := (congrArg star (h u)).symm
    _ = stateIsometry (star (decodeStateCLM u)) := (encode_star _).symm

private theorem tangent_decode_star (V : FiniteTangent) :
    decodeTangentCLM (star V) = star (decodeTangentCLM V) := by
  funext a r c
  change decodeStateCLM (star (V a)) r c = star (decodeStateCLM (V a) r c)
  exact congrArg (fun W : State => W r c) (decode_star (V a))

private theorem payload_decode_star (W : FinitePayload) :
    decodePayloadCLM (star W) = star (decodePayloadCLM W) := by
  change (decodeStateCLM (star W.1), decodeTangentCLM (star W.2)) =
    (star (decodeStateCLM W.1), star (decodeTangentCLM W.2))
  exact Prod.ext (decode_star W.1) (tangent_decode_star W.2)

/-- These are the EXISTING 16-state/32-gradient permutation maps.
In particular each actual A-column's 0/1 finite gradient basis is real. -/
theorem state_and_payload_conjugate :
    (∀ U : State, stateIsometry (star U) = star (stateIsometry U)) ∧
    (∀ u : FiniteState, decodeStateCLM (star u) = star (decodeStateCLM u)) ∧
    (∀ V : FiniteTangent, decodeTangentCLM (star V) = star (decodeTangentCLM V)) ∧
    (∀ W : FinitePayload, decodePayloadCLM (star W) = star (decodePayloadCLM W)) ∧
    (∀ a : Fin 2, ∀ j : Fin 16,
      star (Pi.single a (Pi.single j (1 : ℂ)) : FiniteTangent) =
        Pi.single a (Pi.single j (1 : ℂ))) := by
  refine ⟨encode_star, decode_star, tangent_decode_star, payload_decode_star, ?_⟩
  intro a j
  simp only [← Pi.single_star, star_one]

/-- The same unit profile has phi=1 and all other15 components zero.
The extendProfile here is the existing normal-independent extension. -/
theorem unitProfile_conjugate (q : Nat) (b : ProfileBase (Fin q → ℂ))
    (v : CKBase (Fin q → ℂ)) :
    unitProfile (Fin q → ℂ) (star b) = star (unitProfile (Fin q → ℂ) b) ∧
    extendProfile (unitProfile (Fin q → ℂ)) (star v) =
      star (extendProfile (unitProfile (Fin q → ℂ)) v) := by
  have h (a d : ProfileBase (Fin q → ℂ)) :
      unitProfile (Fin q → ℂ) a = star (unitProfile (Fin q → ℂ) d) := by
    funext row c
    cases row <;> cases c <;> simp [unitProfile]
  exact ⟨h (star b) b, h ((star v).1, (star v).2.2) (v.1, v.2.2)⟩

/-- Actual coefficient/profile projections and zero-normal insertion commute.
Gaussian time belongs to v.1.2; the constraint CK normal belongs to v.2.1. -/
theorem coefficient_chart_conjugate (q : Nat) (v : CKBase (Fin q → ℂ))
    (b : ProfileBase (Fin q → ℂ)) :
    chartCoefficientCLM (star v) = star (chartCoefficientCLM v) ∧
    profileProjectionCLM (star v) = star (profileProjectionCLM v) ∧
    initialPoint (star b) = star (initialPoint b) := by
  refine ⟨?_, ?_, ?_⟩
  · change (star v.1.1, ckPoint (star v.1.2) (star v.2.1) (star v.2.2)) =
      (star v.1.1, star (ckPoint v.1.2 v.2.1 v.2.2))
    exact Prod.ext rfl (ckPoint_conjugate v.1.2 v.2.1 v.2.2)
  · rfl
  · apply Prod.ext
    · rfl
    · apply Prod.ext
      · exact (star_zero ℂ).symm
      · rfl

private theorem coordinates_star (q : Nat) (v : ActualSource q) :
    sourceCoordinates q (star v) = star (sourceCoordinates q v) := by
  funext s
  change sourceCoordinates q (star v) s = star (sourceCoordinates q v s)
  cases s with
  | inr i => rfl
  | inl s =>
    cases s with
    | none => rfl
    | some s =>
      cases s with
      | inr a => rfl
      | inl j =>
        cases h : parameterIndexEquiv q j with
        | inl i => simp only [sourceCoordinates, h, Prod.star_def, Pi.star_apply]
        | inr k =>
          by_cases hk : k = 0 <;>
            simp only [sourceCoordinates, h, hk, ite_true, ite_false, Prod.star_def]

private theorem isometry_star (q : Nat) (v : ActualSource q) :
    sourceIsometry q (star v) = star (sourceIsometry q v) :=
  coordinates_star q v

private theorem inverse_isometry_star (q : Nat) (x : SourcePoint q) :
    (sourceIsometry q).symm (star x) = star ((sourceIsometry q).symm x) := by
  apply (sourceIsometry q).injective
  calc
    sourceIsometry q ((sourceIsometry q).symm (star x)) = star x :=
      (sourceIsometry q).apply_symm_apply (star x)
    _ = star (sourceIsometry q ((sourceIsometry q).symm x)) :=
      (congrArg star ((sourceIsometry q).apply_symm_apply x)).symm
    _ = sourceIsometry q (star ((sourceIsometry q).symm x)) :=
      (isometry_star q _).symm

/-- The ACTUAL q+21 source chart and its actual inverse,no abstract chart witness.
Parameter slots are the same q amplitudes,Gaussian time and Lambda. -/
theorem sourceIsometry_conjugate (q : Nat) :
    (∀ v : ActualSource q, sourceIsometry q (star v) = star (sourceIsometry q v)) ∧
    (∀ x : SourcePoint q, (sourceIsometry q).symm (star x) =
      star ((sourceIsometry q).symm x)) :=
  ⟨isometry_star q, inverse_isometry_star q⟩

private theorem generic_sourcePoint_star (p d m : Nat)
    (x : Fin (Fintype.card (Option (Fin p ⊕ Fin d) ⊕ Fin m)) → ℂ) :
    ActualQuasilinearTaylorData.sourcePoint p d m (star x) =
      star (ActualQuasilinearTaylorData.sourcePoint p d m x) := by
  funext s
  rfl

/-- The original finite-Pi CK source pullback itself commutes with kappa. -/
theorem finiteSourcePoint_conjugate (q : Nat)
    (x : Fin (Fintype.card (SourceIndex q)) → ℂ) :
    finiteSourcePoint q (star x) = star (finiteSourcePoint q x) := by
  change (sourceIsometry q).symm (ActualQuasilinearTaylorData.sourcePoint (q + 2) 2 16 (star x)) =
    star ((sourceIsometry q).symm (ActualQuasilinearTaylorData.sourcePoint (q + 2) 2 16 x))
  rw [generic_sourcePoint_star]
  exact inverse_isometry_star q _

/-- Norm preservation is for the existing nested-Pi norm. Kappa preserves the
normal-zero plane,and the real normal/tangent basis directions. q=0 is allowed. -/
theorem original_norms_and_plane (q : Nat) (s : ActualSource q)
    (u : FiniteState) (v : CKBase (Fin q → ℂ)) :
    ‖star s‖ = ‖s‖ ∧ ‖star u‖ = ‖u‖ ∧
    ((star v).2.1 = 0 ↔ v.2.1 = 0) ∧
    star (normalDirection (P := Fin q → ℂ)) = normalDirection (P := Fin q → ℂ) ∧
    (∀ a : Fin 2, star (tangentDirection (P := Fin q → ℂ) a) =
      tangentDirection (P := Fin q → ℂ) a) := by
  refine ⟨?_, finitePi_star_norm u, ?_, ?_, ?_⟩
  · calc
      ‖star s‖ = ‖sourceIsometry q (star s)‖ := ((sourceIsometry q).norm_map (star s)).symm
      _ = ‖star (sourceIsometry q s)‖ :=
        congrArg (fun x : SourcePoint q => ‖x‖) (isometry_star q s)
      _ = ‖sourceIsometry q s‖ := finitePi_star_norm _
      _ = ‖s‖ := (sourceIsometry q).norm_map s
  · change star v.2.1 = 0 ↔ v.2.1 = 0
    constructor
    · intro h
      have hh := congrArg star h
      simpa only [star_star, star_zero] using hh
    · intro h
      rw [h, star_zero]
  · simp only [normalDirection, Prod.star_def, star_zero, star_one]
  · intro a
    simp only [tangentDirection, Prod.star_def, ← Pi.single_star, star_zero, star_one]

end ProjectiveTwistorEinsteinGerms.ActualConstraintChartConjugation


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CoordinateMetricDilationFirstBridge

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature
open ConstantLinearCoordinatePullback CoordinateMetricNegation
open scoped BigOperators Topology Matrix.Norms.Elementwise

/-- Computed dilation in the original Point norm; it is not an isometry. -/
def dilation (s : ℂ) : Point →L[ℂ] Point :=
  s • ContinuousLinearMap.id ℂ Point

/-- Component rescaling. The ordinary inverse is composed with the SAME map. -/
def metricDilation (s : ℂ) (g : MetricField) : MetricField :=
  fun x => g (s • x)

/-- Genuine scalar coordinate derivative, including the case s=0. -/
theorem coordPartial_dilation (s : ℂ) {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f (s • x)) (a : Index) :
    coordPartial a (fun y => f (s • y)) x = s * coordPartial a f (s • x) := by
  have h := coordPartial_comp (dilation s) hf a
  simpa [dilation, Pi.single_apply] using! h

/-- Actual ordered Hessian. The existing second-chain theorem obtains its
inner first-derivative identity on a neighborhood before differentiating it. -/
theorem coordSecond_dilation (s : ℂ) {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f (s • x)) (a b : Index) :
    coordPartial a (coordPartial b (fun y => f (s • y))) x =
      s ^ 2 * coordPartial a (coordPartial b f) (s • x) := by
  have h := coordSecond_comp (dilation s) hf a b
  simpa [dilation, Pi.single_apply, pow_two, mul_assoc] using! h

theorem analyticAt_metricDilation (s : ℂ) (g : MetricField) (x : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) (s • x)) (a b : Index) :
    AnalyticAt ℂ (fun y => metricDilation s g y a b) x := by
  simpa [metricDilation, dilation, Function.comp_apply] using!
      (hg a b).comp (f := dilation s) ((dilation s).analyticAt x)

theorem metricFirst_dilation (s : ℂ) (g : MetricField) (x : Point)
    (hg : ∀ b c, AnalyticAt ℂ (fun y => g y b c) (s • x)) (a b c : Index) :
    metricFirst (metricDilation s g) x a b c =
      s * metricFirst g (s • x) a b c := by
  exact coordPartial_dilation s (hg b c) a

theorem metricSecond_dilation (s : ℂ) (g : MetricField) (x : Point)
    (hg : ∀ c d, AnalyticAt ℂ (fun y => g y c d) (s • x)) (a b c d : Index) :
    metricSecond (metricDilation s g) x a b c d =
      s ^ 2 * metricSecond g (s • x) a b c d := by
  exact coordSecond_dilation s (hg c d) a b

/-- This is the TOTAL ordinary Matrix inverse. No entrywise inverse and
no inverse factor s^(-2) are introduced for the component metric g(s*x). -/
theorem ordinaryInverse_dilation (s : ℂ) (g : MetricField) :
    ordinaryInverse (metricDilation s g) = metricDilation s (ordinaryInverse g) := rfl

/-- Actual coordinate LC expression, with its actual first derivatives and
the SAME ordinary inverse. No det/unit or independent connection input. -/
theorem connection_dilation (s : ℂ) (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (s • x)) (a b m : Index) :
    connection (metricDilation s g) (ordinaryInverse (metricDilation s g)) x a b m =
      s * connection g (ordinaryInverse g) (s • x) a b m := by
  have hFirst : metricFirst (metricDilation s g) x =
      fun i j k => s * metricFirst g (s • x) i j k := by
    funext i j k
    exact metricFirst_dilation s g x hg i j k
  change (∑ n : Index, (g (s • x))⁻¹ m n *
      lowerConnection (metricFirst (metricDilation s g) x) a b n) =
    s * (∑ n : Index, (g (s • x))⁻¹ m n *
      lowerConnection (metricFirst g (s • x)) a b n)
  rw [hFirst]
  simp only [lowerConnection_scale, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

/-- The unnormalised covariant two-slot pullback has TWO extra factors.
This is proved from the explicit finite sum, not from metric covariance. -/
theorem pullback_dilation (s : ℂ) (g : MetricField) (x : Point) (a b : Index) :
    metricPullback (dilation s) g x a b = s ^ 2 * metricDilation s g x a b := by
  simp [metricPullback, metricDilation, dilation, Pi.single_apply, pow_two, mul_assoc]

/-- The paper's s^(-2) times delta_s^*g equals the COMPONENT metric g(s*x).
For the final application s is the complex coercion of a positive real. -/
theorem normalised_pullback_dilation (s : ℂ) (hs : s ≠ 0) (g : MetricField)
    (x : Point) (a b : Index) :
    (s ^ 2)⁻¹ * metricPullback (dilation s) g x a b = metricDilation s g x a b := by
  rw [pullback_dilation, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs), one_mul]

/-- Exact tangent-metric and ordinary-inverse invariance at the origin.
Any Gram/solder computed from this value has exactly the same input. This
does not claim existence or scaling of a parallel full spinframe. -/
theorem origin_data (s : ℂ) (g : MetricField) :
    metricDilation s g 0 = g 0 ∧
      ordinaryInverse (metricDilation s g) 0 = ordinaryInverse g 0 := by
  simp [metricDilation, ordinaryInverse]

end ProjectiveTwistorEinsteinGerms.CoordinateMetricDilationFirstBridge


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualPointAnalyticReflection

open FixedTangent PlaneWaves ComplexConjugate CoordinateFields DirectionalDerivatives
open CKConstraintNormal GaussianCoordinateResidual GaussianCoordinateConnection
open ActualConstraintPrincipal
open scoped Topology
open Filter

/-- Total double component conjugation on the SAME Point field. -/
def reflectField (f : Point → ℂ) (x : Point) : ℂ :=
  conj (f (fun a => conj (x a)))

private def chartIsometry : (Fin 4 → ℂ) ≃ₗᵢ[ℂ] Point where
  toFun z a := z (chartIndex.symm a)
  invFun x i := x (chartIndex i)
  left_inv z := by
    funext i
    exact congrArg z (chartIndex.symm_apply_apply i)
  right_inv x := by
    funext a
    exact congrArg x (chartIndex.apply_symm_apply a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' z := by
    change ‖(fun a : Index => z (chartIndex.symm a))‖ = ‖z‖
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
      intro a
      exact norm_le_pi_norm z (chartIndex.symm a)
    · apply (pi_norm_le_iff_of_nonneg
        (norm_nonneg (fun a : Index => z (chartIndex.symm a)))).mpr
      intro i
      have h := norm_le_pi_norm (fun a : Index => z (chartIndex.symm a)) (chartIndex i)
      simpa only [Equiv.symm_apply_apply] using h

private theorem chart_conjugate (z : Fin 4 → ℂ) :
    chartIsometry (fun i => conj (z i)) =
      (fun a => conj (chartIsometry z a)) := rfl

/-- Actual joint four-coordinate complex analyticity,using the literal
chart isometry and the constructed finite-Pi reflection theorem. -/
theorem analyticAt_reflectField (f : Point → ℂ) (x : Point)
    (hf : AnalyticAt ℂ f (fun a => conj (x a))) :
    AnalyticAt ℂ (reflectField f) x := by
  let F : (Fin 4 → ℂ) → ℂ := fun z => f (chartIsometry z)
  have hbase : chartIsometry (fun i => conj (chartIsometry.symm x i)) =
      (fun a => conj (x a)) := by
    rw [chart_conjugate, chartIsometry.apply_symm_apply]
  have hF : AnalyticAt ℂ F (fun i => conj (chartIsometry.symm x i)) := by
    simpa only [F, Function.comp_apply] using!
      hf.comp_of_eq (chartIsometry.toContinuousLinearEquiv.analyticAt _) hbase
  have hR := FinitePiAnalyticReflection.analyticAt_conjugate_reflection
    4 F (chartIsometry.symm x) hF
  have hComp : AnalyticAt ℂ (fun w : Point =>
      conj (F (fun i => conj (chartIsometry.symm w i)))) x := by
    simpa only [Function.comp_apply] using!
      hR.comp (chartIsometry.symm.toContinuousLinearEquiv.analyticAt x)
  apply hComp.congr
  exact Filter.Eventually.of_forall (fun w => by
    change conj (f (chartIsometry (fun i => conj (chartIsometry.symm w i)))) =
      conj (f (fun a => conj (w a)))
    rw [chart_conjugate, chartIsometry.apply_symm_apply])

/- The same primary star_star API used by the finite-Pi theorem applies to
Point's FLAT Pi type. It does not use Matrix.star on any metric matrix. -/
private theorem reflect_hasFDerivAt (f : Point → ℂ) (x : Point)
    (L : Point →L[ℂ] ℂ) (hf : HasFDerivAt f L (fun a => conj (x a))) :
    HasFDerivAt (reflectField f)
      ((starL ℂ).toContinuousLinearMap.comp (L.comp (starL ℂ).toContinuousLinearMap)) x := by
  have h := hf.star_star
  have hx : star (fun a : Index => conj (x a)) = x := by
    funext a
    change conj (conj (x a)) = x a
    exact starRingEnd_self_apply (x a)
  rw [hx] at h
  simpa only [reflectField, Function.comp_def] using! h

private theorem spatial_eq_fderiv {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : SpatialIndex) :
    spatialPartial a f x = fderiv ℂ f x (Pi.single (chartIndex a.succ) (1 : ℂ)) := by
  have hl : (fun t : ℂ => x + t • (Pi.single (chartIndex a.succ) (1 : ℂ) : Point)) =
      shift x (chartIndex a.succ) := by
    funext t b
    by_cases hb : b = chartIndex a.succ
    · subst b; simp [shift]
    · simp [shift, hb]
  have he (t : ℂ) : x + t • (Pi.single (chartIndex a.succ) (1 : ℂ) : Point) =
      shift x (chartIndex a.succ) t := congrFun hl t
  simpa only [spatialPartial, chartPartial, coordPartial, he, directional] using!
    line_deriv_eq_directional hf (Pi.single (chartIndex a.succ) (1 : ℂ) : Point)

private theorem spatial_first (f : Point → ℂ) (x : Point)
    (hf : AnalyticAt ℂ f (fun i => conj (x i))) (a : SpatialIndex) :
    spatialPartial a (reflectField f) x =
      conj (spatialPartial a f (fun i => conj (x i))) := by
  classical
  have hR := analyticAt_reflectField f x hf
  have hD := reflect_hasFDerivAt f x (fderiv ℂ f (fun i => conj (x i)))
    hf.differentiableAt.hasFDerivAt
  rw [spatial_eq_fderiv hR a, hD.fderiv]
  change conj (fderiv ℂ f (fun i => conj (x i))
    (fun b => conj ((Pi.single (chartIndex a.succ) (1 : ℂ) : Point) b))) = _
  have hBasis : (fun b => conj ((Pi.single (chartIndex a.succ) (1 : ℂ) : Point) b)) =
      (Pi.single (chartIndex a.succ) (1 : ℂ) : Point) := by
    funext b
    by_cases hb : b = chartIndex a.succ
    · subst b; simp
    · simp [hb]
  rw [hBasis, ← spatial_eq_fderiv hf a]

private theorem spatial_second (f : Point → ℂ) (x : Point)
    (hf : AnalyticAt ℂ f (fun i => conj (x i))) (a b : SpatialIndex) :
    spatialPartial a (spatialPartial b (reflectField f)) x =
      conj (spatialPartial a (spatialPartial b f) (fun i => conj (x i))) := by
  have hC : Continuous (fun y : Point => fun i => conj (y i)) :=
    continuous_pi (fun i => Complex.continuous_conj.comp (continuous_apply i))
  have hn : ∀ᶠ y : Point in 𝓝 x, AnalyticAt ℂ f (fun i => conj (y i)) :=
    hC.continuousAt.tendsto.eventually hf.eventually_analyticAt
  have hFirst : spatialPartial b (reflectField f) =ᶠ[𝓝 x]
      reflectField (spatialPartial b f) :=
    hn.mono (fun y hy => spatial_first f y hy b)
  calc
    _ = spatialPartial a (reflectField (spatialPartial b f)) x := partial_congr hFirst a
    _ = _ := spatial_first (spatialPartial b f) x (analytic_partial hf b) a

/-- FIRST and ordered SECOND actual spatial derivatives. The second
identity is proved on an actual first-derivative germ before differentiating. -/
theorem spatial_reflection_jets (f : Point → ℂ) (x : Point)
    (hf : AnalyticAt ℂ f (fun i => conj (x i))) :
    AnalyticAt ℂ (reflectField f) x ∧
    (∀ a : SpatialIndex, spatialPartial a (reflectField f) x =
      conj (spatialPartial a f (fun i => conj (x i)))) ∧
    (∀ a b : SpatialIndex, spatialPartial a (spatialPartial b (reflectField f)) x =
      conj (spatialPartial a (spatialPartial b f) (fun i => conj (x i)))) :=
  ⟨analyticAt_reflectField f x hf, spatial_first f x hf, spatial_second f x hf⟩

/-- Caller bridge: actual JOINT family analyticity plus a VALUE-GERM
reflection identification. No derivative/reality witness is an input.
For selected seeds use f p and g = f(kappa p) from their computed seed law. -/
theorem family_spatial_jets_of_reflection_germ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : E → Point → ℂ) (g : Point → ℂ) (p : E) (x : Point)
    (hf : AnalyticAt ℂ (fun v : E × Point => f v.1 v.2) (p, fun i => conj (x i)))
    (he : g =ᶠ[𝓝 x] reflectField (f p)) :
    AnalyticAt ℂ g x ∧
    (∀ a : SpatialIndex, spatialPartial a g x =
      conj (spatialPartial a (f p) (fun i => conj (x i)))) ∧
    (∀ a b : SpatialIndex, spatialPartial a (spatialPartial b g) x =
      conj (spatialPartial a (spatialPartial b (f p)) (fun i => conj (x i)))) := by
  have hSlice : AnalyticAt ℂ (f p) (fun i => conj (x i)) := by
    simpa only [Function.comp_apply] using!
      hf.comp (f := fun y : Point => (p, y)) (analyticAt_const.prod analyticAt_id)
  refine ⟨(analyticAt_reflectField (f p) x hSlice).congr he.symm, ?_, ?_⟩
  · intro a
    exact (partial_congr he a).trans (spatial_first (f p) x hSlice a)
  · intro a b
    have hFirst : spatialPartial b g =ᶠ[𝓝 x] spatialPartial b (reflectField (f p)) :=
      he.eventuallyEq_nhds.mono (fun y hy => partial_congr hy b)
    exact (partial_congr hFirst a).trans (spatial_second (f p) x hSlice a b)

end ProjectiveTwistorEinsteinGerms.ActualPointAnalyticReflection


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CoordinateMetricDilationCurvature

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature CoordinateCovariantJets
open CoordinateMetricNegation CoordinateMetricDilationFirstBridge
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private theorem coord_analytic {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) : AnalyticAt ℂ (coordPartial a f) x := by
  have he : GaussianCoordinateConnection.chartPartial
      (GaussianCoordinateResidual.chartIndex.symm a) f = coordPartial a f := by
    funext y
    simp only [GaussianCoordinateConnection.chartPartial, Equiv.apply_symm_apply]
  rw [← he]
  exact GaussianCoordinateRicci.analyticAt_chartPartial hf
    (GaussianCoordinateResidual.chartIndex.symm a)

private theorem coord_congr {f F : Point → ℂ} {x : Point}
    (h : f =ᶠ[𝓝 x] F) (a : Index) : coordPartial a f x = coordPartial a F x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [CoordinateFields.shift_zero] using
      ((CoordinateFields.continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (h.comp_tendsto ht).deriv_eq

private theorem metric_near (g : MetricField) {x : Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) x) (hd : (g x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (∀ a b, AnalyticAt ℂ (fun z => g z a b) y) ∧ (g y).det ≠ 0 := by
  have ha : ∀ᶠ y in 𝓝 x, ∀ a b, AnalyticAt ℂ (fun z => g z a b) y :=
    Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr
      (fun b => (hg a b).eventually_analyticAt))
  exact ha.and ((AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hd)

private theorem dilation_tendsto (s : ℂ) (x : Point) :
    Tendsto (fun y : Point => s • y) (𝓝 x) (𝓝 (s • x)) := by
  simpa [dilation] using!
    ((dilation s).continuous.continuousAt (x := x)).tendsto

private theorem inverse_analytic (g : MetricField) {x : Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) x) (hd : (g x).det ≠ 0)
    (a b : Index) : AnalyticAt ℂ (fun y => ordinaryInverse g y a b) x :=
  AnalyticMatrixInverse.analyticAt_inverse_component g hg hd a b

private theorem connection_analytic (g : MetricField) {x : Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) x) (hd : (g x).det ≠ 0)
    (a b m : Index) : AnalyticAt ℂ (fun y => connection g (ordinaryInverse g) y a b m) x := by
  simp only [connection, Matrix.mulVec, dotProduct]
  apply Finset.analyticAt_fun_sum Finset.univ
  intro n _
  apply (inverse_analytic g hg hd m n).fun_mul
  change AnalyticAt ℂ (fun y =>
    (coordPartial a (fun z => g z b n) y + coordPartial b (fun z => g z a n) y -
      coordPartial n (fun z => g z a b) y) / 2) x
  exact (((coord_analytic (hg b n) a).fun_add
    (coord_analytic (hg a n) b)).fun_sub (coord_analytic (hg a b) n)).div_const

private theorem raised_analytic (g : MetricField) {x : Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) x) (hd : (g x).det ≠ 0)
    (a b c m : Index) : AnalyticAt ℂ (fun y => raisedCurvature g (ordinaryInverse g) y a b c m) x := by
  unfold raisedCurvature
  apply ((coord_analytic (connection_analytic g hg hd b c m) a).fun_sub
    (coord_analytic (connection_analytic g hg hd a c m) b)).fun_add
  apply Finset.analyticAt_fun_sum Finset.univ
  intro n _
  exact ((connection_analytic g hg hd a n m).fun_mul
    (connection_analytic g hg hd b c n)).fun_sub
      ((connection_analytic g hg hd b n m).fun_mul (connection_analytic g hg hd a c n))

private theorem curvature_analytic (g : MetricField) {x : Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) x) (hd : (g x).det ≠ 0)
    (a b c d : Index) : AnalyticAt ℂ (fun y => curvature g (ordinaryInverse g) y a b c d) x := by
  unfold curvature
  exact Finset.analyticAt_fun_sum Finset.univ (fun m _ =>
    (hg d m).fun_mul (raised_analytic g hg hd a b c m))

private theorem ricci_analytic (g : MetricField) {x : Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) x) (hd : (g x).det ≠ 0)
    (b c : Index) : AnalyticAt ℂ (fun y => WaveMetricGeometry.ricci g (ordinaryInverse g) y b c) x := by
  unfold WaveMetricGeometry.ricci
  exact Finset.analyticAt_fun_sum Finset.univ (fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ (fun d _ =>
      (inverse_analytic g hg hd a d).fun_mul (curvature_analytic g hg hd a b c d)))

private theorem scalar_analytic (g : MetricField) {x : Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) x) (hd : (g x).det ≠ 0) :
    AnalyticAt ℂ (fun y => WaveMetricGeometry.scalarCurvature g (ordinaryInverse g) y) x := by
  unfold WaveMetricGeometry.scalarCurvature
  exact Finset.analyticAt_fun_sum Finset.univ (fun b _ =>
    Finset.analyticAt_fun_sum Finset.univ (fun c _ =>
      (inverse_analytic g hg hd b c).fun_mul (ricci_analytic g hg hd b c)))

private theorem schouten_analytic (g : MetricField) {x : Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) x) (hd : (g x).det ≠ 0)
    (b c : Index) : AnalyticAt ℂ (fun y => WaveMetricGeometry.schouten g (ordinaryInverse g) y b c) x := by
  have hS : AnalyticAt ℂ (fun y => WaveMetricGeometry.scalarCurvature g (ordinaryInverse g) y / 6) x :=
    (scalar_analytic g hg hd).div_const
  exact ((ricci_analytic g hg hd b c).fun_sub (hS.fun_mul (hg b c))).div_const

private theorem weyl_analytic (g : MetricField) {x : Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) x) (hd : (g x).det ≠ 0)
    (a b c d : Index) : AnalyticAt ℂ (fun y => WaveMetricGeometry.weyl g (ordinaryInverse g) y a b c d) x := by
  unfold WaveMetricGeometry.weyl
  exact ((((curvature_analytic g hg hd a b c d).fun_sub
    ((hg a d).fun_mul (schouten_analytic g hg hd b c))).fun_add
      ((hg b d).fun_mul (schouten_analytic g hg hd a c))).fun_add
        ((hg a c).fun_mul (schouten_analytic g hg hd b d))).fun_sub
          ((hg b c).fun_mul (schouten_analytic g hg hd a d))

private theorem native_analytic (g : MetricField) {x : Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) x) (hd : (g x).det ≠ 0) :
    ∀ k (v : CoordinateCovariantJets.Slots k → Index),
      AnalyticAt ℂ (fun y => nativeJet g (ordinaryInverse g) k y v) x := by
  intro k
  induction k with
  | zero =>
      intro v
      exact weyl_analytic g hg hd _ _ _ _
  | succ k ih =>
      intro v
      change AnalyticAt ℂ (fun y =>
        coordPartial (v (.inl 0)) (fun z => nativeJet g (ordinaryInverse g) k z (tail v)) y -
        ∑ j : CoordinateCovariantJets.Slots k, ∑ m : Index,
          connection g (ordinaryInverse g) y (v (.inl 0)) (tail v j) m *
            nativeJet g (ordinaryInverse g) k y (Function.update (tail v) j m)) x
      apply (coord_analytic (ih (tail v)) (v (.inl 0))).fun_sub
      exact Finset.analyticAt_fun_sum Finset.univ (fun j _ =>
        Finset.analyticAt_fun_sum Finset.univ (fun m _ =>
          (connection_analytic g hg hd _ _ m).fun_mul (ih (Function.update (tail v) j m))))

/-- The actual regularity needed below is COMPUTED from the same entries
and determinant. No independent connection/curvature/native An input. -/
theorem analyticAt_ordinary_geometry (g : MetricField) (x : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) x) (hd : (g x).det ≠ 0) :
    (∀ a b, AnalyticAt ℂ (fun y => ordinaryInverse g y a b) x) ∧
    (∀ a b m, AnalyticAt ℂ (fun y => connection g (ordinaryInverse g) y a b m) x) ∧
    (∀ a b c d, AnalyticAt ℂ (fun y => WaveMetricGeometry.weyl g (ordinaryInverse g) y a b c d) x) ∧
    ∀ k (v : CoordinateCovariantJets.Slots k → Index),
      AnalyticAt ℂ (fun y => nativeJet g (ordinaryInverse g) k y v) x :=
  ⟨inverse_analytic g hg hd, connection_analytic g hg hd,
    weyl_analytic g hg hd, native_analytic g hg hd⟩

private theorem connection_partial_dilation (s : ℂ) (g : MetricField) (x : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) (s • x)) (hd : (g (s • x)).det ≠ 0)
    (i a b m : Index) :
    coordPartial i (fun y => connection (metricDilation s g)
      (ordinaryInverse (metricDilation s g)) y a b m) x =
      s ^ 2 * coordPartial i (fun y => connection g (ordinaryInverse g) y a b m) (s • x) := by
  have hn := (dilation_tendsto s x).eventually (metric_near g hg hd)
  have he : (fun y => connection (metricDilation s g)
      (ordinaryInverse (metricDilation s g)) y a b m) =ᶠ[𝓝 x]
      (fun y => s * connection g (ordinaryInverse g) (s • y) a b m) :=
    hn.mono (fun y hy => connection_dilation s g y hy.1 a b m)
  rw [coord_congr he i, WaveMetricGeometry.coordPartial_const_mul,
    coordPartial_dilation s (connection_analytic g hg hd a b m) i]
  ring

private theorem product_sum_scale {I : Type*} [Fintype I] (s : ℂ) (A B C D : I → ℂ) :
    (∑ n : I, ((s * A n) * (s * B n) - (s * C n) * (s * D n))) =
      s ^ 2 * ∑ n : I, (A n * B n - C n * D n) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

private theorem raised_scale (s : ℂ) (g : MetricField) (x : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) (s • x)) (hd : (g (s • x)).det ≠ 0)
    (a b c m : Index) :
    raisedCurvature (metricDilation s g) (ordinaryInverse (metricDilation s g)) x a b c m =
      s ^ 2 * raisedCurvature g (ordinaryInverse g) (s • x) a b c m := by
  unfold raisedCurvature
  rw [connection_partial_dilation s g x hg hd a b c m,
    connection_partial_dilation s g x hg hd b a c m]
  simp only [connection_dilation s g x hg]
  rw [product_sum_scale]
  ring

private theorem curvature_scale (s : ℂ) (g : MetricField) (x : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) (s • x)) (hd : (g (s • x)).det ≠ 0)
    (a b c d : Index) :
    curvature (metricDilation s g) (ordinaryInverse (metricDilation s g)) x a b c d =
      s ^ 2 * curvature g (ordinaryInverse g) (s • x) a b c d := by
  unfold curvature
  simp_rw [raised_scale s g x hg hd]
  change (∑ m : Index, g (s • x) d m *
    (s ^ 2 * raisedCurvature g (ordinaryInverse g) (s • x) a b c m)) = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  ring

private theorem ricci_scale (s : ℂ) (g : MetricField) (x : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) (s • x)) (hd : (g (s • x)).det ≠ 0)
    (b c : Index) :
    WaveMetricGeometry.ricci (metricDilation s g) (ordinaryInverse (metricDilation s g)) x b c =
      s ^ 2 * WaveMetricGeometry.ricci g (ordinaryInverse g) (s • x) b c := by
  unfold WaveMetricGeometry.ricci
  simp_rw [curvature_scale s g x hg hd]
  change (∑ a : Index, ∑ d : Index, ordinaryInverse g (s • x) a d *
    (s ^ 2 * curvature g (ordinaryInverse g) (s • x) a b c d)) = _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  ring

private theorem scalar_scale (s : ℂ) (g : MetricField) (x : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) (s • x)) (hd : (g (s • x)).det ≠ 0) :
    WaveMetricGeometry.scalarCurvature (metricDilation s g) (ordinaryInverse (metricDilation s g)) x =
      s ^ 2 * WaveMetricGeometry.scalarCurvature g (ordinaryInverse g) (s • x) := by
  unfold WaveMetricGeometry.scalarCurvature
  simp_rw [ricci_scale s g x hg hd]
  change (∑ b : Index, ∑ c : Index, ordinaryInverse g (s • x) b c *
    (s ^ 2 * WaveMetricGeometry.ricci g (ordinaryInverse g) (s • x) b c)) = _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

private theorem schouten_scale (s : ℂ) (g : MetricField) (x : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) (s • x)) (hd : (g (s • x)).det ≠ 0)
    (b c : Index) :
    WaveMetricGeometry.schouten (metricDilation s g) (ordinaryInverse (metricDilation s g)) x b c =
      s ^ 2 * WaveMetricGeometry.schouten g (ordinaryInverse g) (s • x) b c := by
  unfold WaveMetricGeometry.schouten
  rw [ricci_scale s g x hg hd, scalar_scale s g x hg hd]
  change (s ^ 2 * WaveMetricGeometry.ricci g (ordinaryInverse g) (s • x) b c -
    s ^ 2 * WaveMetricGeometry.scalarCurvature g (ordinaryInverse g) (s • x) / 6 *
      g (s • x) b c) / 2 = _
  ring

private theorem weyl_scale (s : ℂ) (g : MetricField) (x : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) (s • x)) (hd : (g (s • x)).det ≠ 0)
    (a b c d : Index) :
    WaveMetricGeometry.weyl (metricDilation s g) (ordinaryInverse (metricDilation s g)) x a b c d =
      s ^ 2 * WaveMetricGeometry.weyl g (ordinaryInverse g) (s • x) a b c d := by
  unfold WaveMetricGeometry.weyl
  rw [curvature_scale s g x hg hd, schouten_scale s g x hg hd,
    schouten_scale s g x hg hd, schouten_scale s g x hg hd, schouten_scale s g x hg hd]
  simp only [metricDilation]
  ring

private theorem native_scale_all (s : ℂ) (g : MetricField) :
    ∀ k (x : Point) (_hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) (s • x))
      (_hd : (g (s • x)).det ≠ 0) (v : CoordinateCovariantJets.Slots k → Index),
      nativeJet (metricDilation s g) (ordinaryInverse (metricDilation s g)) k x v =
        s ^ (k + 2) * nativeJet g (ordinaryInverse g) k (s • x) v := by
  intro k
  induction k with
  | zero =>
      intro x hg hd v
      exact weyl_scale s g x hg hd _ _ _ _
  | succ k ih =>
      intro x hg hd v
      have hn := (dilation_tendsto s x).eventually (metric_near g hg hd)
      have he : (fun y => nativeJet (metricDilation s g)
          (ordinaryInverse (metricDilation s g)) k y (tail v)) =ᶠ[𝓝 x]
          (fun y => s ^ (k + 2) * nativeJet g (ordinaryInverse g) k (s • y) (tail v)) :=
        hn.mono (fun y hy => ih y hy.1 hy.2 (tail v))
      change coordPartial (v (.inl 0)) (fun y => nativeJet (metricDilation s g)
          (ordinaryInverse (metricDilation s g)) k y (tail v)) x -
        (∑ j : CoordinateCovariantJets.Slots k, ∑ m : Index,
          connection (metricDilation s g) (ordinaryInverse (metricDilation s g)) x
            (v (.inl 0)) (tail v j) m *
          nativeJet (metricDilation s g) (ordinaryInverse (metricDilation s g)) k x
            (Function.update (tail v) j m)) =
        s ^ (k + 1 + 2) * step g (ordinaryInverse g) (nativeJet g (ordinaryInverse g) k) (s • x) v
      rw [coord_congr he (v (.inl 0)), WaveMetricGeometry.coordPartial_const_mul,
        coordPartial_dilation s (native_analytic g hg hd k (tail v))]
      simp_rw [connection_dilation s g x hg, ih x hg hd]
      unfold step
      have hsum : (∑ j : CoordinateCovariantJets.Slots k, ∑ m : Index,
          (s * connection g (ordinaryInverse g) (s • x) (v (.inl 0)) (tail v j) m) *
          (s ^ (k + 2) * nativeJet g (ordinaryInverse g) k (s • x)
            (Function.update (tail v) j m))) =
          s ^ (k + 1 + 2) * (∑ j : CoordinateCovariantJets.Slots k, ∑ m : Index,
            connection g (ordinaryInverse g) (s • x) (v (.inl 0)) (tail v j) m *
              nativeJet g (ordinaryInverse g) k (s • x) (Function.update (tail v) j m)) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro m _
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ s (k + 2)]
        ring
      rw [hsum]
      simp only [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ s (k + 2)]
      ring

/-- All tensors are the SAME actual coordinate definitions and ordinary
inverse. Every ordered derivative/curvature slot is retained. Generic
complex s is allowed here; the A.1 finite-target caller must choose real s>0. -/
theorem actual_geometry_dilation (s : ℂ) (g : MetricField) (x : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) (s • x)) (hd : (g (s • x)).det ≠ 0) :
    (∀ a b c d, raisedCurvature (metricDilation s g) (ordinaryInverse (metricDilation s g)) x a b c d =
      s ^ 2 * raisedCurvature g (ordinaryInverse g) (s • x) a b c d) ∧
    (∀ a b c d, curvature (metricDilation s g) (ordinaryInverse (metricDilation s g)) x a b c d =
      s ^ 2 * curvature g (ordinaryInverse g) (s • x) a b c d) ∧
    (∀ b c, WaveMetricGeometry.ricci (metricDilation s g) (ordinaryInverse (metricDilation s g)) x b c =
      s ^ 2 * WaveMetricGeometry.ricci g (ordinaryInverse g) (s • x) b c) ∧
    WaveMetricGeometry.scalarCurvature (metricDilation s g) (ordinaryInverse (metricDilation s g)) x =
      s ^ 2 * WaveMetricGeometry.scalarCurvature g (ordinaryInverse g) (s • x) ∧
    (∀ b c, WaveMetricGeometry.schouten (metricDilation s g) (ordinaryInverse (metricDilation s g)) x b c =
      s ^ 2 * WaveMetricGeometry.schouten g (ordinaryInverse g) (s • x) b c) ∧
    (∀ a b c d, WaveMetricGeometry.weyl (metricDilation s g) (ordinaryInverse (metricDilation s g)) x a b c d =
      s ^ 2 * WaveMetricGeometry.weyl g (ordinaryInverse g) (s • x) a b c d) ∧
    ∀ k (v : CoordinateCovariantJets.Slots k → Index),
      nativeJet (metricDilation s g) (ordinaryInverse (metricDilation s g)) k x v =
        s ^ (k + 2) * nativeJet g (ordinaryInverse g) k (s • x) v :=
  ⟨raised_scale s g x hg hd, curvature_scale s g x hg hd, ricci_scale s g x hg hd,
    scalar_scale s g x hg hd, schouten_scale s g x hg hd, weyl_scale s g x hg hd,
    fun k => native_scale_all s g k x hg hd⟩

/-- A property-preservation lemma for an actual Einstein metric, not a
new metric-existence or final N-only caller. The latter must obtain hE
from its SAME selected contract before applying this computed implication. -/
theorem einstein_constant_dilation (s : ℂ) (g : MetricField) (x : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) (s • x)) (hd : (g (s • x)).det ≠ 0)
    (Λ : ℂ) (hE : ∀ b c, WaveMetricGeometry.ricci g (ordinaryInverse g) (s • x) b c =
      Λ * g (s • x) b c) :
    ∀ b c, WaveMetricGeometry.ricci (metricDilation s g) (ordinaryInverse (metricDilation s g)) x b c =
      (s ^ 2 * Λ) * metricDilation s g x b c := by
  intro b c
  rw [ricci_scale s g x hg hd, hE b c]
  change s ^ 2 * (Λ * g (s • x) b c) = (s ^ 2 * Λ) * g (s • x) b c
  ring

end ProjectiveTwistorEinsteinGerms.CoordinateMetricDilationCurvature


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSelectedSeedSpatialReflection

open FixedTangent PlaneWaves ComplexConjugate CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open ActualConstraintJets ActualFiniteWaveConstraintData ActualSelectedSeedReflection
open ActualPointAnalyticReflection
open scoped Topology
open Filter

/-- Actual joint analyticity at u and reflected first/ordered-second spatial
jets of the SAME seed at (kappa u.1,kappa u.2). This definition changes no norm. -/
def SeedJetReflection {N : Nat} (F : FiniteParameters N → SpatialField)
    (u : FiniteParameters N × Point) : Prop :=
  ∀ i j : SpatialIndex,
    AnalyticAt ℂ (fun v : FiniteParameters N × Point => F v.1 v.2 i j) u ∧
    (∀ a : SpatialIndex,
      spatialPartial a (fun y => F (coordinateConjugate u.1) y i j)
        (coordinateConjugate u.2) =
      conj (spatialPartial a (fun y => F u.1 y i j) u.2)) ∧
    (∀ a b : SpatialIndex,
      spatialPartial a (spatialPartial b (fun y => F (coordinateConjugate u.1) y i j))
        (coordinateConjugate u.2) =
      conj (spatialPartial a (spatialPartial b (fun y => F u.1 y i j)) u.2))

private theorem reflection_jets {N : Nat} (F : FiniteParameters N → SpatialField)
    (u : FiniteParameters N × Point)
    (hAn : ∀ i j : SpatialIndex,
      AnalyticAt ℂ (fun v : FiniteParameters N × Point => F v.1 v.2 i j) u)
    (hReflection : ∀ c x,
      F (coordinateConjugate c) (coordinateConjugate x) =
        (fun i j => conj (F c x i j))) :
    SeedJetReflection F u := by
  intro i j
  have hDouble (y : Point) : coordinateConjugate (coordinateConjugate y) = y :=
    (coordinateConjugate_involutive_and_norm (ι := Index)).1 y
  have he : (fun y : Point => F (coordinateConjugate u.1) y i j) =ᶠ[𝓝 (coordinateConjugate u.2)]
      reflectField (fun y => F u.1 y i j) := by
    apply Filter.Eventually.of_forall
    intro y
    have h := hReflection u.1 (coordinateConjugate y)
    rw [hDouble y] at h
    change F (coordinateConjugate u.1) y i j = conj (F u.1 (coordinateConjugate y) i j)
    exact congrArg (fun m : SpatialMatrix => m i j) h
  have hJ := family_spatial_jets_of_reflection_germ
    (fun c y => F c y i j) (fun y => F (coordinateConjugate u.1) y i j)
    u.1 (coordinateConjugate u.2)
    (by simpa only [coordinateConjugate, starRingEnd_self_apply] using! hAn i j) he
  refine ⟨hAn i j, ?_, ?_⟩
  · intro a
    simpa only [coordinateConjugate, starRingEnd_self_apply] using! hJ.2.1 a
  · intro a b
    simpa only [coordinateConjugate, starRingEnd_self_apply] using! hJ.2.2 a b

private theorem analytic_selectedSigma (N : Nat) (u : FiniteParameters N × Point)
    (hd : (Mbar N u.1 u.2).det ≠ 0) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : FiniteParameters N × Point => selectedSigma N v.1 v.2 i j) u := by
  have hLift : AnalyticAt ℂ (fun v : FiniteParameters N × Point =>
      (amplitudeIsometry N v.1, v.2)) u :=
    (((amplitudeIsometry N).toContinuousLinearEquiv.toContinuousLinearMap.analyticAt u.1).comp
      (f := fun v : FiniteParameters N × Point => v.1) analyticAt_fst).prod analyticAt_snd
  have hdSeed : (ActualTTConstraintSeed.barGamma N (amplitudeIsometry N u.1) u.2).det ≠ 0 := by
    simpa only [Mbar] using hd
  have hSigma := ActualTTConstraintSeed.analyticAt_Sigma N
    (amplitudeIsometry N u.1, u.2) hdSeed i j
  simpa only [selectedSigma, Function.comp_apply] using!
    hSigma.comp (f := fun v : FiniteParameters N × Point =>
      (amplitudeIsometry N v.1, v.2)) hLift

private theorem continuous_joint_conjugate (N : Nat) :
    Continuous (fun u : FiniteParameters N × Point =>
      (coordinateConjugate u.1, coordinateConjugate u.2)) := by
  have hc : Continuous (fun c : FiniteParameters N => coordinateConjugate c) :=
    continuous_pi (fun i => Complex.continuous_conj.comp (continuous_apply i))
  have hx : Continuous (fun x : Point => coordinateConjugate x) :=
    continuous_pi (fun i => Complex.continuous_conj.comp (continuous_apply i))
  exact (hc.comp continuous_fst).prodMk (hx.comp continuous_snd)

/-- N-only actual selected-seed caller. A common positive ORIGINAL product/Pi
ball controls both the original and conjugate ordinary-inverse unit loci.
Sigma is not claimed analytic at arbitrary singular complex points. -/
theorem exists_joint_seed_spatial_reflection_ball (N : Nat) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : FiniteParameters N × Point,
      u ∈ Metric.ball (0 : FiniteParameters N × Point) r →
      (Mbar N u.1 u.2).det ≠ 0 ∧ (Mbar N u.1 u.2)⁻¹ 0 0 ≠ 0 ∧
      (Mbar N (coordinateConjugate u.1) (coordinateConjugate u.2)).det ≠ 0 ∧
      (Mbar N (coordinateConjugate u.1) (coordinateConjugate u.2))⁻¹ 0 0 ≠ 0 ∧
      SeedJetReflection (Mbar N) u ∧ SeedJetReflection (rawS N) u ∧
      SeedJetReflection (selectedSigma N) u := by
  rcases selected_input_data N with
    ⟨hM, hS, _hMSym, _hSSym, _hMZero, _hSZero, hDet, hInv00⟩
  have hUnits := eventually_joint_normal_units (Mbar N)
    (u := (0 : FiniteParameters N × Point)) (hM 0) hDet hInv00
  have ht : Tendsto (fun u : FiniteParameters N × Point =>
      (coordinateConjugate u.1, coordinateConjugate u.2))
      (𝓝 (0 : FiniteParameters N × Point)) (𝓝 (0 : FiniteParameters N × Point)) := by
    have hz : (coordinateConjugate (0 : FiniteParameters N),
        coordinateConjugate (0 : Point)) = (0 : FiniteParameters N × Point) := by
      ext <;> simp [coordinateConjugate]
    have ht0 := ((continuous_joint_conjugate N).continuousAt
      (x := (0 : FiniteParameters N × Point))).tendsto
    change Tendsto (fun u : FiniteParameters N × Point =>
      (coordinateConjugate u.1, coordinateConjugate u.2))
      (𝓝 (0 : FiniteParameters N × Point))
      (𝓝 (coordinateConjugate (0 : FiniteParameters N),
        coordinateConjugate (0 : Point))) at ht0
    rw [hz] at ht0
    exact ht0
  have hAll : ∀ᶠ u : FiniteParameters N × Point in 𝓝 0,
      (Mbar N u.1 u.2).det ≠ 0 ∧ (Mbar N u.1 u.2)⁻¹ 0 0 ≠ 0 ∧
      (Mbar N (coordinateConjugate u.1) (coordinateConjugate u.2)).det ≠ 0 ∧
      (Mbar N (coordinateConjugate u.1) (coordinateConjugate u.2))⁻¹ 0 0 ≠ 0 ∧
      SeedJetReflection (Mbar N) u ∧ SeedJetReflection (rawS N) u ∧
      SeedJetReflection (selectedSigma N) u := by
    filter_upwards [hUnits, ht.eventually hUnits] with u hu hku
    refine ⟨hu.1, hu.2, hku.1, hku.2, ?_, ?_, ?_⟩
    · exact reflection_jets (Mbar N) u (hM u)
        (fun c x => (literal_selected_seed_reflection N c x).1)
    · exact reflection_jets (rawS N) u (hS u)
        (fun c x => (literal_selected_seed_reflection N c x).2.1)
    · exact reflection_jets (selectedSigma N) u (analytic_selectedSigma N u hu.1)
        (fun c x => (literal_selected_seed_reflection N c x).2.2)
  obtain ⟨r, hr, hSubset⟩ := Metric.mem_nhds_iff.mp hAll
  exact ⟨r, hr, fun u hu => hSubset hu⟩

end ProjectiveTwistorEinsteinGerms.ActualSelectedSeedSpatialReflection


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSelectedSeedConnectionReflection

open FixedTangent PlaneWaves ComplexConjugate CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open ActualConstraintJets ActualFiniteWaveConstraintData ActualSelectedSeedReflection
open ActualPointAnalyticReflection ActualSelectedSeedSpatialReflection
open scoped BigOperators Topology
open Filter

/-- Computed actual inverse/LC fields and their first spatial-jet reflection.
No new norm or connection is defined. -/
def ConnectionJetReflection (N : Nat) (u : FiniteParameters N × Point) : Prop :=
  (∀ i j : SpatialIndex,
    AnalyticAt ℂ (fun v : FiniteParameters N × Point => (Mbar N v.1 v.2)⁻¹ i j) u) ∧
  (∀ i j : SpatialIndex,
    (Mbar N (coordinateConjugate u.1) (coordinateConjugate u.2))⁻¹ i j =
      conj ((Mbar N u.1 u.2)⁻¹ i j)) ∧
  (∀ i j k : SpatialIndex,
    AnalyticAt ℂ (fun v : FiniteParameters N × Point => connection3 (Mbar N v.1) v.2 i j k) u ∧
    connection3 (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) i j k =
      conj (connection3 (Mbar N u.1) u.2 i j k) ∧
    ∀ a : SpatialIndex,
      spatialPartial a (fun y => connection3 (Mbar N (coordinateConjugate u.1)) y i j k)
        (coordinateConjugate u.2) =
      conj (spatialPartial a (fun y => connection3 (Mbar N u.1) y i j k) u.2))

private def entryConjugate (M : SpatialMatrix) : SpatialMatrix := fun i j => conj (M i j)

private theorem entryConjugate_eq (M : SpatialMatrix) :
    entryConjugate M = M.conjTranspose.transpose := by
  ext i j
  rfl

/-- TOTAL ordinary inverse: no determinant or invertibility premise. Both
transposes cancel,so this is entry conjugation,not the Matrix adjoint. -/
private theorem total_inverse_conjugate (M : SpatialMatrix) :
    entryConjugate (M⁻¹) = (entryConjugate M)⁻¹ := by
  rw [entryConjugate_eq, entryConjugate_eq,
    Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv]

private theorem inverse_reflection (N : Nat) (c : FiniteParameters N) (x : Point) :
    (Mbar N (coordinateConjugate c) (coordinateConjugate x))⁻¹ =
      entryConjugate ((Mbar N c x)⁻¹) := by
  have hm : Mbar N (coordinateConjugate c) (coordinateConjugate x) =
      entryConjugate (Mbar N c x) := (literal_selected_seed_reflection N c x).1
  rw [hm, ← total_inverse_conjugate]

private theorem connection_reflection (N : Nat) (u : FiniteParameters N × Point)
    (hM : SeedJetReflection (Mbar N) u) (i j k : SpatialIndex) :
    connection3 (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) i j k =
      conj (connection3 (Mbar N u.1) u.2 i j k) := by
  have hLower (n : SpatialIndex) :
      spatialLowerConnection (Mbar N (coordinateConjugate u.1))
        (coordinateConjugate u.2) i j n =
      conj (spatialLowerConnection (Mbar N u.1) u.2 i j n) := by
    have hMap (A B C : ℂ) : (conj A + conj B - conj C) / 2 =
        conj ((A + B - C) / 2) := by
      simp only [map_div₀, map_sub, map_add, map_ofNat]
    have hq := congrArg₂ (fun a b : ℂ => (a - b) / 2)
      (congrArg₂ (fun a b : ℂ => a + b) ((hM j n).2.1 i) ((hM i n).2.1 j))
      ((hM i j).2.1 n)
    exact hq.trans (hMap _ _ _)
  change chartConnection (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2)
      i.succ j.succ k.succ = conj (chartConnection (Mbar N u.1) u.2 i.succ j.succ k.succ)
  rw [chartConnection_spatial_spatial_spatial, chartConnection_spatial_spatial_spatial, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  have hi := congrArg (fun M : SpatialMatrix => M k n) (inverse_reflection N u.1 u.2)
  change (Mbar N (coordinateConjugate u.1) (coordinateConjugate u.2))⁻¹ k n =
    conj ((Mbar N u.1 u.2)⁻¹ k n) at hi
  rw [hi, hLower n, map_mul]

private theorem connection_partial_reflection (N : Nat) (r : ℝ)
    (hValues : ∀ v : FiniteParameters N × Point,
      v ∈ Metric.ball (0 : FiniteParameters N × Point) r → ∀ i j k : SpatialIndex,
      connection3 (Mbar N (coordinateConjugate v.1)) (coordinateConjugate v.2) i j k =
        conj (connection3 (Mbar N v.1) v.2 i j k))
    (u : FiniteParameters N × Point) (hu : u ∈ Metric.ball 0 r)
    (i j k : SpatialIndex)
    (hAn : AnalyticAt ℂ (fun v : FiniteParameters N × Point =>
      connection3 (Mbar N v.1) v.2 i j k) u) (a : SpatialIndex) :
    spatialPartial a (fun y => connection3 (Mbar N (coordinateConjugate u.1)) y i j k)
      (coordinateConjugate u.2) =
    conj (spatialPartial a (fun y => connection3 (Mbar N u.1) y i j k) u.2) := by
  have hDouble (y : Point) : coordinateConjugate (coordinateConjugate y) = y :=
    (coordinateConjugate_involutive_and_norm (ι := Index)).1 y
  have hC : Continuous (fun y : Point => coordinateConjugate y) :=
    continuous_pi (fun b => Complex.continuous_conj.comp (continuous_apply b))
  have hPair : (u.1, coordinateConjugate (coordinateConjugate u.2)) = u := by
    rw [hDouble u.2]
  have hCont : Continuous (fun y : Point => (u.1, coordinateConjugate y)) :=
    continuous_const.prodMk hC
  have ht : Tendsto (fun y : Point => (u.1, coordinateConjugate y))
      (𝓝 (coordinateConjugate u.2)) (𝓝 u) := by
    have ht0 : Tendsto (fun y : Point => (u.1, coordinateConjugate y))
        (𝓝 (coordinateConjugate u.2))
        (𝓝 (u.1, coordinateConjugate (coordinateConjugate u.2))) :=
      (hCont.continuousAt (x := coordinateConjugate u.2)).tendsto
    simpa only [hPair] using ht0
  have he : (fun y : Point => connection3 (Mbar N (coordinateConjugate u.1)) y i j k)
      =ᶠ[𝓝 (coordinateConjugate u.2)]
        reflectField (fun y => connection3 (Mbar N u.1) y i j k) := by
    filter_upwards [ht.eventually (Metric.isOpen_ball.mem_nhds hu)] with y hy
    have h := hValues (u.1, coordinateConjugate y) hy i j k
    change connection3 (Mbar N (coordinateConjugate u.1))
      (coordinateConjugate (coordinateConjugate y)) i j k =
      conj (connection3 (Mbar N u.1) (coordinateConjugate y) i j k) at h
    rw [hDouble y] at h
    exact h
  have hJ := family_spatial_jets_of_reflection_germ
    (fun c y => connection3 (Mbar N c) y i j k)
    (fun y => connection3 (Mbar N (coordinateConjugate u.1)) y i j k)
    u.1 (coordinateConjugate u.2)
    (by simpa only [coordinateConjugate, starRingEnd_self_apply] using! hAn) he
  simpa only [coordinateConjugate, starRingEnd_self_apply] using! hJ.2.1 a

/-- N-only bridge for the SAME selected seed. The common positive original
Pi ball and both unit loci come from the actual seed construction. -/
theorem exists_joint_seed_connection_reflection_ball (N : Nat) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : FiniteParameters N × Point,
      u ∈ Metric.ball (0 : FiniteParameters N × Point) r →
      (Mbar N u.1 u.2).det ≠ 0 ∧ (Mbar N u.1 u.2)⁻¹ 0 0 ≠ 0 ∧
      (Mbar N (coordinateConjugate u.1) (coordinateConjugate u.2)).det ≠ 0 ∧
      (Mbar N (coordinateConjugate u.1) (coordinateConjugate u.2))⁻¹ 0 0 ≠ 0 ∧
      SeedJetReflection (Mbar N) u ∧ SeedJetReflection (rawS N) u ∧
      SeedJetReflection (selectedSigma N) u ∧
      ConnectionJetReflection N u := by
  obtain ⟨r, hr, hSeed⟩ := exists_joint_seed_spatial_reflection_ball N
  have hValues : ∀ v : FiniteParameters N × Point,
      v ∈ Metric.ball (0 : FiniteParameters N × Point) r → ∀ i j k : SpatialIndex,
      connection3 (Mbar N (coordinateConjugate v.1)) (coordinateConjugate v.2) i j k =
        conj (connection3 (Mbar N v.1) v.2 i j k) := by
    intro v hv i j k
    rcases hSeed v hv with ⟨_hd, _h0, _hkd, _hk0, hM, _hS, _hSigma⟩
    exact connection_reflection N v hM i j k
  refine ⟨r, hr, ?_⟩
  intro u hu
  rcases hSeed u hu with ⟨hd, h0, hkd, hk0, hM, hS, hSigma⟩
  refine ⟨hd, h0, hkd, hk0, hM, hS, hSigma, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    exact analyticAt_joint_inverse (Mbar N) (fun b c => (hM b c).1) hd i j
  · intro i j
    exact congrArg (fun M : SpatialMatrix => M i j) (inverse_reflection N u.1 u.2)
  · intro i j k
    have hAn := analyticAt_joint_connection3 (Mbar N) (fun b c => (hM b c).1) hd i j k
    exact ⟨hAn, hValues u hu i j k,
      fun a => connection_partial_reflection N r hValues u hu i j k hAn a⟩

end ProjectiveTwistorEinsteinGerms.ActualSelectedSeedConnectionReflection


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedDilationReadouts

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets OrderZeroCurvature
open GaussianCoordinateResidual ActualConstraintJets ActualGaussianFiniteCKAdapter
open ActualGaussianHolonomicity ActualGaussianSelectedNativeJetVariation
open ActualGaussianSelectedMovingFrameVariation ActualGaussianSelectedOriginSpinMark
open CoordinateMetricNegation CoordinateMetricDilationFirstBridge CoordinateMetricDilationCurvature
open MetricFrameOperations IndefiniteMetricFrame ActualTTGaussianFrameEquiv
open HighestSpinor
open scoped BigOperators Topology Matrix.Norms.Elementwise

/-- The actual dilated negative auxiliary metric, ordinary inverse and
ALL slots, in the SAME origin moving solder. Its legitimacy for that
dilated metric is proved from the origin Gram identity below. -/
def tensor (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (s : ℂ) (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (k : ℕ) (D : Fin k → Index) : Tensor := fun a b c d =>
  FrameContraction.transform (fun i => movingSolder N VG p (Pi.single i (1 : ℂ)))
    (nativeJet (metricDilation s (-(metricFamily N VG p)))
      (ordinaryInverse (metricDilation s (-(metricFamily N VG p)))) k 0)
    (Sum.elim D ![a, b, c, d])

private theorem matrix_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix Index Index ℂ} {x : E} (hM : AnalyticAt ℂ M x) (a b : Index) :
    AnalyticAt ℂ (fun y => M y a b) x := by
  let L : Matrix Index Index ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj b : (Index → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj a : Matrix Index Index ℂ →L[ℂ] (Index → ℂ))
  have h : AnalyticAt ℂ (fun y => L (M y)) x := by
    simpa only [Function.comp_apply] using! (L.analyticAt (M x)).comp (f := M) hM
  exact h

private theorem det_of_right_inverse (A B : Matrix Index Index ℂ) (h : A * B = 1) :
    A.det ≠ 0 := by
  have hd : A.det * B.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det h
  intro hz
  rw [hz, zero_mul] at hd
  exact zero_ne_one hd

private theorem transform_const_mul {k : ℕ} (A : Index → Point)
    (F : (CoordinateCovariantJets.Slots k → Index) → ℂ) (z : ℂ)
    (v : CoordinateCovariantJets.Slots k → Index) :
    FrameContraction.transform A (fun w => z * F w) v = z * FrameContraction.transform A F v := by
  unfold FrameContraction.transform
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

private theorem record_average_smul {k : ℕ} (z : ℂ) (A : HighestSpinor.Array k) :
    record (average (z • A)) = z • record (average A) := by
  funext q
  have hsum (u : HighestSpinor.Slots k → SpinIndex) (v : Fin k → SpinIndex) :
      (∑ sigma : Equiv.Perm (HighestSpinor.Slots k), ∑ tau : Equiv.Perm (Fin k),
        z * A (u ∘ sigma) (v ∘ tau)) =
        z * (∑ sigma : Equiv.Perm (HighestSpinor.Slots k), ∑ tau : Equiv.Perm (Fin k),
          A (u ∘ sigma) (v ∘ tau)) := by
    simp only [Finset.mul_sum]
  simp only [record, average, Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  ring

/-- No additional metric, inverse, native An, frame or scaling witness.
The positive common parameter ball and full-spin label come from the
SAME selected contract. All orders and the original two averages remain.
For r:Fin(N+1),the final two record terms are definitionally the original
MovingReadouts.plusRecords/minusRecords evaluated at r. -/
theorem same_selected_dilation_readouts (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ r ∧
      ∀ p ∈ Metric.ball (0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) rho,
      ∃ hD : Admissible (originGram N VG p),
      ∃ hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a,
      ∀ s : ℂ,
      let g : MetricField := -(metricFamily N VG p)
      let gs := metricDilation s g
      let MG : Matrix Index Index ℂ := Matrix.of (fun a b =>
        pair (gs 0) (S (Pi.single a (1 : ℂ))) (S (Pi.single b (1 : ℂ))))
      gs 0 = g 0 ∧ MG = originGram N VG p ∧
      (∀ u : Point, S (MetricSolder.solder MG u) = movingSolder N VG p u) ∧
      (∀ label : FullSpinGroup.Spin,
        (markedFrame N VG p hD hSym label).1 = label ∧
        (∀ t : FullSpinSolder.TensorSpace, (markedFrame N VG p hD hSym label).2 t =
          S (MetricSolder.solder MG (FullSpinGroup.vectorAction label (FullSpinSolder.tensorEquiv t)))) ∧
        ∀ t u : FullSpinSolder.TensorSpace,
          pair (gs 0) ((markedFrame N VG p hD hSym label).2 t)
            ((markedFrame N VG p hD hSym label).2 u) =
          pair FixedTangent.metric (FullSpinSolder.tensorEquiv t) (FullSpinSolder.tensorEquiv u)) ∧
      (∀ k (v : CoordinateCovariantJets.Slots k → Index),
        nativeJet gs (ordinaryInverse gs) k 0 v =
          s ^ (k + 2) * nativeJet g (ordinaryInverse g) k 0 v) ∧
      ∀ k : ℕ,
      let AP : HighestSpinor.Array k := fun u v =>
        readPlus (tensor N VG s p k (fun i => (u (.inl i), v i)))
          (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))
      let AM : HighestSpinor.Array k := fun u v =>
        readMinus (tensor N VG s p k (fun i => (v i, u (.inl i))))
          (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))
      (∀ D : Fin k → Index, tensor N VG s p k D =
        s ^ (k + 2) • ActualGaussianSelectedMovingReadouts.tensor N VG p k D) ∧
      AP = s ^ (k + 2) • ActualGaussianSelectedMovingReadouts.plusArray N VG p k ∧
      AM = s ^ (k + 2) • ActualGaussianSelectedMovingReadouts.minusArray N VG p k ∧
      record (average AP) = s ^ (k + 2) •
        record (average (ActualGaussianSelectedMovingReadouts.plusArray N VG p k)) ∧
      record (average AM) = s ^ (k + 2) •
        record (average (ActualGaussianSelectedMovingReadouts.minusArray N VG p k)) := by
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let P := Parameter q
  let gamma := recoveredGamma (actualFamily q 0 VG)
  obtain ⟨hInput, _⟩ := ActualGaussianSelectedMetricVariation.same_selected_metric_inverse_variation
    N rB VC r VG hr hContract (0 : ActualFiniteWaveConstraintData.FiniteParameters N)
  obtain ⟨_, _, rho, hrho, hrhor, hMark⟩ :=
    same_selected_origin_full_spin_mark N rB VC r VG hr hContract
  refine ⟨rho, hrho, hrhor, ?_⟩
  intro p hp
  have hpR : p ∈ Metric.ball (0 : P) r := lt_of_lt_of_le hp hrhor
  have hpNorm : ‖p‖ < r := by
    simpa only [Metric.mem_ball, dist_zero_right] using hpR
  have hpBall : (p, (0 : Point)) ∈ Metric.ball (0 : CoefficientBase P) r := by
    rw [Metric.mem_ball, dist_zero_right]
    change max ‖p‖ ‖(0 : Point)‖ < r
    simpa only [norm_zero, max_eq_left (norm_nonneg p)] using hpNorm
  have hb := hInput (p, (0 : Point)) hpBall
  have hJoint : AnalyticAt ℂ
      (fun z : CoefficientBase P => metricFamily N VG z.1 z.2) (p, (0 : Point)) := by
    simpa only [metricFamily] using! hb.2.2.1
  have hMetric : AnalyticAt ℂ (metricFamily N VG p) (0 : Point) := by
    simpa only [Function.comp_apply] using!
      hJoint.comp (f := fun x : Point => (p, x)) (analyticAt_const.prod analyticAt_id)
  let g : MetricField := -(metricFamily N VG p)
  have hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (0 : Point) := by
    intro a b
    simpa only [g, Pi.neg_apply, Matrix.neg_apply] using! (matrix_entry hMetric a b).neg
  have hProd : metricFamily N VG p 0 * GaussianCoordinateResidual.inverse (gamma p) 0 = 1 := by
    simpa only [metricFamily, gamma] using! hb.2.2.2.2.1
  have hNegProd : g 0 * (-GaussianCoordinateResidual.inverse (gamma p) 0) = 1 := by
    simpa only [g, Pi.neg_apply, neg_mul_neg] using! hProd
  have hd : (g 0).det ≠ 0 := det_of_right_inverse _ _ hNegProd
  obtain ⟨hD, hSym, hLabel, hSolder, _hTmul, hPair, _hAn, _hFibre, _hCentral, _hDistinct⟩ := hMark p hp
  refine ⟨hD, hSym, ?_⟩
  intro s
  let gs := metricDilation s g
  let MG : Matrix Index Index ℂ := Matrix.of (fun a b =>
    pair (gs 0) (S (Pi.single a (1 : ℂ))) (S (Pi.single b (1 : ℂ))))
  have h0 : gs 0 = g 0 := (CoordinateMetricDilationFirstBridge.origin_data s g).1
  have hMG : MG = originGram N VG p := by
    change Matrix.of (fun a b => pair (gs 0) (S (Pi.single a (1 : ℂ)))
      (S (Pi.single b (1 : ℂ)))) = _
    rw [h0]
    rfl
  have hN (k : ℕ) (v : CoordinateCovariantJets.Slots k → Index) :
      nativeJet gs (ordinaryInverse gs) k 0 v = s ^ (k + 2) * nativeJet g (ordinaryInverse g) k 0 v := by
    have hAll := actual_geometry_dilation s g 0
      (by simpa only [smul_zero] using hg) (by simpa only [smul_zero] using hd)
    simpa only [smul_zero] using! hAll.2.2.2.2.2.2 k v
  refine ⟨h0, hMG, ?_, ?_, hN, ?_⟩
  · intro u
    change S (MetricSolder.solder MG u) = movingSolder N VG p u
    rw [hMG]
    rfl
  · intro label
    refine ⟨hLabel label, ?_, ?_⟩
    · intro t
      change (markedFrame N VG p hD hSym label).2 t =
        S (MetricSolder.solder MG
          (FullSpinGroup.vectorAction label (FullSpinSolder.tensorEquiv t)))
      rw [hMG]
      exact hSolder label t
    · intro t u
      change pair (gs 0) ((markedFrame N VG p hD hSym label).2 t)
        ((markedFrame N VG p hD hSym label).2 u) =
        pair FixedTangent.metric (FullSpinSolder.tensorEquiv t) (FullSpinSolder.tensorEquiv u)
      rw [h0]
      exact hPair label t u
  · intro k
    have hT (D : Fin k → Index) : tensor N VG s p k D =
        s ^ (k + 2) • ActualGaussianSelectedMovingReadouts.tensor N VG p k D := by
      have hNF : nativeJet gs (ordinaryInverse gs) k 0 =
          fun v => s ^ (k + 2) * nativeJet g (ordinaryInverse g) k 0 v := funext (hN k)
      funext a b c d
      change FrameContraction.transform
          (fun i => movingSolder N VG p (Pi.single i (1 : ℂ)))
          (nativeJet gs (ordinaryInverse gs) k 0) (Sum.elim D ![a,b,c,d]) =
        s ^ (k + 2) * FrameContraction.transform
          (fun i => movingSolder N VG p (Pi.single i (1 : ℂ)))
          (nativeJet g (ordinaryInverse g) k 0) (Sum.elim D ![a,b,c,d])
      rw [hNF]
      exact transform_const_mul _ _ _ _
    have hP : (fun (u : HighestSpinor.Slots k → SpinIndex) (v : Fin k → SpinIndex) =>
        readPlus (tensor N VG s p k (fun i => (u (.inl i), v i)))
          (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))) =
        s ^ (k + 2) • ActualGaussianSelectedMovingReadouts.plusArray N VG p k := by
      funext u v
      change readPlus (tensor N VG s p k (fun i => (u (.inl i), v i))) _ _ _ _ =
        s ^ (k + 2) * readPlus (ActualGaussianSelectedMovingReadouts.tensor N VG p k
          (fun i => (u (.inl i), v i))) _ _ _ _
      rw [hT]
      simpa only [smul_eq_mul] using!
        (FiniteWaveReadouts.readPlusLinear (u (.inr 0)) (u (.inr 1))
          (u (.inr 2)) (u (.inr 3))).map_smul (s ^ (k + 2))
            (ActualGaussianSelectedMovingReadouts.tensor N VG p k (fun i => (u (.inl i), v i)))
    have hM : (fun (u : HighestSpinor.Slots k → SpinIndex) (v : Fin k → SpinIndex) =>
        readMinus (tensor N VG s p k (fun i => (v i, u (.inl i))))
          (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))) =
        s ^ (k + 2) • ActualGaussianSelectedMovingReadouts.minusArray N VG p k := by
      funext u v
      change readMinus (tensor N VG s p k (fun i => (v i, u (.inl i)))) _ _ _ _ =
        s ^ (k + 2) * readMinus (ActualGaussianSelectedMovingReadouts.tensor N VG p k
          (fun i => (v i, u (.inl i)))) _ _ _ _
      rw [hT]
      simpa only [smul_eq_mul] using!
        (FiniteWaveReadouts.readMinusLinear (u (.inr 0)) (u (.inr 1))
          (u (.inr 2)) (u (.inr 3))).map_smul (s ^ (k + 2))
            (ActualGaussianSelectedMovingReadouts.tensor N VG p k (fun i => (v i, u (.inl i))))
    refine ⟨hT, hP, hM, ?_, ?_⟩
    · rw [hP]
      exact record_average_smul _ _
    · rw [hM]
      exact record_average_smul _ _

end ProjectiveTwistorEinsteinGerms.ActualGaussianSelectedDilationReadouts
set_option Elab.async false



set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSelectedSeedScalarDivergenceReflection

open FixedTangent PlaneWaves ComplexConjugate CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection GaussianSpatialEvolution
open ActualConstraintPrincipal ActualConstraintJets ActualScalarConstraintNormal
open ActualFiniteWaveConstraintData ActualSelectedSeedReflection
open ActualSelectedSeedSpatialReflection ActualSelectedSeedConnectionReflection
open scoped BigOperators Topology

/-- The SAME actual scalar curvature and raised divergence of selectedSigma,
including their derived joint analyticity on the actual unit locus. -/
def ScalarDivergenceReflection (N : Nat) (u : FiniteParameters N × Point) : Prop :=
  AnalyticAt ℂ (fun v : FiniteParameters N × Point => spatialScalar (Mbar N v.1) v.2) u ∧
  spatialScalar (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) =
    conj (spatialScalar (Mbar N u.1) u.2) ∧
  ∀ i : SpatialIndex,
    AnalyticAt ℂ (fun v : FiniteParameters N × Point =>
      raisedDivTensor (Mbar N v.1) (selectedSigma N v.1) v.2 i) u ∧
    raisedDivTensor (Mbar N (coordinateConjugate u.1))
      (selectedSigma N (coordinateConjugate u.1)) (coordinateConjugate u.2) i =
    conj (raisedDivTensor (Mbar N u.1) (selectedSigma N u.1) u.2 i)

private theorem curvature_reflection (N : Nat) (u : FiniteParameters N × Point)
    (hC : ConnectionJetReflection N u) (a b c d : SpatialIndex) :
    spatialRaisedCurvature (Mbar N (coordinateConjugate u.1))
      (coordinateConjugate u.2) a b c d =
    conj (spatialRaisedCurvature (Mbar N u.1) u.2 a b c d) := by
  change spatialPartial a (fun y => connection3 (Mbar N (coordinateConjugate u.1)) y b c d)
      (coordinateConjugate u.2) -
    spatialPartial b (fun y => connection3 (Mbar N (coordinateConjugate u.1)) y a c d)
      (coordinateConjugate u.2) +
    (∑ n : SpatialIndex,
      (connection3 (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) a n d *
          connection3 (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) b c n -
        connection3 (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) b n d *
          connection3 (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) a c n)) =
    conj (spatialPartial a (fun y => connection3 (Mbar N u.1) y b c d) u.2 -
      spatialPartial b (fun y => connection3 (Mbar N u.1) y a c d) u.2 +
      (∑ n : SpatialIndex,
        (connection3 (Mbar N u.1) u.2 a n d * connection3 (Mbar N u.1) u.2 b c n -
          connection3 (Mbar N u.1) u.2 b n d * connection3 (Mbar N u.1) u.2 a c n)))
  simp only [map_add, map_sub, map_sum, map_mul]
  rw [(hC.2.2 b c d).2.2 a, (hC.2.2 a c d).2.2 b]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [(hC.2.2 a n d).2.1, (hC.2.2 b c n).2.1,
    (hC.2.2 b n d).2.1, (hC.2.2 a c n).2.1]

private theorem ricci_reflection (N : Nat) (u : FiniteParameters N × Point)
    (hC : ConnectionJetReflection N u) (i j : SpatialIndex) :
    spatialRic (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) i j =
      conj (spatialRic (Mbar N u.1) u.2 i j) := by
  unfold spatialRic
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact curvature_reflection N u hC a i j a

private theorem scalar_reflection (N : Nat) (u : FiniteParameters N × Point)
    (hC : ConnectionJetReflection N u) :
    spatialScalar (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) =
      conj (spatialScalar (Mbar N u.1) u.2) := by
  unfold spatialScalar
  simp only [map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hC.2.1 i j, ricci_reflection N u hC i j]

private theorem covariantSigma_reflection (N : Nat) (u : FiniteParameters N × Point)
    (hC : ConnectionJetReflection N u) (hSigma : SeedJetReflection (selectedSigma N) u)
    (b c a : SpatialIndex) :
    covariantTwo (Mbar N (coordinateConjugate u.1))
      (selectedSigma N (coordinateConjugate u.1)) (coordinateConjugate u.2) b c a =
    conj (covariantTwo (Mbar N u.1) (selectedSigma N u.1) u.2 b c a) := by
  have hV (i j : SpatialIndex) :
      selectedSigma N (coordinateConjugate u.1) (coordinateConjugate u.2) i j =
        conj (selectedSigma N u.1 u.2 i j) :=
    congrArg (fun M : SpatialMatrix => M i j)
      (literal_selected_seed_reflection N u.1 u.2).2.2
  have hLeft :
      (∑ k : SpatialIndex,
        (connection3 (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) b c k *
          selectedSigma N (coordinateConjugate u.1) (coordinateConjugate u.2) k a)) =
      conj (∑ k : SpatialIndex,
        (connection3 (Mbar N u.1) u.2 b c k * selectedSigma N u.1 u.2 k a)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [(hC.2.2 b c k).2.1, hV k a, map_mul]
  have hRight :
      (∑ k : SpatialIndex,
        (connection3 (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) b a k *
          selectedSigma N (coordinateConjugate u.1) (coordinateConjugate u.2) c k)) =
      conj (∑ k : SpatialIndex,
        (connection3 (Mbar N u.1) u.2 b a k * selectedSigma N u.1 u.2 c k)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [(hC.2.2 b a k).2.1, hV c k, map_mul]
  unfold covariantTwo
  rw [(hSigma c a).2.1 b, hLeft, hRight, map_sub, map_sub]

private theorem divergence_reflection (N : Nat) (u : FiniteParameters N × Point)
    (hC : ConnectionJetReflection N u) (hSigma : SeedJetReflection (selectedSigma N) u)
    (i : SpatialIndex) :
    raisedDivTensor (Mbar N (coordinateConjugate u.1))
      (selectedSigma N (coordinateConjugate u.1)) (coordinateConjugate u.2) i =
    conj (raisedDivTensor (Mbar N u.1) (selectedSigma N u.1) u.2 i) := by
  unfold raisedDivTensor
  simp only [map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [hC.2.1 i a, hC.2.1 b c, covariantSigma_reflection N u hC hSigma b c a]

/-- One N-only construction retaining the SAME positive original Pi ball,
both unit loci and all preceding actual seed/inverse/connection jet data. -/
theorem exists_joint_seed_scalar_divergence_reflection_ball (N : Nat) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : FiniteParameters N × Point,
      u ∈ Metric.ball (0 : FiniteParameters N × Point) r →
      (Mbar N u.1 u.2).det ≠ 0 ∧ (Mbar N u.1 u.2)⁻¹ 0 0 ≠ 0 ∧
      (Mbar N (coordinateConjugate u.1) (coordinateConjugate u.2)).det ≠ 0 ∧
      (Mbar N (coordinateConjugate u.1) (coordinateConjugate u.2))⁻¹ 0 0 ≠ 0 ∧
      SeedJetReflection (Mbar N) u ∧ SeedJetReflection (rawS N) u ∧
      SeedJetReflection (selectedSigma N) u ∧ ConnectionJetReflection N u ∧
      ScalarDivergenceReflection N u := by
  obtain ⟨r, hr, hData⟩ := exists_joint_seed_connection_reflection_ball N
  refine ⟨r, hr, ?_⟩
  intro u hu
  rcases hData u hu with ⟨hd, h0, hkd, hk0, hM, hS, hSigma, hC⟩
  refine ⟨hd, h0, hkd, hk0, hM, hS, hSigma, hC, ?_⟩
  refine ⟨?_, scalar_reflection N u hC, ?_⟩
  · exact analyticAt_joint_spatialScalar (Mbar N) (fun i j => (hM i j).1) hd
  · intro i
    exact ⟨analyticAt_joint_raisedDivTensor (Mbar N) (selectedSigma N)
      (fun a b => (hM a b).1) hd (fun a b => (hSigma a b).1) i,
      divergence_reflection N u hC hSigma i⟩

end ProjectiveTwistorEinsteinGerms.ActualSelectedSeedScalarDivergenceReflection


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSelectedNativeSourceReflection

open FixedTangent PlaneWaves ComplexConjugate CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open ActualConstraintJets ActualScalarConstraintNormal ActualConstraintFirstOrderSystem
open ActualConstraintFiniteCKAdapter ActualConstraintGradientLinearData
open ActualConstraintFiniteParameterChart ActualConstraintAnalyticExistence
open ActualFiniteWaveConstraintData ActualSelectedSeedReflection ActualPointAnalyticReflection
open ActualSelectedSeedSpatialReflection ActualSelectedSeedConnectionReflection
open ActualSelectedSeedScalarDivergenceReflection
open scoped BigOperators Topology
open Filter

private def GeometryAt (N : Nat) (u : FiniteParameters N × Point) : Prop :=
  SeedJetReflection (Mbar N) u ∧ SeedJetReflection (selectedSigma N) u ∧
    ConnectionJetReflection N u ∧ ScalarDivergenceReflection N u

private def OperatorAt (N : Nat) (u : FiniteParameters N × Point) : Prop :=
  (∀ i j k, L0 (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) i j k =
    conj (L0 (Mbar N u.1) u.2 i j k)) ∧
  (∀ b i j k,
    spatialPartial b (fun y => L0 (Mbar N (coordinateConjugate u.1)) y i j k)
      (coordinateConjugate u.2) =
    conj (spatialPartial b (fun y => L0 (Mbar N u.1) y i j k) u.2)) ∧
  (∀ i j a k, L1 (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) i j a k =
    conj (L1 (Mbar N u.1) u.2 i j a k)) ∧
  (∀ b i j a k,
    spatialPartial b (fun y => L1 (Mbar N (coordinateConjugate u.1)) y i j a k)
      (coordinateConjugate u.2) =
    conj (spatialPartial b (fun y => L1 (Mbar N u.1) y i j a k) u.2))

private theorem coefficient_values (N : Nat) (u : FiniteParameters N × Point)
    (h : GeometryAt N u) :
    (∀ i j k, L0 (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) i j k =
      conj (L0 (Mbar N u.1) u.2 i j k)) ∧
    (∀ i j a k, L1 (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) i j a k =
      conj (L1 (Mbar N u.1) u.2 i j a k)) := by
  have hV (i j : SpatialIndex) := congrArg (fun M : SpatialMatrix => M i j)
    (literal_selected_seed_reflection N u.1 u.2).1
  have hF (a i j : SpatialIndex) := (h.1 i j).2.1 a
  have hG (i j k : SpatialIndex) := (h.2.2.1.2.2 i j k).2.1
  constructor
  · intro i j k
    simp only [L0, lowerCoefficient, traceCoefficient, hF, hG, hV,
      map_sub, map_add, map_mul, map_sum, map_div₀, map_ofNat]
  · intro i j a k
    by_cases hia : i = a <;> by_cases hja : j = a <;> by_cases hka : k = a <;>
      simp only [L1, hV, hia, hja, hka, ite_true, ite_false,
        map_add, map_sub, map_mul, map_div₀, map_ofNat, map_zero, map_one]

private theorem first_from_joint_germ (N : Nat) (r : ℝ)
    (F : FiniteParameters N → Point → ℂ)
    (hV : ∀ v : FiniteParameters N × Point, v ∈ Metric.ball 0 r →
      F (coordinateConjugate v.1) (coordinateConjugate v.2) = conj (F v.1 v.2))
    (u : FiniteParameters N × Point) (hu : u ∈ Metric.ball 0 r)
    (hAn : AnalyticAt ℂ (fun v : FiniteParameters N × Point => F v.1 v.2) u)
    (a : SpatialIndex) :
    spatialPartial a (F (coordinateConjugate u.1)) (coordinateConjugate u.2) =
      conj (spatialPartial a (F u.1) u.2) := by
  have hDouble (y : Point) : coordinateConjugate (coordinateConjugate y) = y :=
    (coordinateConjugate_involutive_and_norm (ι := Index)).1 y
  have hPair : (u.1, coordinateConjugate (coordinateConjugate u.2)) = u := by
    rw [hDouble u.2]
  have hCont : Continuous (fun y : Point => (u.1, coordinateConjugate y)) :=
    continuous_const.prodMk (continuous_pi
      (fun i => Complex.continuous_conj.comp (continuous_apply i)))
  have ht : Tendsto (fun y : Point => (u.1, coordinateConjugate y))
      (𝓝 (coordinateConjugate u.2)) (𝓝 u) := by
    have ht0 := (hCont.continuousAt (x := coordinateConjugate u.2)).tendsto
    simpa only [hPair] using ht0
  have he : F (coordinateConjugate u.1) =ᶠ[𝓝 (coordinateConjugate u.2)]
      reflectField (F u.1) := by
    filter_upwards [ht.eventually (Metric.isOpen_ball.mem_nhds hu)] with y hy
    have hv := hV (u.1, coordinateConjugate y) hy
    change F (coordinateConjugate u.1) (coordinateConjugate (coordinateConjugate y)) =
      conj (F u.1 (coordinateConjugate y)) at hv
    rw [hDouble y] at hv
    exact hv
  have hJ := family_spatial_jets_of_reflection_germ F (F (coordinateConjugate u.1))
    u.1 (coordinateConjugate u.2)
    (by simpa only [coordinateConjugate, starRingEnd_self_apply] using! hAn) he
  simpa only [coordinateConjugate, starRingEnd_self_apply] using! hJ.2.1 a

private theorem operator_at (N : Nat) (r : ℝ)
    (hGeom : ∀ v : FiniteParameters N × Point, v ∈ Metric.ball 0 r → GeometryAt N v)
    (hDet : ∀ v : FiniteParameters N × Point, v ∈ Metric.ball 0 r → (Mbar N v.1 v.2).det ≠ 0)
    (u : FiniteParameters N × Point) (hu : u ∈ Metric.ball 0 r) : OperatorAt N u := by
  have h := hGeom u hu
  have hM := fun i j => (h.1 i j).1
  refine ⟨(coefficient_values N u h).1, ?_, (coefficient_values N u h).2, ?_⟩
  · intro b i j k
    exact first_from_joint_germ N r (fun c x => L0 (Mbar N c) x i j k)
      (fun v hv => (coefficient_values N v (hGeom v hv)).1 i j k) u hu
      (analyticAt_joint_L0 (Mbar N) hM (hDet u hu) i j k) b
  · intro b i j a k
    exact first_from_joint_germ N r (fun c x => L1 (Mbar N c) x i j a k)
      (fun v hv => (coefficient_values N v (hGeom v hv)).2 i j a k) u hu
      (analyticAt_joint_L1 (Mbar N) hM i j a k) b

private def cFull (J : FullVectorJet) : FullVectorJet := fun a k => conj (J a k)
private def cVector (J : VectorJet) : VectorJet := fun a k => conj (J a k)
private def cState (U : State) : State := fun a k => conj (U a k)
private def cPayload (Z : Payload) : Payload := (cState Z.1, fun a => cState (Z.2 a))
private def cFinite (W : FinitePayload) : FinitePayload :=
  (coordinateConjugate W.1, fun a => coordinateConjugate (W.2 a))

private theorem zeroNormal_conjugate (J : VectorJet) :
    zeroNormal (cVector J) = cFull (zeroNormal J) := by
  classical
  funext a k
  by_cases h : a = normal2 <;> simp [zeroNormal, insertNormal, cVector, cFull, h]

private theorem zeroScalar_conjugate (J : ScalarJet) :
    zeroScalarNormal (coordinateConjugate J) = coordinateConjugate (zeroScalarNormal J) := by
  classical
  funext a
  by_cases h : a = normal2 <;> simp [zeroScalarNormal, insertScalarNormal, coordinateConjugate, h]

private theorem LJet_conjugate (N : Nat) (u : FiniteParameters N × Point)
    (hO : OperatorAt N u) (J : FullVectorJet) (i j : SpatialIndex) :
    LJet (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) (cFull J) i j =
      conj (LJet (Mbar N u.1) u.2 J i j) := by
  simp only [LJet, cFull, hO.1, hO.2.2.1, map_add, map_sum, map_mul]

private theorem partialLJet_conjugate (N : Nat) (u : FiniteParameters N × Point)
    (hO : OperatorAt N u) (J : FullVectorJet) (b i j : SpatialIndex) :
    partialLJet (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) (cFull J) b i j =
      conj (partialLJet (Mbar N u.1) u.2 J b i j) := by
  simp only [partialLJet, cFull, hO.1, hO.2.1, hO.2.2.1, hO.2.2.2,
    map_add, map_sum, map_mul]

private theorem OpJet_conjugate (N : Nat) (u : FiniteParameters N × Point)
    (h : GeometryAt N u) (hO : OperatorAt N u) (J : FullVectorJet) (i : SpatialIndex) :
    OpJet (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) (cFull J) i =
      conj (OpJet (Mbar N u.1) u.2 J i) := by
  have hi (a b : SpatialIndex) := h.2.2.1.2.1 a b
  have hg (a b c : SpatialIndex) := (h.2.2.1.2.2 a b c).2.1
  simp only [OpJet, hi, hg, LJet_conjugate N u hO, partialLJet_conjugate N u hO,
    map_sum, map_sub, map_mul]

private theorem vectorRhs_conjugate (N : Nat) (u : FiniteParameters N × Point)
    (h : GeometryAt N u) (hO : OperatorAt N u) (J : VectorJet) (i : SpatialIndex) :
    vectorConstraintRhs (Mbar N (coordinateConjugate u.1))
      (selectedSigma N (coordinateConjugate u.1)) (coordinateConjugate u.2) (cVector J) i =
    conj (vectorConstraintRhs (Mbar N u.1) (selectedSigma N u.1) u.2 J i) := by
  have hi (a b : SpatialIndex) := h.2.2.1.2.1 a b
  have hn (a b : SpatialIndex) :
      vectorNormalInverse ((Mbar N (coordinateConjugate u.1) (coordinateConjugate u.2))⁻¹) a b =
      conj (vectorNormalInverse ((Mbar N u.1 u.2)⁻¹) a b) := by
    have hDelta (a b : SpatialIndex) :
        conj (if a = b then (1 : ℂ) else 0) = if a = b then (1 : ℂ) else 0 := by
      by_cases hab : a = b <;> simp only [hab, ite_true, ite_false, map_one, map_zero]
    simp only [vectorNormalInverse, hi, map_sub, map_mul, map_inv₀, map_pow,
      map_div₀, map_ofNat, map_one, hDelta]
  have hr (k : SpatialIndex) :
      Remainder (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2) (cVector J) k =
        conj (Remainder (Mbar N u.1) u.2 J k) := by
    unfold Remainder
    rw [zeroNormal_conjugate]
    exact OpJet_conjugate N u h hO (zeroNormal J) k
  have hd (k : SpatialIndex) := (h.2.2.2.2.2 k).2
  simp only [vectorConstraintRhs, vectorNormalJetRhs, Matrix.mulVec, dotProduct,
    Pi.sub_apply, Pi.neg_apply, hn, hr, hd, map_sum, map_mul, map_sub, map_neg]

private theorem scalarRhs_conjugate (N : Nat) (u : FiniteParameters N × Point)
    (h : GeometryAt N u) (hO : OperatorAt N u) (Lambda : ℂ) (JX : VectorJet) (Jphi : ScalarJet) :
    scalarConstraintRhs (Mbar N (coordinateConjugate u.1))
      (selectedSigma N (coordinateConjugate u.1)) (conj Lambda) (coordinateConjugate u.2)
      (cVector JX) (coordinateConjugate Jphi) =
    conj (scalarConstraintRhs (Mbar N u.1) (selectedSigma N u.1) Lambda u.2 JX Jphi) := by
  have hi (a b : SpatialIndex) := h.2.2.1.2.1 a b
  have hg (a b c : SpatialIndex) := (h.2.2.1.2.2 a b c).2.1
  have hs (a b : SpatialIndex) := congrArg (fun M : SpatialMatrix => M a b)
    (literal_selected_seed_reflection N u.1 u.2).2.2
  have ht (a b : SpatialIndex) :
      tensorJet (Mbar N (coordinateConjugate u.1)) (selectedSigma N (coordinateConjugate u.1))
        (coordinateConjugate u.2) (cVector JX) a b =
      conj (tensorJet (Mbar N u.1) (selectedSigma N u.1) u.2 JX a b) := by
    simp only [tensorJet, zeroNormal_conjugate, hs, LJet_conjugate N u hO, map_add]
  have hq : QJet (Mbar N (coordinateConjugate u.1)) (selectedSigma N (coordinateConjugate u.1))
      (coordinateConjugate u.2) (cVector JX) =
      conj (QJet (Mbar N u.1) (selectedSigma N u.1) u.2 JX) := by
    simp only [QJet, bilinearSquare, hi, ht, map_sum, map_mul]
  have hphi : scalarValue (coordinateConjugate Jphi) = conj (scalarValue Jphi) := by
    simp only [scalarValue, zeroScalar_conjugate, coordinateConjugate]
  have htan : scalarTangential (Mbar N (coordinateConjugate u.1)) (coordinateConjugate u.2)
      (coordinateConjugate Jphi) = conj (scalarTangential (Mbar N u.1) u.2 Jphi) := by
    simp only [scalarTangential, LaplacianJet, zeroScalar_conjugate, coordinateConjugate,
      hi, hg, map_sum, map_mul, map_sub]
  have hR := h.2.2.2.2.1
  simp [scalarConstraintRhs, scalarNormalRhs, scalarPotential, hi, hR, hq, hphi, htan, map_ofNat]

private theorem secondCoordinate_conjugate (Z : Payload) (a b : SpatialIndex) (c : Component) :
    secondCoordinate a b c (cPayload Z) = conj (secondCoordinate a b c Z) := by
  refine Fin.cases ?_ (fun a => ?_) a
  · refine Fin.cases ?_ (fun b => ?_) b
    · change (0 : ℂ) = conj (0 : ℂ)
      exact (map_zero (starRingEnd ℂ)).symm
    · rfl
  · rfl

private theorem jetCoordinate_conjugate (Z : Payload) (alpha : Full2Finite) (c : Component) :
    jetCoordinate alpha c (cPayload Z) = conj (jetCoordinate alpha c Z) := by
  cases hw : derivativeWord alpha with
  | nil => simp [jetCoordinate, hw, stateCoordinate, cPayload, cState]
  | cons a w =>
    cases w with
    | nil => simp [jetCoordinate, hw, stateCoordinate, cPayload, cState]
    | cons b w =>
      cases w with
      | nil => simpa only [jetCoordinate, hw] using secondCoordinate_conjugate Z a b c
      | cons d w => simp [jetCoordinate, hw]

private theorem vectorJet_conjugate (Z : Payload) : vectorJet (cPayload Z) = cVector (vectorJet Z) := by
  funext a k
  change jetCoordinate a.1 (.inl k) (cPayload Z) = conj (jetCoordinate a.1 (.inl k) Z)
  exact jetCoordinate_conjugate Z a.1 (.inl k)

private theorem phiJet_conjugate (Z : Payload) : phiJet (cPayload Z) = coordinateConjugate (phiJet Z) := by
  funext a
  change jetCoordinate a.1 (.inr ()) (cPayload Z) = conj (jetCoordinate a.1 (.inr ()) Z)
  exact jetCoordinate_conjugate Z a.1 (.inr ())

private theorem rhs_conjugate (N : Nat) (u : FiniteParameters N × Point)
    (h : GeometryAt N u) (hO : OperatorAt N u) (Lambda : ℂ) (Z : Payload) :
    rhs (Mbar N (coordinateConjugate u.1)) (selectedSigma N (coordinateConjugate u.1))
      (conj Lambda) (coordinateConjugate u.2) (cPayload Z) =
    cState (rhs (Mbar N u.1) (selectedSigma N u.1) Lambda u.2 Z) := by
  have hn (c : Component) :
      normalRhs (Mbar N (coordinateConjugate u.1)) (selectedSigma N (coordinateConjugate u.1))
        (conj Lambda) (coordinateConjugate u.2) (cPayload Z) c =
      conj (normalRhs (Mbar N u.1) (selectedSigma N u.1) Lambda u.2 Z c) := by
    cases c with
    | inl k => simpa only [normalRhs, vectorJet_conjugate] using!
        vectorRhs_conjugate N u h hO (vectorJet Z) k
    | inr k => cases k; simpa only [normalRhs, vectorJet_conjugate,
        phiJet_conjugate] using! scalarRhs_conjugate N u h hO Lambda (vectorJet Z) (phiJet Z)
  funext row c
  cases row with
  | none => rfl
  | some a =>
    refine Fin.cases ?_ (fun b => ?_) a
    · exact hn c
    · rfl

private def cCK (q : Nat) (v : CKBase (Fin q → ℂ)) : CKBase (Fin q → ℂ) :=
  ((coordinateConjugate v.1.1, conj v.1.2), (conj v.2.1, coordinateConjugate v.2.2))

private def cSource (q : Nat) (s : ActualSource q) : ActualSource q :=
  ((cCK q s.1.1, conj s.1.2), coordinateConjugate s.2)

private theorem ckPoint_conjugate (t z : ℂ) (y : TangentPoint) :
    ckPoint (conj t) (conj z) (coordinateConjugate y) = coordinateConjugate (ckPoint t z y) := by
  change ckPoint (star t) (star z) (star y) = star (ckPoint t z y)
  exact ActualConstraintChartConjugation.ckPoint_conjugate t z y

private theorem encode_conjugate (U : State) :
    stateIsometry (cState U) = coordinateConjugate (stateIsometry U) := by
  funext j
  rfl

private theorem decode_conjugate (W : FinitePayload) :
    decodePayloadCLM (cFinite W) = cPayload (decodePayloadCLM W) := by
  apply Prod.ext
  · funext row c
    rfl
  · funext a row c
    rfl

private theorem cState_add (U V : State) : cState (U + V) = cState U + cState V := by
  funext row c
  exact map_add (starRingEnd ℂ) (U row c) (V row c)

private theorem tangent_unit (q : Nat) (v : CKBase (Fin q → ℂ)) :
    tangentDerivative (extendProfile (unitProfile (Fin q → ℂ))) v = 0 := by
  have he : extendProfile (unitProfile (Fin q → ℂ)) =
      (fun _ : CKBase (Fin q → ℂ) => unitProfile (Fin q → ℂ) ((0, 0), 0)) := rfl
  rw [he]
  funext a
  simp [tangentDerivative]

private theorem unit_conjugate (q : Nat) (v : CKBase (Fin q → ℂ)) :
    cState (extendProfile (unitProfile (Fin q → ℂ)) v) =
      extendProfile (unitProfile (Fin q → ℂ)) (cCK q v) := by
  funext row c
  cases row <;> cases c <;> simp [cState, extendProfile, unitProfile]

private theorem shifted_payload_conjugate (q : Nat) (v : CKBase (Fin q → ℂ)) (W : FinitePayload) :
    (extendProfile (unitProfile (Fin q → ℂ)) (cCK q v) + (decodePayloadCLM (cFinite W)).1,
      tangentDerivative (extendProfile (unitProfile (Fin q → ℂ))) (cCK q v) +
        (decodePayloadCLM (cFinite W)).2) =
    cPayload (extendProfile (unitProfile (Fin q → ℂ)) v + (decodePayloadCLM W).1,
      tangentDerivative (extendProfile (unitProfile (Fin q → ℂ))) v + (decodePayloadCLM W).2) := by
  simp only [decode_conjugate, tangent_unit, zero_add]
  apply Prod.ext
  · change extendProfile (unitProfile (Fin q → ℂ)) (cCK q v) + cState (decodePayloadCLM W).1 =
      cState (extendProfile (unitProfile (Fin q → ℂ)) v + (decodePayloadCLM W).1)
    rw [cState_add, unit_conjugate]
  · rfl

private theorem finite_shifted_conjugate (N : Nat) (v : CKBase (FiniteParameters N))
    (h : GeometryAt N (chartCoefficientCLM v))
    (hO : OperatorAt N (chartCoefficientCLM v)) (Lambda : ℂ) (W : FinitePayload) :
    finiteShiftedRhs (Mbar N) (selectedSigma N) (conj Lambda) (unitProfile (FiniteParameters N))
      (cCK (parameterCount N) v) (cFinite W) =
    coordinateConjugate (finiteShiftedRhs (Mbar N) (selectedSigma N) Lambda
      (unitProfile (FiniteParameters N)) v W) := by
  let Z : Payload :=
    (extendProfile (unitProfile (FiniteParameters N)) v + (decodePayloadCLM W).1,
      tangentDerivative (extendProfile (unitProfile (FiniteParameters N))) v + (decodePayloadCLM W).2)
  have hR := rhs_conjugate N (chartCoefficientCLM v) h hO Lambda Z
  calc
    _ = stateIsometry (rhs (Mbar N (coordinateConjugate v.1.1))
        (selectedSigma N (coordinateConjugate v.1.1)) (conj Lambda)
        (coordinateConjugate (ckPoint v.1.2 v.2.1 v.2.2)) (cPayload Z)) := by
      unfold finiteShiftedRhs shiftedRhs
      rw [shifted_payload_conjugate]
      change stateIsometry (rhs _ _ _
        (ckPoint (conj v.1.2) (conj v.2.1) (coordinateConjugate v.2.2)) _) = _
      rw [ckPoint_conjugate]
      rfl
    _ = stateIsometry (cState (rhs (Mbar N v.1.1) (selectedSigma N v.1.1)
        Lambda (ckPoint v.1.2 v.2.1 v.2.2) Z)) :=
      congrArg (fun U : State => stateIsometry U) hR
    _ = _ := encode_conjugate _

private theorem cFinite_zero (u : FiniteState) :
    cFinite (u, 0) = (coordinateConjugate u, 0) := by
  apply Prod.ext
  · rfl
  · funext a j
    simp [cFinite, coordinateConjugate]

private theorem cFinite_basis (u : FiniteState) (a : Fin 2) (j : Fin 16) :
    cFinite (u, Pi.single a (Pi.single j (1 : ℂ))) =
      (coordinateConjugate u, Pi.single a (Pi.single j (1 : ℂ))) := by
  apply Prod.ext
  · rfl
  · funext b k
    by_cases hb : b = a <;> by_cases hk : k = j <;>
      simp [cFinite, coordinateConjugate, Pi.single_apply, hb, hk]

private theorem sourceF0_conjugate (N : Nat) (s : ActualSource (parameterCount N))
    (h : GeometryAt N (chartCoefficientCLM s.1.1))
    (hO : OperatorAt N (chartCoefficientCLM s.1.1)) (i : Fin 16) :
    sourceF0 (Mbar N) (selectedSigma N) (unitProfile (FiniteParameters N))
      (cSource (parameterCount N) s) i =
    conj (sourceF0 (Mbar N) (selectedSigma N) (unitProfile (FiniteParameters N)) s i) := by
  have hF := finite_shifted_conjugate N s.1.1 h hO s.1.2 (s.2, 0)
  simpa only [cFinite_zero, sourceF0, cSource, coordinateConjugate] using!
    congrArg (fun f : FiniteState => f i) hF

/-- The public affine identity,folded at one literal gradient column.
Only sourceA and Pi.add_apply are normalized;finiteHighestCLM stays closed. -/
private theorem sourceA_difference_bounded (q : Nat)
    (gamma : (Fin q → ℂ) → SpatialField)
    (Sigma : (Fin q → ℂ) → Point → SpatialMatrix)
    (B : ProfileBase (Fin q → ℂ) → State) (s : ActualSource q)
    (i j : Fin 16) (a : Fin 2) :
    sourceA gamma s i j a =
      finiteShiftedRhs gamma Sigma s.1.2 B s.1.1
        (s.2, Pi.single a (Pi.single j (1 : ℂ))) i -
      finiteShiftedRhs gamma Sigma s.1.2 B s.1.1 (s.2, 0) i := by
  have hE :
      finiteShiftedRhs gamma Sigma s.1.2 B s.1.1
        (s.2, Pi.single a (Pi.single j (1 : ℂ))) i =
      finiteShiftedRhs gamma Sigma s.1.2 B s.1.1 (s.2, 0) i +
        sourceA gamma s i j a := by
    simpa only [sourceA, Pi.add_apply] using!
      congrArg (fun W : FiniteState => W i)
        (finite_shifted_rhs_affine gamma Sigma s.1.2 B s.1.1 s.2
          (Pi.single a (Pi.single j (1 : ℂ)) : FiniteTangent))
  apply (eq_sub_iff_add_eq).2
  exact (add_comm _ _).trans hE.symm

/-- Exact original signature. Actual columns follow from RHS differences
at the SAME source/state;no derivative or coefficient witness is input. -/
private theorem sourceA_conjugate (N : Nat) (s : ActualSource (parameterCount N))
    (h : GeometryAt N (chartCoefficientCLM s.1.1))
    (hO : OperatorAt N (chartCoefficientCLM s.1.1)) (i j : Fin 16) (a : Fin 2) :
    sourceA (Mbar N) (cSource (parameterCount N) s) i j a =
      conj (sourceA (Mbar N) s i j a) := by
  let E : FiniteTangent := Pi.single a (Pi.single j (1 : ℂ))
  let R : ActualSource (parameterCount N) → FiniteTangent → ℂ := fun z V =>
    finiteShiftedRhs (Mbar N) (selectedSigma N) z.1.2
      (unitProfile (FiniteParameters N)) z.1.1 (z.2, V) i
  have hColumn (z : ActualSource (parameterCount N)) :
      sourceA (Mbar N) z i j a = R z E - R z 0 := by
    simpa only [R, E] using!
      sourceA_difference_bounded (parameterCount N) (Mbar N) (selectedSigma N)
        (unitProfile (FiniteParameters N)) z i j a
  have hOne :
      finiteShiftedRhs (Mbar N) (selectedSigma N) (conj s.1.2)
        (unitProfile (FiniteParameters N)) (cCK (parameterCount N) s.1.1)
        (coordinateConjugate s.2, E) =
      coordinateConjugate (finiteShiftedRhs (Mbar N) (selectedSigma N) s.1.2
        (unitProfile (FiniteParameters N)) s.1.1 (s.2, E)) := by
    simpa only [E, cFinite_basis] using!
      finite_shifted_conjugate N s.1.1 h hO s.1.2 (s.2, E)
  have hZero :
      finiteShiftedRhs (Mbar N) (selectedSigma N) (conj s.1.2)
        (unitProfile (FiniteParameters N)) (cCK (parameterCount N) s.1.1)
        (coordinateConjugate s.2, 0) =
      coordinateConjugate (finiteShiftedRhs (Mbar N) (selectedSigma N) s.1.2
        (unitProfile (FiniteParameters N)) s.1.1 (s.2, 0)) := by
    simpa only [cFinite_zero] using!
      finite_shifted_conjugate N s.1.1 h hO s.1.2 (s.2, 0)
  have hOneScalar : R (cSource (parameterCount N) s) E = conj (R s E) := by
    simpa only [R, cSource, coordinateConjugate] using!
      congrArg (fun W : FiniteState => W i) hOne
  have hZeroScalar : R (cSource (parameterCount N) s) 0 = conj (R s 0) := by
    simpa only [R, cSource, coordinateConjugate] using!
      congrArg (fun W : FiniteState => W i) hZero
  calc
    sourceA (Mbar N) (cSource (parameterCount N) s) i j a =
        R (cSource (parameterCount N) s) E - R (cSource (parameterCount N) s) 0 :=
      hColumn (cSource (parameterCount N) s)
    _ = conj (R s E) - conj (R s 0) := by rw [hOneScalar, hZeroScalar]
    _ = conj (R s E - R s 0) := (map_sub (starRingEnd ℂ) _ _).symm
    _ = conj (sourceA (Mbar N) s i j a) := congrArg (fun z : ℂ => conj z) (hColumn s).symm

private theorem source_inverse_conjugate (q : Nat) (x : SourcePoint q) :
    (sourceIsometry q).symm (coordinateConjugate x) = cSource q ((sourceIsometry q).symm x) := by
  change sourceInverse q (coordinateConjugate x) = cSource q (sourceInverse q x)
  rfl

/-- N ONLY. Joint COMPLEX Lambda is a reflected source coordinate;Lambda0=0.
The original source-Pi ball,actual shifted F0 and actual highest CLM columns
are used. No PDE/coefficient/reality/linearization witness is an input. -/
theorem exists_native_source_reflection_ball (N : Nat) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ x : SourcePoint (parameterCount N),
      x ∈ Metric.ball 0 rho →
      (∀ i : Fin 16,
        nativeF0 (parameterCount N) (Mbar N) (selectedSigma N) 0 0 i (coordinateConjugate x) =
          conj (nativeF0 (parameterCount N) (Mbar N) (selectedSigma N) 0 0 i x)) ∧
      (∀ i j : Fin 16, ∀ a : Fin 2,
        nativeA (parameterCount N) (Mbar N) 0 0 i j a (coordinateConjugate x) =
          conj (nativeA (parameterCount N) (Mbar N) 0 0 i j a x)) := by
  obtain ⟨r, hr, hData⟩ := exists_joint_seed_scalar_divergence_reflection_ball N
  have hGeom (u : FiniteParameters N × Point) (hu : u ∈ Metric.ball 0 r) : GeometryAt N u := by
    rcases hData u hu with ⟨_hd, _h0, _hkd, _hk0, hM, _hS, hSigma, hC, hR⟩
    exact ⟨hM, hSigma, hC, hR⟩
  have hDet (u : FiniteParameters N × Point) (hu : u ∈ Metric.ball 0 r) :
      (Mbar N u.1 u.2).det ≠ 0 := (hData u hu).1
  have hCont : Continuous (fun x : SourcePoint (parameterCount N) =>
      chartCoefficientCLM (((sourceIsometry (parameterCount N)).symm x).1.1)) :=
    chartCoefficientCLM.continuous.comp
      ((continuous_fst.comp continuous_fst).comp (sourceIsometry (parameterCount N)).symm.continuous)
  have ht : Tendsto (fun x : SourcePoint (parameterCount N) =>
      chartCoefficientCLM (((sourceIsometry (parameterCount N)).symm x).1.1)) (𝓝 0) (𝓝 0) := by
    have ht0 := (hCont.continuousAt (x := 0)).tendsto
    change Tendsto (fun x : SourcePoint (parameterCount N) =>
      chartCoefficientCLM (((sourceIsometry (parameterCount N)).symm x).1.1))
      (𝓝 0) (𝓝 (chartCoefficientCLM (0 : CKBase (FiniteParameters N)))) at ht0
    rw [map_zero] at ht0
    exact ht0
  obtain ⟨rho, hRho, hSubset⟩ := Metric.mem_nhds_iff.mp (ht.eventually (Metric.ball_mem_nhds 0 hr))
  have hOrigin : sourceOrigin (parameterCount N) 0 0 = 0 := rfl
  refine ⟨rho, hRho, ?_⟩
  intro x hx
  let s : ActualSource (parameterCount N) := (sourceIsometry (parameterCount N)).symm x
  have hu : chartCoefficientCLM s.1.1 ∈ Metric.ball 0 r := hSubset hx
  have hG := hGeom (chartCoefficientCLM s.1.1) hu
  have hO := operator_at N r hGeom hDet (chartCoefficientCLM s.1.1) hu
  constructor
  · intro i
    simpa only [nativeF0, hOrigin, zero_add, source_inverse_conjugate, s] using!
      sourceF0_conjugate N s hG hO i
  · intro i j a
    simpa only [nativeA, hOrigin, zero_add, source_inverse_conjugate, s] using!
      sourceA_conjugate N s hG hO i j a

end ProjectiveTwistorEinsteinGerms.ActualSelectedNativeSourceReflection


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSelectedConstraintLiftPDE

open FixedTangent PlaneWaves ComplexConjugate CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open ActualConstraintJets ActualScalarConstraintNormal ActualConstraintFirstOrderSystem
open ActualConstraintFiniteCKAdapter ActualConstraintFirstOrderIntegrability
open ActualConstraintGradientLinearData ActualConstraintFiniteParameterChart
open ActualConstraintPaperInitialProfile ActualConstraintAnalyticExistence
open ActualConstraintEquationTransfer ActualConstraintJointLambdaSolution
open ActualFiniteWaveConstraintData CKMajorizedSeriesAnalyticReconstruction
open scoped BigOperators Topology
open Filter

/-- Actual value/first-spatial-derivative lift of the SAME recovered X/phi.
The public body uses only public computed functions,not private helpers. -/
def liftedState (N : Nat) (VC : Fin 16 → NativePoint (parameterCount N) → ℂ)
    (v : CoefficientBase (FiniteParameters N × ℂ)) : State :=
  let UC := jointState (parameterCount N) 0 0 VC
  ActualConstraintFirstOrderSystem.actualState
    (value (recoveredX UC v.1) (recoveredPhi UC v.1)) v.2

/-- Same actual lift pulled through the ORIGINAL joint/native isometries,
with unitProfile subtracted EXACTLY ONCE. This need not equal hidden VC. -/
def nativeCorrection (N : Nat) (VC : Fin 16 → NativePoint (parameterCount N) → ℂ)
    (i : Fin 16) (x : NativePoint (parameterCount N)) : ℂ :=
  stateIsometry (liftedState N VC
    (jointCoefficientIsometry (FiniteParameters N) ((baseIsometry (parameterCount N)).symm x)) -
      unitState) i

private def jointNativeCLM (N : Nat) :
    NativePoint (parameterCount N) →L[ℂ] CoefficientBase (FiniteParameters N × ℂ) :=
  (jointCoefficientIsometry (FiniteParameters N)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (baseIsometry (parameterCount N)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private def correctionAt (N : Nat) (VC : Fin 16 → NativePoint (parameterCount N) → ℂ)
    (b : ActualBase (parameterCount N)) : State :=
  liftedState N VC (jointCoefficientIsometry (FiniteParameters N) b) - unitState

private theorem lift_analytic {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (X : P → VectorField) (phi : P → Point → ℂ) (v : CoefficientBase P)
    (hX : ∀ k, AnalyticAt ℂ (fun u : CoefficientBase P => X u.1 u.2 k) v)
    (hp : AnalyticAt ℂ (fun u : CoefficientBase P => phi u.1 u.2) v) :
    AnalyticAt ℂ (fun u : CoefficientBase P =>
      ActualConstraintFirstOrderSystem.actualState (value (X u.1) (phi u.1)) u.2) v := by
  apply AnalyticAt.pi
  intro row
  apply AnalyticAt.pi
  intro c
  cases row with
  | none => cases c with
    | inl k => exact hX k
    | inr k => exact hp
  | some a => cases c with
    | inl k => exact analyticAt_joint_spatialPartial (hX k) a
    | inr k => exact analyticAt_joint_spatialPartial hp a

private theorem tangent_plane_partial (f : Point → ℂ) (x : Point) (v : ℂ)
    (hx : x normalCoordinate = 0)
    (h : ∀ᶠ y in 𝓝 x, y normalCoordinate = 0 → f y = v) (b : Fin 2) :
    spatialPartial b.succ f x = 0 := by
  have hne : normalCoordinate ≠ chartIndex b.succ.succ := by
    intro he
    have h0 : (0 : SpatialIndex) = b.succ :=
      Fin.succ_injective 3 (chartIndex.injective he)
    exact (Fin.succ_ne_zero b) h0.symm
  have ht : Tendsto (shift x (chartIndex b.succ.succ)) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [CoordinateFields.shift_zero] using
      ((continuous_shift x (chartIndex b.succ.succ)).continuousAt (x := (0 : ℂ))).tendsto
  have he : (fun s : ℂ => f (shift x (chartIndex b.succ.succ) s)) =ᶠ[𝓝 0] (fun _ => v) := by
    filter_upwards [ht.eventually h] with s hs
    apply hs
    simp [shift, hne, hx]
  change deriv (fun s : ℂ => f (shift x (chartIndex b.succ.succ) s)) 0 = 0
  rw [he.deriv_eq]
  simp

private theorem lift_unit_on_plane (X : VectorField) (phi : Point → ℂ) (x : Point)
    (hx : x normalCoordinate = 0)
    (h : ∀ᶠ y in 𝓝 x, y normalCoordinate = 0 →
      (∀ k, X y k = 0) ∧ phi y = 1 ∧
      (∀ k, spatialPartial 0 (fun z => X z k) y = 0) ∧ spatialPartial 0 phi y = 0) :
    ActualConstraintFirstOrderSystem.actualState (value X phi) x = unitState := by
  have h0 := h.self_of_nhds hx
  funext row c
  cases row with
  | none => cases c with
    | inl k => exact h0.1 k
    | inr k => exact h0.2.1
  | some a =>
    revert c
    refine Fin.cases ?_ (fun b => ?_) a
    · intro c
      cases c with
      | inl k => exact h0.2.2.1 k
      | inr k => exact h0.2.2.2
    · intro c
      cases c with
      | inl k =>
        change spatialPartial b.succ (fun y => X y k) x = 0
        exact tangent_plane_partial (fun y => X y k) x 0 hx
          (h.mono (fun y hy hn => (hy hn).1 k)) b
      | inr k =>
        change spatialPartial b.succ phi x = 0
        exact tangent_plane_partial phi x 1 hx
          (h.mono (fun y hy hn => (hy hn).2.1)) b

private theorem native_base_eq (q : Nat) (x : NativePoint q) :
    nativeActualBase q 0 0 x = (baseIsometry q).symm x := by
  have hCenter : baseCenter q 0 0 = 0 := rfl
  have hb : baseChart q 0 0 ((baseIsometry q).symm x) = x := by
    rw [baseChart, hCenter, sub_zero, (baseIsometry q).apply_symm_apply]
  have h := (native_base_chart_inverse q 0 0 ((baseIsometry q).symm x)).1
  rw [hb] at h
  exact h

private theorem native_normal_coordinate (N : Nat) (x : NativePoint (parameterCount N)) :
    (jointNativeCLM N x).2 normalCoordinate =
      x ((jointIndexEquiv (parameterCount N + 2) 2).symm none) := by
  let b := (baseIsometry (parameterCount N)).symm x
  have hPoint : ckPoint b.1.1.2 b.1.2.1 b.1.2.2 normalCoordinate = b.1.2.1 := by
    change ckPoint b.1.1.2 b.1.2.1 b.1.2.2 (chartIndex (0 : SpatialIndex).succ) = b.1.2.1
    exact (ckPoint_coordinates b.1.1.2 b.1.2.1 b.1.2.2).2.1
  change ckPoint b.1.1.2 b.1.2.1 b.1.2.2 normalCoordinate = _
  calc
    _ = b.1.2.1 := hPoint
    _ = _ := by
      have hBase : nativeActualBase (parameterCount N) 0 0 x = b :=
        native_base_eq (parameterCount N) x
      exact (congrArg (fun c : ActualBase (parameterCount N) => c.1.2.1) hBase).symm.trans
        (native_actual_base_normal_lambda (parameterCount N) 0 0 x).1

private theorem native_analytic (N : Nat) (VC : Fin 16 → NativePoint (parameterCount N) → ℂ)
    (x : NativePoint (parameterCount N))
    (h : AnalyticAt ℂ (liftedState N VC) (jointNativeCLM N x)) :
    AnalyticAt ℂ (fun y i => nativeCorrection N VC i y) x := by
  have hc : AnalyticAt ℂ (fun y => liftedState N VC (jointNativeCLM N y) - unitState) x :=
    (h.comp (f := fun y : NativePoint (parameterCount N) => jointNativeCLM N y)
      ((jointNativeCLM N).analyticAt x)).fun_sub analyticAt_const
  simpa only [nativeCorrection, jointNativeCLM, Function.comp_apply] using!
    (stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp hc

private theorem finite_correction_identity (N : Nat)
    (VC : Fin 16 → NativePoint (parameterCount N) → ℂ) (b : ActualBase (parameterCount N)) :
    finiteCorrection (parameterCount N) 0 0 (nativeCorrection N VC) b =
      stateIsometry (correctionAt N VC b) := by
  have hCenter : baseCenter (parameterCount N) 0 0 = 0 := rfl
  funext i
  simp only [finiteCorrection, nativeCorrection, baseChart, hCenter, sub_zero,
    (baseIsometry (parameterCount N)).symm_apply_apply, correctionAt]

private theorem native_equation (N : Nat) (VC : Fin 16 → NativePoint (parameterCount N) → ℂ)
    (x : NativePoint (parameterCount N))
    (hLift : AnalyticAt ℂ (liftedState N VC) (jointNativeCLM N x))
    (hPoint : PointEquation (Mbar N) (selectedSigma N)
      (jointNativeCLM N x).1.2
      (fun u : CoefficientBase (FiniteParameters N) =>
        liftedState N VC ((u.1, (jointNativeCLM N x).1.2), u.2))
      ((jointNativeCLM N x).1.1, (jointNativeCLM N x).2))
    (hExpansion : ∀ (s : ActualSource (parameterCount N)) (D : FiniteTangent) (i : Fin 16),
      finiteShiftedRhs (Mbar N) (selectedSigma N) s.1.2 (unitProfile (FiniteParameters N))
        s.1.1 (s.2, D) i = sourceF0 (Mbar N) (selectedSigma N) (unitProfile (FiniteParameters N)) s i +
        ∑ j : Fin 16, ∑ a : Fin 2, (sourceA (Mbar N) s i j a * D a j)) :
    ActualQuasilinearInitialProfile.Equation (parameterCount N + 2) 2 16
      (nativeF0 (parameterCount N) (Mbar N) (selectedSigma N) 0 0)
      (nativeA (parameterCount N) (Mbar N) 0 0) (nativeCorrection N VC) x := by
  let b : ActualBase (parameterCount N) := (baseIsometry (parameterCount N)).symm x
  let W : CoefficientBase (FiniteParameters N) → State :=
    fun u => liftedState N VC ((u.1, b.2), u.2)
  let C : CKBase (FiniteParameters N) → State := fun v => correctionAt N VC (v, b.2)
  have hLiftB : AnalyticAt ℂ (liftedState N VC)
      (jointCoefficientIsometry (FiniteParameters N) b) := by
    simpa only [jointNativeCLM, ContinuousLinearMap.comp_apply, b] using! hLift
  have hW : AnalyticAt ℂ W (chartCoefficientCLM b.1) := by
    have hEmbed : AnalyticAt ℂ (fun u : CoefficientBase (FiniteParameters N) =>
        ((u.1, b.2), u.2)) (chartCoefficientCLM b.1) :=
      (analyticAt_fst.prod analyticAt_const).prod analyticAt_snd
    have hAt : (((chartCoefficientCLM b.1).1, b.2), (chartCoefficientCLM b.1).2) =
        jointCoefficientIsometry (FiniteParameters N) b := rfl
    simpa only [W, Function.comp_apply] using!
      hLiftB.comp_of_eq (f := fun u : CoefficientBase (FiniteParameters N) => ((u.1, b.2), u.2))
        hEmbed hAt
  have hC : AnalyticAt ℂ C b.1 := by
    have hJ : AnalyticAt ℂ (fun v : CKBase (FiniteParameters N) =>
        jointCoefficientIsometry (FiniteParameters N) (v, b.2)) b.1 :=
      ((jointCoefficientIsometry (FiniteParameters N)).toContinuousLinearEquiv.analyticAt _).comp
        (f := fun v : CKBase (FiniteParameters N) => (v, b.2))
        (analyticAt_id.prod analyticAt_const)
    have hAt : jointCoefficientIsometry (FiniteParameters N) (b.1, b.2) =
        jointCoefficientIsometry (FiniteParameters N) b := rfl
    simpa only [C, correctionAt, Function.comp_apply] using!
      (hLiftB.comp_of_eq
        (f := fun v : CKBase (FiniteParameters N) => jointCoefficientIsometry (FiniteParameters N) (v, b.2))
        hJ hAt).fun_sub analyticAt_const
  have hChart : Equation (Mbar N) (selectedSigma N) b.2 (chartPullback W) b.1 := by
    apply (point_equation_iff_chart (Mbar N) (selectedSigma N) b.2 W b.1 hW).mp
    exact hPoint
  have hShift : stateShift (unitProfile (FiniteParameters N)) C = chartPullback W := by
    funext v
    have hUnit : extendProfile (unitProfile (FiniteParameters N)) v = unitState := rfl
    change extendProfile (unitProfile (FiniteParameters N)) v + correctionAt N VC (v, b.2) = _
    rw [hUnit]
    change unitState + (liftedState N VC (jointCoefficientIsometry (FiniteParameters N) (v, b.2)) -
      unitState) = liftedState N VC (jointCoefficientIsometry (FiniteParameters N) (v, b.2))
    abel
  have hFinite := (equation_iff_finite_shifted (Mbar N) (selectedSigma N) b.2
    (unitProfile (FiniteParameters N)) C b.1 analyticAt_const hC).mp (by rw [hShift]; exact hChart)
  have hCenter : baseCenter (parameterCount N) 0 0 = 0 := rfl
  have hb : baseChart (parameterCount N) 0 0 b = x := by
    rw [baseChart, hCenter, sub_zero]
    exact (baseIsometry (parameterCount N)).apply_symm_apply x
  have hV := native_analytic N VC x hLift
  have hTr := finite_normal_tangent_transfer (parameterCount N) 0 0 b.2
    (nativeCorrection N VC) b.1 (by simpa only [hb] using hV)
  have hFn : (fun v => finiteCorrection (parameterCount N) 0 0 (nativeCorrection N VC) (v, b.2)) =
      (fun v => stateIsometry (C v)) := by
    funext v
    exact finite_correction_identity N VC (v, b.2)
  rw [hFn, hb] at hTr
  have hValues : stateIsometry (C b.1) = (fun i => nativeCorrection N VC i x) := by
    change stateIsometry (correctionAt N VC b) = (fun i => nativeCorrection N VC i x)
    calc
      _ = finiteCorrection (parameterCount N) 0 0 (nativeCorrection N VC) b :=
        (finite_correction_identity N VC b).symm
      _ = (fun i => nativeCorrection N VC i (baseChart (parameterCount N) 0 0 b)) := rfl
      _ = _ := congrArg (fun y : NativePoint (parameterCount N) => fun i => nativeCorrection N VC i y) hb
  have hEq : nativeNormal (parameterCount N) (nativeCorrection N VC) x =
      finiteShiftedRhs (Mbar N) (selectedSigma N) b.2 (unitProfile (FiniteParameters N)) b.1
        (fun i => nativeCorrection N VC i x, nativeTangent (parameterCount N) (nativeCorrection N VC) x) := by
    rw [← hTr.1, hFinite, hValues, hTr.2]
  intro i
  have he := congrFun hEq i
  rw [hExpansion (b, fun i => nativeCorrection N VC i x)
    (nativeTangent (parameterCount N) (nativeCorrection N VC) x) i] at he
  change nativeNormal (parameterCount N) (nativeCorrection N VC) x i =
    sourceF0 (Mbar N) (selectedSigma N) (unitProfile (FiniteParameters N))
      (sourceOrigin (parameterCount N) 0 0 + (sourceIsometry (parameterCount N)).symm
        (CKActualQuasilinearPDEGerm.sourceTuple (parameterCount N + 2) 2 16 (nativeCorrection N VC) x)) i +
      ∑ j : Fin 16, ∑ a : Fin 2,
        (sourceA (Mbar N) (sourceOrigin (parameterCount N) 0 0 + (sourceIsometry (parameterCount N)).symm
          (CKActualQuasilinearPDEGerm.sourceTuple (parameterCount N + 2) 2 16
            (nativeCorrection N VC) x)) i j a * nativeTangent (parameterCount N) (nativeCorrection N VC) x a j)
  rw [native_source_tuple, native_base_eq]
  exact he

/-- Same chosen contract,not a new solution selection. Genuine actual-lift
correction is analytic and satisfies the actual native shifted PDE and whole
normal-plane zero data on one positive ORIGINAL native-Pi ball. This theorem
does NOT assert reality of the hidden raw VC or even its equality to this lift. -/
theorem same_selected_actual_lift_pde (N : Nat) (rB : ℝ)
    (VC : Fin 16 → NativePoint (parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → ActualGaussianFiniteCKAdapter.NativePoint (parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    (∀ i, AnalyticAt ℂ (nativeF0 (parameterCount N) (Mbar N) (selectedSigma N) 0 0 i) 0) ∧
    (∀ i j a, AnalyticAt ℂ (nativeA (parameterCount N) (Mbar N) 0 0 i j a) 0) ∧
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ x : NativePoint (parameterCount N), x ∈ Metric.ball 0 epsilon →
      AnalyticAt ℂ (fun y i => nativeCorrection N VC i y) x ∧
      (x ((jointIndexEquiv (parameterCount N + 2) 2).symm none) = 0 →
        ∀ i, nativeCorrection N VC i x = 0) ∧
      ActualQuasilinearInitialProfile.Equation (parameterCount N + 2) 2 16
        (nativeF0 (parameterCount N) (Mbar N) (selectedSigma N) 0 0)
        (nativeA (parameterCount N) (Mbar N) 0 0) (nativeCorrection N VC) x := by
  let UC := jointState (parameterCount N) 0 0 VC
  let X := recoveredX UC
  let phi := recoveredPhi UC
  rcases hContract with ⟨_hUC, hX, hp, _hEv, hData, _hRows, _hSpatial, _hTime, hPlane⟩
  rcases selected_input_data N with ⟨hM, _hS, hSym, _hSSym, _hM0, _hS0, hd0, h00⟩
  have hSigma (u : FiniteParameters N × Point) (hd : (Mbar N u.1 u.2).det ≠ 0) (i j : SpatialIndex) :
      AnalyticAt ℂ (fun v : FiniteParameters N × Point => selectedSigma N v.1 v.2 i j) u := by
    have hMap : AnalyticAt ℂ (fun v : FiniteParameters N × Point =>
        (amplitudeIsometry N v.1, v.2)) u :=
      (((amplitudeIsometry N).toContinuousLinearEquiv.toContinuousLinearMap.analyticAt u.1).comp
        analyticAt_fst).prod analyticAt_snd
    have hdSeed : (ActualTTConstraintSeed.barGamma N (amplitudeIsometry N u.1) u.2).det ≠ 0 := by
      simpa only [Mbar] using hd
    simpa only [selectedSigma, Function.comp_apply] using!
      (ActualTTConstraintSeed.analyticAt_Sigma N (amplitudeIsometry N u.1, u.2) hdSeed i j).comp
        (f := fun v : FiniteParameters N × Point => (amplitudeIsometry N v.1, v.2)) hMap
  obtain ⟨hF0, hA, hExpansion⟩ := native_source_data (parameterCount N) (Mbar N) (selectedSigma N)
    0 0 hSym (hM 0) hd0 h00 (hSigma 0 hd0)
  refine ⟨hF0, hA, ?_⟩
  have hXc (v : CoefficientBase (FiniteParameters N × ℂ)) (hv : v ∈ Metric.ball 0 r) (k : SpatialIndex) :
      AnalyticAt ℂ (fun w : CoefficientBase (FiniteParameters N × ℂ) => X w.1 w.2 k) v :=
    ((ContinuousLinearMap.proj k : SpatialVector →L[ℂ] ℂ).analyticAt _).comp (hX v hv)
  have hLift (v : CoefficientBase (FiniteParameters N × ℂ)) (hv : v ∈ Metric.ball 0 r) :
      AnalyticAt ℂ (liftedState N VC) v := lift_analytic X phi v (hXc v hv) (hp v hv)
  have hUnits := eventually_joint_normal_units (Mbar N) (hM 0) hd0 h00
  have hDrop : Tendsto (fun v : CoefficientBase (FiniteParameters N × ℂ) => (v.1.1, v.2))
      (𝓝 0) (𝓝 (0 : FiniteParameters N × Point)) := by
    change Tendsto (fun v : CoefficientBase (FiniteParameters N × ℂ) => (v.1.1, v.2))
      (𝓝 (0 : CoefficientBase (FiniteParameters N × ℂ)))
      (𝓝 ((0 : FiniteParameters N), (0 : Point)))
    exact (((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousAt
      (x := (0 : CoefficientBase (FiniteParameters N × ℂ)))).tendsto
  have hPoint : ∀ᶠ v : CoefficientBase (FiniteParameters N × ℂ) in 𝓝 0,
      PointEquation (Mbar N) (selectedSigma N) v.1.2
        (fun u : CoefficientBase (FiniteParameters N) => liftedState N VC ((u.1, v.1.2), u.2))
        (v.1.1, v.2) := by
    filter_upwards [Metric.ball_mem_nhds 0 hr, hDrop.eventually hUnits] with v hv hUnit
    have hXa (k : SpatialIndex) : AnalyticAt ℂ (fun y : Point => X v.1 y k) v.2 :=
      (hXc v hv k).comp (f := fun y : Point => (v.1, y)) (analyticAt_const.prod analyticAt_id)
    have hpa : AnalyticAt ℂ (phi v.1) v.2 :=
      (hp v hv).comp (f := fun y : Point => (v.1, y)) (analyticAt_const.prod analyticAt_id)
    have hga (i j : SpatialIndex) : AnalyticAt ℂ (fun y => Mbar N v.1.1 y i j) v.2 :=
      (hM (v.1.1, v.2) i j).comp (f := fun y : Point => (v.1.1, y)) (analyticAt_const.prod analyticAt_id)
    have hsa (i j : SpatialIndex) : AnalyticAt ℂ (fun y => selectedSigma N v.1.1 y i j) v.2 :=
      (hSigma (v.1.1, v.2) hUnit.1 i j).comp
        (f := fun y : Point => (v.1.1, y)) (analyticAt_const.prod analyticAt_id)
    have hd := hData v hv
    exact (actual_constraints_iff_first_order (Mbar N v.1.1) (selectedSigma N v.1.1)
      (X v.1) (phi v.1) v.1.2 v.2 (hSym v.1.1) hga hUnit.1 hUnit.2 hXa hpa
      hd.2.2.2 hsa).mp ⟨hd.2.1, hd.2.2.1⟩
  have hLiftPlane (v : CoefficientBase (FiniteParameters N × ℂ)) (hv : v ∈ Metric.ball 0 r)
      (hn : v.2 normalCoordinate = 0) : liftedState N VC v = unitState := by
    have ht : Tendsto (fun y : Point => (v.1, y)) (𝓝 v.2) (𝓝 v) := by
      simpa using ((continuous_const.prodMk continuous_id).continuousAt (x := v.2)).tendsto
    apply lift_unit_on_plane (X v.1) (phi v.1) v.2 hn
    filter_upwards [ht.eventually (Metric.isOpen_ball.mem_nhds hv)] with y hy
    intro hny
    exact (hPlane (v.1, y) hy hny).2
  have ht : Tendsto (jointNativeCLM N) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (jointNativeCLM N).continuous.tendsto 0
  have hAn0 : AnalyticAt ℂ (fun y i => nativeCorrection N VC i y) 0 :=
    native_analytic N VC 0 (by simpa only [map_zero] using hLift 0 (Metric.mem_ball_self hr))
  have hAll : ∀ᶠ x : NativePoint (parameterCount N) in 𝓝 0,
      AnalyticAt ℂ (fun y i => nativeCorrection N VC i y) x ∧
      (x ((jointIndexEquiv (parameterCount N + 2) 2).symm none) = 0 →
        ∀ i, nativeCorrection N VC i x = 0) ∧
      ActualQuasilinearInitialProfile.Equation (parameterCount N + 2) 2 16
        (nativeF0 (parameterCount N) (Mbar N) (selectedSigma N) 0 0)
        (nativeA (parameterCount N) (Mbar N) 0 0) (nativeCorrection N VC) x := by
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hr), ht.eventually hPoint,
      hAn0.eventually_analyticAt] with x hx hP hAn
    refine ⟨hAn, ?_, native_equation N VC x (hLift _ hx) hP hExpansion⟩
    intro hn i
    have hPlaneLift := hLiftPlane (jointNativeCLM N x) hx ((native_normal_coordinate N x).trans hn)
    change stateIsometry (liftedState N VC (jointNativeCLM N x) - unitState) i = 0
    rw [hPlaneLift, sub_self, map_zero]
    rfl
  obtain ⟨epsilon, hEpsilon, hSubset⟩ := Metric.mem_nhds_iff.mp hAll
  exact ⟨epsilon, hEpsilon, fun x hx => hSubset hx⟩

end ProjectiveTwistorEinsteinGerms.ActualSelectedConstraintLiftPDE


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSelectedConstraintReflection

open FixedTangent PlaneWaves ComplexConjugate CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open ActualConstraintJets ActualScalarConstraintNormal ActualConstraintFirstOrderSystem
open ActualConstraintFiniteCKAdapter ActualConstraintFirstOrderIntegrability
open ActualConstraintGradientLinearData ActualConstraintFiniteParameterChart
open ActualConstraintPaperInitialProfile ActualConstraintAnalyticExistence
open ActualConstraintEquationTransfer ActualConstraintJointLambdaSolution
open ActualFiniteWaveConstraintData ActualSelectedSeedReflection
open ActualSelectedNativeSourceReflection ActualSelectedConstraintLiftPDE
open CKMajorizedSeriesAnalyticReconstruction
open scoped BigOperators Topology
open Filter

/-- Actual double reflection of the SAME genuine native correction. -/
def nativeMirror (N : Nat) (VC : Fin 16 → NativePoint (parameterCount N) → ℂ)
    (i : Fin 16) (x : NativePoint (parameterCount N)) : ℂ :=
  conj (nativeCorrection N VC i (coordinateConjugate x))

private theorem continuous_conjugate {ι : Type*} :
    Continuous (fun x : ι → ℂ => coordinateConjugate x) :=
  continuous_pi (fun i => Complex.continuous_conj.comp (continuous_apply i))

private theorem conjugate_tendsto_zero {ι : Type*} :
    Tendsto (fun x : ι → ℂ => coordinateConjugate x) (𝓝 0) (𝓝 0) := by
  have hz : coordinateConjugate (0 : ι → ℂ) = 0 := by
    funext i
    exact map_zero (starRingEnd ℂ)
  have ht := (continuous_conjugate.continuousAt (x := (0 : ι → ℂ))).tendsto
  rw [hz] at ht
  exact ht

private theorem conjugate_ball {ι : Type*} [Fintype ι] (x : ι → ℂ) (r : ℝ)
    (hx : x ∈ Metric.ball 0 r) : coordinateConjugate x ∈ Metric.ball 0 r := by
  rw [Metric.mem_ball, dist_zero_right,
    (coordinateConjugate_involutive_and_norm (ι := ι)).2 x]
  simpa only [Metric.mem_ball, dist_zero_right] using hx

private theorem mirror_derivative (K : Nat) (f : (Fin K → ℂ) → ℂ) (x : Fin K → ℂ)
    (hf : AnalyticAt ℂ f (coordinateConjugate x)) (b : Fin K) :
    fderiv ℂ (fun y => conj (f (coordinateConjugate y))) x (Pi.single b (1 : ℂ)) =
      conj (fderiv ℂ f (coordinateConjugate x) (Pi.single b (1 : ℂ))) := by
  have hD := FinitePiAnalyticReflection.hasFDerivAt_conjugate_reflection K f x
    (fderiv ℂ f (coordinateConjugate x)) hf.differentiableAt.hasFDerivAt
  have he := congrArg (fun L : (Fin K → ℂ) →L[ℂ] ℂ => L (Pi.single b (1 : ℂ))) hD.fderiv
  change fderiv ℂ (fun y => conj (f (coordinateConjugate y))) x (Pi.single b (1 : ℂ)) =
    conj (fderiv ℂ f (coordinateConjugate x)
      (fun j => conj ((Pi.single b (1 : ℂ) : Fin K → ℂ) j))) at he
  have hb : (fun j => conj ((Pi.single b (1 : ℂ) : Fin K → ℂ) j)) = Pi.single b (1 : ℂ) := by
    funext j
    by_cases h : j = b <;> simp [h]
  rw [hb] at he
  exact he

private theorem source_tuple_mirror (q : Nat) (U : Fin 16 → NativePoint q → ℂ) (x : NativePoint q) :
    CKActualQuasilinearPDEGerm.sourceTuple (q + 2) 2 16
      (fun i y => conj (U i (coordinateConjugate y))) x =
    coordinateConjugate (CKActualQuasilinearPDEGerm.sourceTuple (q + 2) 2 16 U (coordinateConjugate x)) := by
  funext s
  cases s with
  | inl c => simp [CKActualQuasilinearPDEGerm.sourceTuple, coordinateConjugate]
  | inr i => rfl

/-- Same genuine correction,all native components. The PDE and zero plane
of the mirror are DERIVED,not added as hypotheses. -/
theorem same_selected_native_correction_reflection (N : Nat) (rB : ℝ)
    (VC : Fin 16 → NativePoint (parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → ActualGaussianFiniteCKAdapter.NativePoint (parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    (fun x : NativePoint (parameterCount N) => fun i => nativeCorrection N VC i (coordinateConjugate x))
      =ᶠ[𝓝 0] (fun x => coordinateConjugate (fun i => nativeCorrection N VC i x)) := by
  let U := nativeCorrection N VC
  let V := nativeMirror N VC
  let p := parameterCount N + 2
  let F0 := nativeF0 (parameterCount N) (Mbar N) (selectedSigma N) 0 0
  let A := nativeA (parameterCount N) (Mbar N) 0 0
  obtain ⟨hF0, hA, epsilon, hEpsilon, hData⟩ :=
    same_selected_actual_lift_pde N rB VC r VG hr hContract
  obtain ⟨rho, hRho, hRef⟩ := exists_native_source_reflection_ball N
  have hU (i : Fin 16) : AnalyticAt ℂ (U i) 0 :=
    ((ContinuousLinearMap.proj i : FiniteState →L[ℂ] ℂ).analyticAt _).comp
      (hData 0 (Metric.mem_ball_self hEpsilon)).1
  have hU0 (i : Fin 16) : U i 0 = 0 :=
    (hData 0 (Metric.mem_ball_self hEpsilon)).2.1 rfl i
  have hV (i : Fin 16) : AnalyticAt ℂ (V i) 0 := by
    have hz : coordinateConjugate (0 : NativePoint (parameterCount N)) = 0 := by
      funext j
      exact map_zero (starRingEnd ℂ)
    have hAt : AnalyticAt ℂ (U i) (coordinateConjugate (0 : NativePoint (parameterCount N))) := by
      rw [hz]
      exact hU i
    have h := FinitePiAnalyticReflection.analyticAt_conjugate_reflection
      (1 + p + 2) (U i) 0 hAt
    simpa only [U, V, nativeMirror, coordinateConjugate] using! h
  have hSC : ContinuousAt (fun x : NativePoint (parameterCount N) =>
      CKActualQuasilinearPDEGerm.sourceTuple p 2 16 U x) 0 := by
    apply continuousAt_pi.mpr
    intro s
    cases s with
    | inl c => exact (continuous_apply ((jointIndexEquiv p 2).symm c)).continuousAt
    | inr i => exact (hU i).continuousAt
  have hS0 : CKActualQuasilinearPDEGerm.sourceTuple p 2 16 U 0 = 0 := by
    funext s
    cases s <;> simp [CKActualQuasilinearPDEGerm.sourceTuple, hU0]
  have hST : Tendsto (fun x : NativePoint (parameterCount N) =>
      CKActualQuasilinearPDEGerm.sourceTuple p 2 16 U x) (𝓝 0) (𝓝 0) := by
    simpa only [hS0] using hSC.tendsto
  have hKT : Tendsto (fun x : NativePoint (parameterCount N) => coordinateConjugate x)
      (𝓝 0) (𝓝 0) := conjugate_tendsto_zero
  have hCommon : ∀ᶠ x : NativePoint (parameterCount N) in 𝓝 0,
      x ∈ Metric.ball 0 epsilon ∧ coordinateConjugate x ∈ Metric.ball 0 epsilon ∧
      CKActualQuasilinearPDEGerm.sourceTuple p 2 16 U (coordinateConjugate x) ∈ Metric.ball 0 rho := by
    filter_upwards [Metric.ball_mem_nhds 0 hEpsilon,
      (hST.comp hKT).eventually (Metric.ball_mem_nhds 0 hRho)] with x hx hs
    exact ⟨hx, conjugate_ball x epsilon hx, hs⟩
  obtain ⟨eta, hEta, hSub⟩ := Metric.mem_nhds_iff.mp hCommon
  have hMirrorPlane (i : Fin 16) : ∀ᶠ x : NativePoint (parameterCount N) in 𝓝 0,
      x ((jointIndexEquiv p 2).symm none) = 0 → V i x = 0 := by
    filter_upwards [Metric.ball_mem_nhds 0 hEta] with x hx
    intro hn
    have hnk : coordinateConjugate x ((jointIndexEquiv p 2).symm none) = 0 := by
      simp only [coordinateConjugate, hn, map_zero]
    have hz : U i (coordinateConjugate x) = 0 :=
      (hData (coordinateConjugate x) (hSub hx).2.1).2.1 hnk i
    change conj (U i (coordinateConjugate x)) = 0
    rw [hz, map_zero]
  have hMirrorPDE : ∀ x : NativePoint (parameterCount N), x ∈ Metric.ball 0 eta →
      ActualQuasilinearInitialProfile.Equation p 2 16 F0 A V x := by
    intro x hx i
    have hDomain := hSub hx
    have hAt := (hData (coordinateConjugate x) hDomain.2.1).1
    have hD (j : Fin 16) (b : Fin (1 + p + 2)) :
        fderiv ℂ (V j) x (Pi.single b (1 : ℂ)) =
        conj (fderiv ℂ (U j) (coordinateConjugate x) (Pi.single b (1 : ℂ))) := by
      have hComp : AnalyticAt ℂ (U j) (coordinateConjugate x) :=
        ((ContinuousLinearMap.proj j : FiniteState →L[ℂ] ℂ).analyticAt _).comp hAt
      simpa only [U, V, nativeMirror] using! mirror_derivative (1 + p + 2) (U j) x hComp b
    have hTuple : CKActualQuasilinearPDEGerm.sourceTuple p 2 16 V x =
        coordinateConjugate (CKActualQuasilinearPDEGerm.sourceTuple p 2 16 U (coordinateConjugate x)) := by
      simpa only [p, U, V, nativeMirror] using! source_tuple_mirror (parameterCount N) U x
    let z := CKActualQuasilinearPDEGerm.sourceTuple p 2 16 U (coordinateConjugate x)
    have hc := hRef z hDomain.2.2
    have hcF (k : Fin 16) : F0 k (coordinateConjugate z) = conj (F0 k z) := hc.1 k
    have hcA (k j : Fin 16) (a : Fin 2) :
        A k j a (coordinateConjugate z) = conj (A k j a z) := hc.2 k j a
    have ho := (hData (coordinateConjugate x) hDomain.2.1).2.2 i
    have hConj := congrArg (starRingEnd ℂ) ho
    change fderiv ℂ (V i) x (Pi.single ((jointIndexEquiv p 2).symm none) (1 : ℂ)) =
      F0 i (CKActualQuasilinearPDEGerm.sourceTuple p 2 16 V x) +
        ∑ j : Fin 16, ∑ a : Fin 2,
          (A i j a (CKActualQuasilinearPDEGerm.sourceTuple p 2 16 V x) *
            fderiv ℂ (V j) x (Pi.single ((jointIndexEquiv p 2).symm (some (Sum.inr a))) (1 : ℂ)))
    simp_rw [hD, hTuple]
    change conj (fderiv ℂ (U i) (coordinateConjugate x)
        (Pi.single ((jointIndexEquiv p 2).symm none) (1 : ℂ))) =
      F0 i (coordinateConjugate z) + ∑ j : Fin 16, ∑ a : Fin 2,
        A i j a (coordinateConjugate z) *
          conj (fderiv ℂ (U j) (coordinateConjugate x)
            (Pi.single ((jointIndexEquiv p 2).symm (some (Sum.inr a))) (1 : ℂ)))
    rw [hcF i]
    simp only [hcA]
    simpa only [F0, A, z, p, map_add, map_sum, map_mul] using! hConj
  have hPlaneU (i : Fin 16) : ∀ᶠ x : NativePoint (parameterCount N) in 𝓝 0,
      x ((jointIndexEquiv p 2).symm none) = 0 → U i x = 0 := by
    filter_upwards [Metric.ball_mem_nhds 0 hEpsilon] with x hx
    exact fun hn => (hData x hx).2.1 hn i
  have hPDEU (i : Fin 16) :
      (fun x => fderiv ℂ (U i) x (Pi.single ((jointIndexEquiv p 2).symm none) (1 : ℂ))) =ᶠ[𝓝 0]
      (fun x => F0 i (CKActualQuasilinearPDEGerm.sourceTuple p 2 16 U x) +
        ∑ j : Fin 16, ∑ a : Fin 2,
          (A i j a (CKActualQuasilinearPDEGerm.sourceTuple p 2 16 U x) *
            fderiv ℂ (U j) x (Pi.single ((jointIndexEquiv p 2).symm (some (Sum.inr a))) (1 : ℂ)))) := by
    filter_upwards [Metric.ball_mem_nhds 0 hEpsilon] with x hx
    exact (hData x hx).2.2 i
  have hPDEV (i : Fin 16) :
      (fun x => fderiv ℂ (V i) x (Pi.single ((jointIndexEquiv p 2).symm none) (1 : ℂ))) =ᶠ[𝓝 0]
      (fun x => F0 i (CKActualQuasilinearPDEGerm.sourceTuple p 2 16 V x) +
        ∑ j : Fin 16, ∑ a : Fin 2,
          (A i j a (CKActualQuasilinearPDEGerm.sourceTuple p 2 16 V x) *
            fderiv ℂ (V j) x (Pi.single ((jointIndexEquiv p 2).symm (some (Sum.inr a))) (1 : ℂ)))) := by
    filter_upwards [Metric.ball_mem_nhds 0 hEta] with x hx
    exact hMirrorPDE x hx i
  have hUnique := CKActualQuasilinearPDEGerm.actual_analytic_germ_unique p 2 16 F0 A hF0 hA
    U V hU hV hPlaneU hMirrorPlane hPDEU hPDEV
  filter_upwards [hUnique] with x hx
  funext i
  have he := congrArg (starRingEnd ℂ) (congrFun hx i)
  simpa only [U, V, nativeMirror, coordinateConjugate, starRingEnd_self_apply] using! he.symm

private def jointConjugate (N : Nat) (w : CoefficientBase (FiniteParameters N × ℂ)) :
    CoefficientBase (FiniteParameters N × ℂ) :=
  ((coordinateConjugate w.1.1, conj w.1.2), coordinateConjugate w.2)

private def coordinateEquiv (N : Nat) :
    NativePoint (parameterCount N) ≃ₗᵢ[ℂ] CoefficientBase (FiniteParameters N × ℂ) :=
  (baseIsometry (parameterCount N)).symm.trans (jointCoefficientIsometry (FiniteParameters N))

private theorem joint_inverse_literal (N : Nat) (w : CoefficientBase (FiniteParameters N × ℂ)) :
    (jointCoefficientIsometry (FiniteParameters N)).symm w =
      (((w.1.1, w.2 (chartIndex 0)),
        (w.2 normalCoordinate, fun a : Fin 2 => w.2 (chartIndex a.succ.succ))), w.1.2) := rfl

/-- Literal inverse coordinates,including every c/t/z/y/Lambda slot.
This uses sourceCoordinates and the actual pointInverseCLM,not a free
real-coordinate or frame intertwining witness. -/
private theorem coordinate_inverse_conjugate (N : Nat)
    (w : CoefficientBase (FiniteParameters N × ℂ)) :
    (coordinateEquiv N).symm (jointConjugate N w) =
      coordinateConjugate ((coordinateEquiv N).symm w) := by
  funext j
  change sourceCoordinates (parameterCount N)
      (((jointCoefficientIsometry (FiniteParameters N)).symm (jointConjugate N w)), 0)
        (Sum.inl (jointIndexEquiv (parameterCount N + 2) 2 j)) =
    conj (sourceCoordinates (parameterCount N)
      (((jointCoefficientIsometry (FiniteParameters N)).symm w), 0)
        (Sum.inl (jointIndexEquiv (parameterCount N + 2) 2 j)))
  rw [joint_inverse_literal, joint_inverse_literal]
  cases hj : jointIndexEquiv (parameterCount N + 2) 2 j with
  | none => simp only [sourceCoordinates, jointConjugate, coordinateConjugate]
  | some s =>
    cases s with
    | inr a => simp only [sourceCoordinates, jointConjugate, coordinateConjugate]
    | inl i =>
      cases hi : parameterIndexEquiv (parameterCount N) i with
      | inl k => simp only [sourceCoordinates, hi, jointConjugate, coordinateConjugate]
      | inr k => fin_cases k <;> simp [sourceCoordinates, hi, jointConjugate, coordinateConjugate]

private def cState (U : State) : State := fun row c => conj (U row c)

private theorem encode_conjugate (U : State) :
    coordinateConjugate (stateIsometry U) = stateIsometry (cState U) := by
  funext i
  rfl

private theorem cState_sub_unit (U : State) : cState (U - unitState) = cState U - unitState := by
  funext row c
  cases row <;> cases c <;> simp [cState, unitState, unitProfile, map_sub]

private theorem correction_recovery (N : Nat)
    (VC : Fin 16 → NativePoint (parameterCount N) → ℂ)
    (w : CoefficientBase (FiniteParameters N × ℂ)) :
    (fun i => nativeCorrection N VC i ((coordinateEquiv N).symm w)) =
      stateIsometry (liftedState N VC w - unitState) := by
  funext i
  change stateIsometry (liftedState N VC
      (coordinateEquiv N ((coordinateEquiv N).symm w)) - unitState) i = _
  rw [(coordinateEquiv N).apply_symm_apply]

/-- Same recovered actual X/phi,joint COMPLEX amplitude/Lambda/Point germ.
No hidden VC16 reality/no new family selection/no PDE or uniqueness witness.
q0=Lambda0=0. Physical sigma/reality/signature remain separate. -/
theorem same_selected_constraint_reflection (N : Nat) (rB : ℝ)
    (VC : Fin 16 → NativePoint (parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → ActualGaussianFiniteCKAdapter.NativePoint (parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    let UC := jointState (parameterCount N) 0 0 VC
    ∀ᶠ w : CoefficientBase (FiniteParameters N × ℂ) in 𝓝 0,
      recoveredX UC (coordinateConjugate w.1.1, conj w.1.2) (coordinateConjugate w.2) =
        coordinateConjugate (recoveredX UC w.1 w.2) ∧
      recoveredPhi UC (coordinateConjugate w.1.1, conj w.1.2) (coordinateConjugate w.2) =
        conj (recoveredPhi UC w.1 w.2) := by
  have hNative := same_selected_native_correction_reflection N rB VC r VG hr hContract
  have ht : Tendsto (fun w : CoefficientBase (FiniteParameters N × ℂ) =>
      (coordinateEquiv N).symm w) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (coordinateEquiv N).symm.continuous.tendsto 0
  filter_upwards [ht.eventually hNative] with w hw
  rw [← coordinate_inverse_conjugate N w] at hw
  have hCorrection : stateIsometry (liftedState N VC (jointConjugate N w) - unitState) =
      coordinateConjugate (stateIsometry (liftedState N VC w - unitState)) := by
    simpa only [correction_recovery] using hw
  rw [encode_conjugate] at hCorrection
  have hState := stateIsometry.injective hCorrection
  rw [cState_sub_unit] at hState
  have hLift := congrArg (fun U : State => U + unitState) hState
  simp only [sub_add_cancel] at hLift
  constructor
  · funext k
    exact congrArg (fun U : State => U none (.inl k)) hLift
  · exact congrArg (fun U : State => U none (.inr ())) hLift

end ProjectiveTwistorEinsteinGerms.ActualSelectedConstraintReflection


set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGaussianMetricJetReflection

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open ActualGaussianFirstOrderSystem
open scoped BigOperators Topology ComplexConjugate Matrix.Norms.Elementwise
open Filter

/-- The metric9 and first-spatial-jet27 slots,with no symmetry quotient. -/
def jetIndexEquiv : (Option SpatialIndex × SpatialIndex × SpatialIndex) ≃ Fin 36 :=
  (((finSuccEquiv 3).symm).prodCongr
    (finProdFinEquiv : SpatialIndex × SpatialIndex ≃ Fin 9)).trans
      (finProdFinEquiv : Fin 4 × Fin 9 ≃ Fin 36)

/-- Literal0/1 encoder and decoder; ordinary matrix multiplication/inverse
on the original MetricJet is not replaced by coordinatewise operations. -/
def jetLinearEquiv : MetricJet ≃ₗ[ℂ] (Fin 36 → ℂ) where
  toFun w z := match (jetIndexEquiv.symm z).1 with
    | none => w.1 (jetIndexEquiv.symm z).2.1 (jetIndexEquiv.symm z).2.2
    | some a => w.2 a (jetIndexEquiv.symm z).2.1 (jetIndexEquiv.symm z).2.2
  invFun u := ((fun i j => u (jetIndexEquiv (none, i, j))),
    fun a i j => u (jetIndexEquiv (some a, i, j)))
  left_inv w := by
    apply Prod.ext
    · funext i j
      change (match (jetIndexEquiv.symm (jetIndexEquiv (none, i, j))).1 with
        | none => w.1 (jetIndexEquiv.symm (jetIndexEquiv (none, i, j))).2.1
            (jetIndexEquiv.symm (jetIndexEquiv (none, i, j))).2.2
        | some a => w.2 a (jetIndexEquiv.symm (jetIndexEquiv (none, i, j))).2.1
            (jetIndexEquiv.symm (jetIndexEquiv (none, i, j))).2.2) = w.1 i j
      rw [Equiv.symm_apply_apply]
    · funext a i j
      change (match (jetIndexEquiv.symm (jetIndexEquiv (some a, i, j))).1 with
        | none => w.1 (jetIndexEquiv.symm (jetIndexEquiv (some a, i, j))).2.1
            (jetIndexEquiv.symm (jetIndexEquiv (some a, i, j))).2.2
        | some b => w.2 b (jetIndexEquiv.symm (jetIndexEquiv (some a, i, j))).2.1
            (jetIndexEquiv.symm (jetIndexEquiv (some a, i, j))).2.2) = w.2 a i j
      rw [Equiv.symm_apply_apply]
  right_inv u := by
    funext z
    change (match (jetIndexEquiv.symm z).1 with
      | none => u (jetIndexEquiv (none, (jetIndexEquiv.symm z).2.1, (jetIndexEquiv.symm z).2.2))
      | some a => u (jetIndexEquiv (some a, (jetIndexEquiv.symm z).2.1, (jetIndexEquiv.symm z).2.2))) = u z
    have hz := jetIndexEquiv.apply_symm_apply z
    rcases h : jetIndexEquiv.symm z with ⟨tag, i, j⟩
    have he : jetIndexEquiv (tag, i, j) = z := by simpa only [h] using hz
    cases tag with
    | none => simpa only [h] using! congrArg u he
    | some a => simpa only [h] using! congrArg u he
  map_add' u v := by
    funext z
    simp only [Pi.add_apply]
    cases h : (jetIndexEquiv.symm z).1 with
    | none => rfl
    | some a => rfl
  map_smul' c u := by
    funext z
    simp only [Pi.smul_apply]
    cases h : (jetIndexEquiv.symm z).1 with
    | none => rfl
    | some a => rfl

/-- This isometry preserves the original max/sup norms exactly. All proof
bodies are inline: no private helper is exposed by a computed public def. -/
def jetIsometry : MetricJet ≃ₗᵢ[ℂ] (Fin 36 → ℂ) :=
  LinearIsometryEquiv.ofBounds jetLinearEquiv
    (by
      intro w
      apply (pi_norm_le_iff_of_nonneg (norm_nonneg w)).mpr
      intro z
      change ‖(match (jetIndexEquiv.symm z).1 with
        | none => w.1 (jetIndexEquiv.symm z).2.1 (jetIndexEquiv.symm z).2.2
        | some a => w.2 a (jetIndexEquiv.symm z).2.1 (jetIndexEquiv.symm z).2.2)‖ ≤ ‖w‖
      cases h : (jetIndexEquiv.symm z).1 with
      | none =>
        exact ((norm_le_pi_norm (w.1 (jetIndexEquiv.symm z).2.1)
          (jetIndexEquiv.symm z).2.2).trans
            (norm_le_pi_norm w.1 (jetIndexEquiv.symm z).2.1)).trans (norm_fst_le w)
      | some a =>
        exact (((norm_le_pi_norm (w.2 a (jetIndexEquiv.symm z).2.1)
          (jetIndexEquiv.symm z).2.2).trans
            (norm_le_pi_norm (w.2 a) (jetIndexEquiv.symm z).2.1)).trans
              (norm_le_pi_norm w.2 a)).trans (norm_snd_le w))
    (by
      intro u
      change ‖(((fun i j => u (jetIndexEquiv (none, i, j))),
        fun a i j => u (jetIndexEquiv (some a, i, j))) : MetricJet)‖ ≤ ‖u‖
      rw [Prod.norm_def]
      apply max_le
      · apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
        intro i
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
        intro j
        exact norm_le_pi_norm u (jetIndexEquiv (none, i, j))
      · apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
        intro a
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
        intro i
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr
        intro j
        exact norm_le_pi_norm u (jetIndexEquiv (some a, i, j)))

/-- Actual entrywise conjugation; no index transpose or spatial/time swap. -/
def kappa (w : MetricJet) : MetricJet :=
  ((fun i j => conj (w.1 i j)), fun a i j => conj (w.2 a i j))

theorem kappa_kappa (w : MetricJet) : kappa (kappa w) = w := by
  apply Prod.ext
  · funext i j; exact starRingEnd_self_apply (w.1 i j)
  · funext a i j; exact starRingEnd_self_apply (w.2 a i j)

theorem jetIsometry_kappa (w : MetricJet) :
    jetIsometry (kappa w) = fun z => conj (jetIsometry w z) := by
  funext z
  change (match (jetIndexEquiv.symm z).1 with
    | none => conj (w.1 (jetIndexEquiv.symm z).2.1 (jetIndexEquiv.symm z).2.2)
    | some a => conj (w.2 a (jetIndexEquiv.symm z).2.1 (jetIndexEquiv.symm z).2.2)) =
      conj (match (jetIndexEquiv.symm z).1 with
        | none => w.1 (jetIndexEquiv.symm z).2.1 (jetIndexEquiv.symm z).2.2
        | some a => w.2 a (jetIndexEquiv.symm z).2.1 (jetIndexEquiv.symm z).2.2)
  cases h : (jetIndexEquiv.symm z).1 with
  | none => rfl
  | some a => rfl

private theorem decode_kappa (u : Fin 36 → ℂ) :
    jetIsometry.symm (fun z => conj (u z)) = kappa (jetIsometry.symm u) := by
  apply jetIsometry.injective
  rw [jetIsometry.apply_symm_apply, jetIsometry_kappa, jetIsometry.apply_symm_apply]

theorem norm_kappa (w : MetricJet) : ‖kappa w‖ = ‖w‖ := by
  have hn : ‖(fun z => conj (jetIsometry w z))‖ = ‖jetIsometry w‖ := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (jetIsometry w))).mpr
      intro z
      simpa only [Complex.norm_conj] using norm_le_pi_norm (jetIsometry w) z
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (fun z => conj (jetIsometry w z)))).mpr
      intro z
      simpa only [Complex.norm_conj] using norm_le_pi_norm (fun z => conj (jetIsometry w z)) z
  calc
    ‖kappa w‖ = ‖jetIsometry (kappa w)‖ := (jetIsometry.norm_map _).symm
    _ = ‖(fun z => conj (jetIsometry w z))‖ := congrArg norm (jetIsometry_kappa w)
    _ = ‖jetIsometry w‖ := hn
    _ = ‖w‖ := jetIsometry.norm_map w

/-- Actual complex analyticity transported from the accepted36-dimensional
finite-Pi coefficient reconstruction theorem,not from real analyticity. -/
theorem analyticAt_conjugate_reflection (f : MetricJet → ℂ) (w : MetricJet)
    (hf : AnalyticAt ℂ f (kappa w)) :
    AnalyticAt ℂ (fun z => conj (f (kappa z))) w := by
  let F : (Fin 36 → ℂ) → ℂ := fun u => f (jetIsometry.symm u)
  have hbase : jetIsometry.symm (fun i => conj (jetIsometry w i)) = kappa w := by
    rw [decode_kappa, jetIsometry.symm_apply_apply]
  have hF : AnalyticAt ℂ F (fun i => conj (jetIsometry w i)) := by
    simpa only [F, Function.comp_apply] using!
      hf.comp_of_eq (jetIsometry.symm.toContinuousLinearEquiv.analyticAt _) hbase
  have hR := FinitePiAnalyticReflection.analyticAt_conjugate_reflection 36 F (jetIsometry w) hF
  have hComp : AnalyticAt ℂ (fun z : MetricJet =>
      conj (F (fun i => conj (jetIsometry z i)))) w := by
    simpa only [Function.comp_apply] using!
      hR.comp (jetIsometry.toContinuousLinearEquiv.analyticAt w)
  apply hComp.congr
  exact Filter.Eventually.of_forall (fun z => by
    change conj (f (jetIsometry.symm (fun i => conj (jetIsometry z i)))) = conj (f (kappa z))
    rw [decode_kappa, jetIsometry.symm_apply_apply])

/-- The actual Frechet derivative formula transported through the SAME
linear isometry. Its derivative is computed internally from fderiv f. -/
theorem fderiv_conjugate_reflection_apply (f : MetricJet → ℂ) (w v : MetricJet)
    (hf : AnalyticAt ℂ f (kappa w)) :
    fderiv ℂ (fun z => conj (f (kappa z))) w v =
      conj (fderiv ℂ f (kappa w) (kappa v)) := by
  let F : (Fin 36 → ℂ) → ℂ := fun u => f (jetIsometry.symm u)
  let D : MetricJet →L[ℂ] ℂ := fderiv ℂ f (kappa w)
  let L : (Fin 36 → ℂ) →L[ℂ] ℂ :=
    D.comp jetIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hbase : jetIsometry.symm (fun i => conj (jetIsometry w i)) = kappa w := by
    rw [decode_kappa, jetIsometry.symm_apply_apply]
  have hAt : HasFDerivAt f D (jetIsometry.symm (fun i => conj (jetIsometry w i))) := by
    rw [hbase]
    exact hf.differentiableAt.hasFDerivAt
  have hF : HasFDerivAt F L (fun i => conj (jetIsometry w i)) := by
    simpa only [F, L, Function.comp_def] using!
      hAt.comp (fun i => conj (jetIsometry w i))
        jetIsometry.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hR := FinitePiAnalyticReflection.hasFDerivAt_conjugate_reflection 36 F (jetIsometry w) L hF
  let R : (Fin 36 → ℂ) →L[ℂ] ℂ :=
    (starL ℂ).toContinuousLinearMap.comp (L.comp (starL ℂ).toContinuousLinearMap)
  have hComp : HasFDerivAt (fun z : MetricJet =>
      conj (F (fun i => conj (jetIsometry z i))))
      (R.comp jetIsometry.toContinuousLinearEquiv.toContinuousLinearMap) w := by
    simpa only [R, Function.comp_def] using!
      hR.comp w jetIsometry.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hActual : HasFDerivAt (fun z : MetricJet => conj (f (kappa z)))
      (R.comp jetIsometry.toContinuousLinearEquiv.toContinuousLinearMap) w :=
    hComp.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun z => by
      change conj (f (kappa z)) = conj (f (jetIsometry.symm (fun i => conj (jetIsometry z i))))
      rw [decode_kappa, jetIsometry.symm_apply_apply]))
  calc
    _ = (R.comp jetIsometry.toContinuousLinearEquiv.toContinuousLinearMap) v :=
      congrArg (fun A : MetricJet →L[ℂ] ℂ => A v) hActual.fderiv
    _ = conj (D (kappa v)) := by
      change conj (D (jetIsometry.symm (fun i => conj (jetIsometry v i)))) = conj (D (kappa v))
      rw [decode_kappa, jetIsometry.symm_apply_apply]

/- Every inverse below fixes the actual Matrix.inv instance explicitly.
Matrix.of seals the literal matrix input;SpatialMatrix/Pi aliases must not
choose Pi.instInv when elaborating the entrywise lambda. -/
private theorem inverse_conjugate (G : Matrix SpatialIndex SpatialIndex ℂ) :
    @Inv.inv (Matrix SpatialIndex SpatialIndex ℂ) Matrix.inv
      (Matrix.of (fun i j => conj (G i j))) =
    Matrix.of (fun i j => conj ((@Inv.inv (Matrix SpatialIndex SpatialIndex ℂ) Matrix.inv
      (Matrix.of G)) i j)) := by
  change (@Inv.inv (Matrix SpatialIndex SpatialIndex ℂ) Matrix.inv
    (Matrix.of G).conjTranspose.transpose) =
      ((@Inv.inv (Matrix SpatialIndex SpatialIndex ℂ) Matrix.inv
        (Matrix.of G)).conjTranspose.transpose)
  rw [Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv]

/-- The literal connection coefficient commutes with entry conjugation for
every jet,using the SAME ordinary total inverse even off the unit locus. -/
theorem connectionCoefficient_conjugate (w : MetricJet) (i j k : SpatialIndex) :
    connectionCoefficient i j k (kappa w) = conj (connectionCoefficient i j k w) := by
  change (∑ l : SpatialIndex,
    (@Inv.inv (Matrix SpatialIndex SpatialIndex ℂ) Matrix.inv
      (Matrix.of (fun a b => conj (w.1 a b)))) k l *
      ((conj (w.2 i j l) + conj (w.2 j i l) - conj (w.2 l i j)) / 2)) =
    conj (∑ l : SpatialIndex,
      (@Inv.inv (Matrix SpatialIndex SpatialIndex ℂ) Matrix.inv (Matrix.of w.1)) k l *
        ((w.2 i j l + w.2 j i l - w.2 l i j) / 2))
  rw [inverse_conjugate, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [map_mul, map_div₀, map_add, map_sub, map_ofNat]
  rfl

/-- Actual DF reflection at any ordinary-inverse unit jet. No separate
unit,analyticity,DF or reflection witness at kappa w is an input. -/
theorem fderiv_connectionCoefficient_conjugate (w v : MetricJet)
    (hw : w.1.det ≠ 0) (i j k : SpatialIndex) :
    fderiv ℂ (connectionCoefficient i j k) (kappa w) (kappa v) =
      conj (fderiv ℂ (connectionCoefficient i j k) w v) := by
  have hAn : AnalyticAt ℂ (connectionCoefficient i j k) (kappa (kappa w)) := by
    simpa only [kappa_kappa] using! analyticAt_connectionCoefficient w hw i j k
  have hD := fderiv_conjugate_reflection_apply (connectionCoefficient i j k)
    (kappa w) (kappa v) hAn
  have he : (fun z : MetricJet => conj (connectionCoefficient i j k (kappa z))) =
      connectionCoefficient i j k := by
    funext z
    rw [connectionCoefficient_conjugate]
    exact starRingEnd_self_apply (connectionCoefficient i j k z)
  rw [he] at hD
  simpa only [kappa_kappa] using! hD

end ProjectiveTwistorEinsteinGerms.ActualGaussianMetricJetReflection


namespace ProjectiveTwistorEinsteinGerms.ActualSelectedGaussianInitialReflection

open FixedTangent PlaneWaves ComplexConjugate CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintPrincipal
open ActualConstraintJets ActualConstraintFirstOrderIntegrability ActualConstraintJointLambdaSolution
open ActualFiniteWaveConstraintData ActualSelectedSeedReflection ActualPointAnalyticReflection
open ActualSelectedSeedSpatialReflection ActualSelectedSeedConnectionReflection
open ActualSelectedConstraintReflection
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- SAME literal G0 of the given contract. Public computed body,not a choice. -/
def initialGamma (N : Nat)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint (parameterCount N) → ℂ)
    (p : FiniteParameters N × ℂ) : SpatialField :=
  let UC := jointState (parameterCount N) 0 0 VC
  fun x i j => recoveredPhi UC p x ^ 4 * Mbar N p.1 x i j

/-- SAME literal K0,using actual conformalKilling of the recovered X. -/
def initialK (N : Nat)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint (parameterCount N) → ℂ)
    (p : FiniteParameters N × ℂ) : SpatialField :=
  let UC := jointState (parameterCount N) 0 0 VC
  fun x i j => (recoveredPhi UC p x ^ 2)⁻¹ *
    (selectedSigma N p.1 x i j + conformalKilling (Mbar N p.1) (recoveredX UC p) x i j)

private def paramConjugate (N : Nat) (p : FiniteParameters N × ℂ) : FiniteParameters N × ℂ :=
  (coordinateConjugate p.1, conj p.2)

private def jointConjugate (N : Nat) (w : CoefficientBase (FiniteParameters N × ℂ)) :
    CoefficientBase (FiniteParameters N × ℂ) := (paramConjugate N w.1, coordinateConjugate w.2)

private def seedCLM (N : Nat) : CoefficientBase (FiniteParameters N × ℂ) →L[ℂ]
    CoefficientBase (FiniteParameters N) :=
  ((ContinuousLinearMap.fst ℂ (FiniteParameters N) ℂ).comp
    (ContinuousLinearMap.fst ℂ (FiniteParameters N × ℂ) Point)).prod
      (ContinuousLinearMap.snd ℂ (FiniteParameters N × ℂ) Point)

private theorem first_joint_reflection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (sigma : E → E) (F : E → Point → ℂ) (w : CoefficientBase E)
    (hAn : AnalyticAt ℂ (fun v : CoefficientBase E => F v.1 v.2) w)
    (hLaw : ∀ᶠ v : CoefficientBase E in 𝓝 w,
      F (sigma v.1) (coordinateConjugate v.2) = conj (F v.1 v.2)) (a : SpatialIndex) :
    spatialPartial a (F (sigma w.1)) (coordinateConjugate w.2) =
      conj (spatialPartial a (F w.1) w.2) := by
  have hDouble (y : Point) : coordinateConjugate (coordinateConjugate y) = y :=
    (coordinateConjugate_involutive_and_norm (ι := Index)).1 y
  have hCont : Continuous (fun y : Point => (w.1, coordinateConjugate y)) :=
    continuous_const.prodMk (continuous_pi
      (fun i => Complex.continuous_conj.comp (continuous_apply i)))
  have hPair : (w.1, coordinateConjugate (coordinateConjugate w.2)) = w := by
    rw [hDouble]
  have ht : Tendsto (fun y : Point => (w.1, coordinateConjugate y))
      (𝓝 (coordinateConjugate w.2)) (𝓝 w) := by
    simpa only [hPair] using (hCont.continuousAt (x := coordinateConjugate w.2)).tendsto
  have he : F (sigma w.1) =ᶠ[𝓝 (coordinateConjugate w.2)] reflectField (F w.1) := by
    filter_upwards [ht.eventually hLaw] with y hy
    change F (sigma w.1) (coordinateConjugate (coordinateConjugate y)) =
      conj (F w.1 (coordinateConjugate y)) at hy
    rw [hDouble] at hy
    exact hy
  have h := family_spatial_jets_of_reflection_germ F (F (sigma w.1)) w.1
    (coordinateConjugate w.2)
    (by simpa only [coordinateConjugate, starRingEnd_self_apply] using! hAn) he
  simpa only [coordinateConjugate, starRingEnd_self_apply] using! h.2.1 a

private theorem lower_analytic {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (M : P → SpatialField) (X : P → VectorField) (w : CoefficientBase P)
    (hM : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => M v.1 v.2 i j) w)
    (hX : ∀ k, AnalyticAt ℂ (fun v : CoefficientBase P => X v.1 v.2 k) w) (j : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase P => lowerField (M v.1) (X v.1) v.2 j) w := by
  unfold lowerField
  apply Finset.analyticAt_fun_sum
  intro k _
  exact (hM j k).fun_mul (hX k)

private theorem killing_analytic {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    (M : P → SpatialField) (X : P → VectorField) (w : CoefficientBase P)
    (hM : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase P => M v.1 v.2 i j) w)
    (hX : ∀ k, AnalyticAt ℂ (fun v : CoefficientBase P => X v.1 v.2 k) w)
    (hd : (M w.1 w.2).det ≠ 0) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : CoefficientBase P => conformalKilling (M v.1) (X v.1) v.2 i j) w := by
  have hL (k : SpatialIndex) := lower_analytic M X w hM hX k
  have hCov (a b : SpatialIndex) : AnalyticAt ℂ (fun v : CoefficientBase P =>
      covariantLower (M v.1) (lowerField (M v.1) (X v.1)) v.2 a b) w := by
    unfold covariantLower
    apply (analyticAt_joint_spatialPartial (hL b) a).fun_sub
    apply Finset.analyticAt_fun_sum
    intro k _
    exact (analyticAt_joint_connection3 M hM hd a b k).fun_mul (hL k)
  have hDiv : AnalyticAt ℂ (fun v : CoefficientBase P => divergenceUpper (M v.1) (X v.1) v.2) w := by
    unfold divergenceUpper
    apply Finset.analyticAt_fun_sum
    intro a _
    apply (analyticAt_joint_spatialPartial (hX a) a).fun_add
    apply Finset.analyticAt_fun_sum
    intro k _
    exact (analyticAt_joint_connection3 M hM hd a k a).fun_mul (hX k)
  exact ((hCov i j).fun_add (hCov j i)).fun_sub ((analyticAt_const.fun_mul (hM i j)).fun_mul hDiv)

private theorem initial_values (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint (parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → ActualGaussianFiniteCKAdapter.NativePoint (parameterCount N) → ℂ) (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    ∀ᶠ w : CoefficientBase (FiniteParameters N × ℂ) in 𝓝 0,
      (∀ i j, AnalyticAt ℂ (fun v : CoefficientBase (FiniteParameters N × ℂ) =>
        initialGamma N VC v.1 v.2 i j) w ∧
        AnalyticAt ℂ (fun v : CoefficientBase (FiniteParameters N × ℂ) => initialK N VC v.1 v.2 i j) w) ∧
      (∀ i j, initialGamma N VC (paramConjugate N w.1) (coordinateConjugate w.2) i j =
        conj (initialGamma N VC w.1 w.2 i j)) ∧
      (∀ i j, initialK N VC (paramConjugate N w.1) (coordinateConjugate w.2) i j =
        conj (initialK N VC w.1 w.2 i j)) := by
  let UC := jointState (parameterCount N) 0 0 VC
  let X := recoveredX UC
  let phi := recoveredPhi UC
  let M : (FiniteParameters N × ℂ) → SpatialField := fun p => Mbar N p.1
  have hReal := same_selected_constraint_reflection N rB VC r VG hr hContract
  rcases hContract with ⟨_hUC, hX, hp, _hEv, hData, _hRows, _hSpatial, _hTime, _hPlane⟩
  obtain ⟨s, hs, hSeed⟩ := exists_joint_seed_connection_reflection_ball N
  have ht : Tendsto (seedCLM N) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (seedCLM N).continuous.tendsto 0
  have hDomain : ∀ᶠ w : CoefficientBase (FiniteParameters N × ℂ) in 𝓝 0,
      w ∈ Metric.ball 0 r ∧ seedCLM N w ∈ Metric.ball 0 s := by
    filter_upwards [Metric.ball_mem_nhds 0 hr,
      ht.eventually (Metric.ball_mem_nhds 0 hs)] with w hw hSeed
    exact ⟨hw, hSeed⟩
  have hLower : ∀ᶠ w : CoefficientBase (FiniteParameters N × ℂ) in 𝓝 0, ∀ j : SpatialIndex,
      lowerField (Mbar N (coordinateConjugate w.1.1)) (X (paramConjugate N w.1))
        (coordinateConjugate w.2) j = conj (lowerField (Mbar N w.1.1) (X w.1) w.2 j) := by
    filter_upwards [hReal] with w hw
    intro j
    unfold lowerField
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hm := congrArg (fun A : SpatialMatrix => A j k) (literal_selected_seed_reflection N w.1.1 w.2).1
    have hx : X (paramConjugate N w.1) (coordinateConjugate w.2) k =
        conj (X w.1 w.2 k) := congrFun hw.1 k
    simpa only [map_mul] using!
      congrArg₂ (fun a b : ℂ => a * b) hm hx
  filter_upwards [hDomain, hReal, hReal.eventually_nhds, hLower, hLower.eventually_nhds]
    with w hw hRw hRLocal hLw hLLocal
  rcases hSeed (seedCLM N w) hw.2 with ⟨hd, _h00, _hkd, _hk00, hM, _hS, hSigma, hC⟩
  have hm (i j : SpatialIndex) : AnalyticAt ℂ
      (fun v : CoefficientBase (FiniteParameters N × ℂ) => M v.1 v.2 i j) w :=
    (hM i j).1.comp ((seedCLM N).analyticAt w)
  have hsig (i j : SpatialIndex) : AnalyticAt ℂ
      (fun v : CoefficientBase (FiniteParameters N × ℂ) => selectedSigma N v.1.1 v.2 i j) w :=
    (hSigma i j).1.comp ((seedCLM N).analyticAt w)
  have hx (k : SpatialIndex) : AnalyticAt ℂ
      (fun v : CoefficientBase (FiniteParameters N × ℂ) => X v.1 v.2 k) w :=
    ((ContinuousLinearMap.proj k : SpatialVector →L[ℂ] ℂ).analyticAt _).comp (hX w hw.1)
  have hphi := hp w hw.1
  have hphiUnit := (hData w hw.1).2.2.2
  have hMV (i j : SpatialIndex) := congrArg (fun A : SpatialMatrix => A i j)
    (literal_selected_seed_reflection N w.1.1 w.2).1
  have hSV (i j : SpatialIndex) := congrArg (fun A : SpatialMatrix => A i j)
    (literal_selected_seed_reflection N w.1.1 w.2).2.2
  have hXV (k : SpatialIndex) : X (paramConjugate N w.1) (coordinateConjugate w.2) k =
      conj (X w.1 w.2 k) := congrFun hRw.1 k
  have hG (i j k : SpatialIndex) :
      connection3 (Mbar N (coordinateConjugate w.1.1)) (coordinateConjugate w.2) i j k =
        conj (connection3 (Mbar N w.1.1) w.2 i j k) := (hC.2.2 i j k).2.1
  have hDX (a k : SpatialIndex) :
      spatialPartial a (fun y => X (paramConjugate N w.1) y k) (coordinateConjugate w.2) =
      conj (spatialPartial a (fun y => X w.1 y k) w.2) :=
    first_joint_reflection (paramConjugate N) (fun p y => X p y k) w (hx k)
      (hRLocal.mono (fun v hv => congrFun hv.1 k)) a
  have hDL (a j : SpatialIndex) :
      spatialPartial a (fun y => lowerField (Mbar N (coordinateConjugate w.1.1))
        (X (paramConjugate N w.1)) y j) (coordinateConjugate w.2) =
      conj (spatialPartial a (fun y => lowerField (Mbar N w.1.1) (X w.1) y j) w.2) :=
    first_joint_reflection (paramConjugate N) (fun p y => lowerField (M p) (X p) y j) w
      (lower_analytic M X w hm hx j) (hLLocal.mono (fun v hv => hv j)) a
  have hLX (i j : SpatialIndex) :
      conformalKilling (Mbar N (coordinateConjugate w.1.1)) (X (paramConjugate N w.1))
        (coordinateConjugate w.2) i j = conj (conformalKilling (Mbar N w.1.1) (X w.1) w.2 i j) := by
    simp only [conformalKilling, covariantLower, divergenceUpper, hDL, hLw, hDX, hG, hXV, hMV,
      map_add, map_sub, map_sum, map_mul, map_div₀, map_ofNat]
  have hPV : phi (paramConjugate N w.1) (coordinateConjugate w.2) =
      conj (phi w.1 w.2) := hRw.2
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    refine ⟨?_, ?_⟩
    · simpa only [initialGamma] using! (hphi.fun_pow 4).fun_mul (hm i j)
    · simpa only [initialK] using!
        ((hphi.fun_pow 2).fun_inv (pow_ne_zero 2 hphiUnit)).fun_mul
          ((hsig i j).fun_add (killing_analytic M X w hm hx hd i j))
  · intro i j
    change phi (paramConjugate N w.1) (coordinateConjugate w.2) ^ 4 *
        Mbar N (coordinateConjugate w.1.1) (coordinateConjugate w.2) i j =
      conj (phi w.1 w.2 ^ 4 * Mbar N w.1.1 w.2 i j)
    rw [hPV, hMV]
    simp only [map_mul, map_pow]
  · intro i j
    change (phi (paramConjugate N w.1) (coordinateConjugate w.2) ^ 2)⁻¹ *
        (selectedSigma N (coordinateConjugate w.1.1) (coordinateConjugate w.2) i j +
          conformalKilling (Mbar N (coordinateConjugate w.1.1)) (X (paramConjugate N w.1))
            (coordinateConjugate w.2) i j) =
      conj ((phi w.1 w.2 ^ 2)⁻¹ *
        (selectedSigma N w.1.1 w.2 i j + conformalKilling (Mbar N w.1.1) (X w.1) w.2 i j))
    rw [hPV, hSV, hLX]
    simp only [map_mul, map_inv₀, map_pow, map_add]

/-- The actual 9+9+27 initial state,not independent P data. -/
def initialState45 (N : Nat)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint (parameterCount N) → ℂ)
    (w : CoefficientBase (FiniteParameters N × ℂ)) : ActualGaussianFirstOrderSystem.State :=
  ActualGaussianFirstOrderSystem.actualState (initialGamma N VC w.1) (initialK N VC w.1) w.2

/-- Symmetry is derived from the literal selected Mbar/rawS and actual LX;
the P rows differentiate a GLOBAL component equality,not a point equality. -/
theorem initial_state_symmetric (N : Nat)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint (parameterCount N) → ℂ)
    (w : CoefficientBase (FiniteParameters N × ℂ)) :
    ActualGaussianSymmetricRHS.SymmetricRows (initialState45 N VC w) := by
  rcases selected_input_data N with ⟨_hm, _hs, hM, hS, _hm0, _hs0, _hd, _h00⟩
  let UC := jointState (parameterCount N) 0 0 VC
  let X := recoveredX UC
  have hGamma (p : FiniteParameters N × ℂ) (x : Point) (i j : SpatialIndex) :
      initialGamma N VC p x i j = initialGamma N VC p x j i := by
    simp only [initialGamma, hM p.1 x i j]
  have hSigma (c : FiniteParameters N) (x : Point) (i j : SpatialIndex) :
      selectedSigma N c x i j = selectedSigma N c x j i := by
    change rawS N c x i j - Mbar N c x i j *
        ActualTTConstraintSeed.inverseTrace N (amplitudeIsometry N c) x / 3 =
      rawS N c x j i - Mbar N c x j i *
        ActualTTConstraintSeed.inverseTrace N (amplitudeIsometry N c) x / 3
    rw [hS c x i j, hM c x i j]
  have hLX (p : FiniteParameters N × ℂ) (x : Point) (i j : SpatialIndex) :
      conformalKilling (Mbar N p.1) (X p) x i j = conformalKilling (Mbar N p.1) (X p) x j i := by
    unfold conformalKilling
    rw [hM p.1 x i j]
    ring
  have hK (p : FiniteParameters N × ℂ) (x : Point) (i j : SpatialIndex) :
      initialK N VC p x i j = initialK N VC p x j i := by
    change (recoveredPhi UC p x ^ 2)⁻¹ *
        (selectedSigma N p.1 x i j + conformalKilling (Mbar N p.1) (X p) x i j) =
      (recoveredPhi UC p x ^ 2)⁻¹ *
        (selectedSigma N p.1 x j i + conformalKilling (Mbar N p.1) (X p) x j i)
    rw [hSigma p.1 x i j, hLX p x i j]
  intro row i j
  cases row with
  | inl b =>
    refine Fin.cases ?_ (fun k : Fin 1 => ?_) b
    · exact hGamma w.1 w.2 i j
    · exact hK w.1 w.2 i j
  | inr a =>
    exact partial_congr (Filter.Eventually.of_forall (fun y => hGamma w.1 y i j)) a

/-- SAME selected X/phi,G0/K0 and all ACTUAL P27. Gamma at the origin is
derived to be I,not a seed-unit witness. No full Gaussian-flow conclusion. -/
theorem same_selected_initial_data_reflection (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint (parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → ActualGaussianFiniteCKAdapter.NativePoint (parameterCount N) → ℂ) (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    initialGamma N VC (0, 0) 0 = (1 : SpatialMatrix) ∧
    ∀ᶠ w : CoefficientBase (FiniteParameters N × ℂ) in 𝓝 0,
      (∀ i j, AnalyticAt ℂ (fun v : CoefficientBase (FiniteParameters N × ℂ) =>
        initialGamma N VC v.1 v.2 i j) w ∧
        AnalyticAt ℂ (fun v : CoefficientBase (FiniteParameters N × ℂ) => initialK N VC v.1 v.2 i j) w) ∧
      initialState45 N VC ((coordinateConjugate w.1.1, conj w.1.2), coordinateConjugate w.2) =
        (fun row i j => conj (initialState45 N VC w row i j)) ∧
      (∀ a i j, spatialPartial a (fun y => initialGamma N VC (coordinateConjugate w.1.1, conj w.1.2) y i j)
          (coordinateConjugate w.2) =
        conj (spatialPartial a (fun y => initialGamma N VC w.1 y i j) w.2)) := by
  constructor
  · have hp0 := (hContract.2.2.2.2.2.2.2.2 0 (Metric.mem_ball_self hr) rfl).2.2.1
    change recoveredPhi (jointState (parameterCount N) 0 0 VC)
      ((0 : FiniteParameters N), (0 : ℂ)) (0 : Point) = 1 at hp0
    have hM0 := (selected_input_data N).2.2.2.2.1 (0 : Point)
    funext i j
    simp only [initialGamma, hp0, one_pow, one_mul, hM0]
  · have hVals := initial_values N rB VC r VG hr hContract
    filter_upwards [hVals, hVals.eventually_nhds] with w hw hLocal
    have hP (a i j : SpatialIndex) :
        spatialPartial a (fun y => initialGamma N VC (paramConjugate N w.1) y i j)
          (coordinateConjugate w.2) =
        conj (spatialPartial a (fun y => initialGamma N VC w.1 y i j) w.2) :=
      first_joint_reflection (paramConjugate N) (fun p y => initialGamma N VC p y i j) w
        (hw.1 i j).1 (hLocal.mono (fun v hv => hv.2.1 i j)) a
    refine ⟨hw.1, ?_, hP⟩
    funext row i j
    cases row with
    | inl b =>
      refine Fin.cases ?_ (fun k : Fin 1 => ?_) b
      · exact hw.2.1 i j
      · exact hw.2.2 i j
    | inr a => exact hP a i j

private def cState45 (U : ActualGaussianFirstOrderSystem.State) : ActualGaussianFirstOrderSystem.State :=
  fun row i j => conj (U row i j)

private theorem symmetrizer_conjugate (U : ActualGaussianFirstOrderSystem.State) :
    ActualGaussianSymmetricRHS.symmetrizer (cState45 U) =
      cState45 (ActualGaussianSymmetricRHS.symmetrizer U) := by
  funext row i j
  rw [ActualGaussianSymmetricRHS.symmetrizer_apply]
  change (conj (U row i j) + conj (U row j i)) / 2 =
    conj (ActualGaussianSymmetricRHS.symmetrizer U row i j)
  rw [ActualGaussianSymmetricRHS.symmetrizer_apply]
  simp only [map_div₀, map_add, map_ofNat]

private theorem encode45_conjugate (U : ActualGaussianFirstOrderSystem.State) :
    ActualGaussianFiniteCKAdapter.stateIsometry (cState45 U) =
      coordinateConjugate (ActualGaussianFiniteCKAdapter.stateIsometry U) := by
  funext i
  rfl

private theorem initial_state_analytic (N : Nat)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint (parameterCount N) → ℂ)
    (w : CoefficientBase (FiniteParameters N × ℂ))
    (h : ∀ i j, AnalyticAt ℂ (fun v : CoefficientBase (FiniteParameters N × ℂ) =>
      initialGamma N VC v.1 v.2 i j) w ∧ AnalyticAt ℂ
        (fun v : CoefficientBase (FiniteParameters N × ℂ) => initialK N VC v.1 v.2 i j) w) :
    AnalyticAt ℂ (initialState45 N VC) w := by
  apply AnalyticAt.pi
  intro row
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  cases row with
  | inl b => exact Fin.cases (h i j).1 (fun _ : Fin 1 => (h i j).2) b
  | inr a => exact analyticAt_joint_spatialPartial (h i j).1 a

private theorem profile_point_conjugate (N : Nat)
    (x : ActualGaussianFiniteCKAdapter.NativePoint (parameterCount N)) :
    ActualGaussianFiniteCKAdapter.profilePoint (parameterCount N) 0 (coordinateConjugate x) =
      jointConjugate N (ActualGaussianFiniteCKAdapter.profilePoint (parameterCount N) 0 x) := by
  apply Prod.ext
  · apply Prod.ext
    · funext j
      simp [ActualGaussianFiniteCKAdapter.profilePoint, ActualGaussianFiniteCKAdapter.nativeParameters,
        ActualGaussianFiniteCKAdapter.nativeParameterCLM, jointConjugate, paramConjugate, coordinateConjugate]
    · simp [ActualGaussianFiniteCKAdapter.profilePoint, ActualGaussianFiniteCKAdapter.nativeParameters,
        ActualGaussianFiniteCKAdapter.nativeParameterCLM, jointConjugate, paramConjugate, coordinateConjugate]
  · funext a
    obtain ⟨b, rfl⟩ := chartIndex.surjective a
    fin_cases b <;> simp [ActualGaussianFiniteCKAdapter.profilePoint,
      ActualGaussianFiniteCKAdapter.initialPointCLM, ActualGaussianFiniteCKAdapter.nativeSpatialCLM,
      gaussianPointCLM, jointConjugate, coordinateConjugate] <;> rfl

/-- Nonzero initialized projected profile:all45 original finite components,
actual P27,original norm and same chosen G0/K0. No zero-profile replacement. -/
theorem same_selected_projected_profile_reflection (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint (parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → ActualGaussianFiniteCKAdapter.NativePoint (parameterCount N) → ℂ) (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    (∀ i, AnalyticAt ℂ (ActualGaussianProjectedCKExistence.projectedProfile (parameterCount N) 0
      (initialGamma N VC) (initialK N VC) i) 0) ∧
    (∀ i x, ActualGaussianProjectedCKExistence.projectedProfile (parameterCount N) 0
      (initialGamma N VC) (initialK N VC) i x =
      ActualGaussianFiniteCKAdapter.nativeProfile (parameterCount N) 0
        (initialGamma N VC) (initialK N VC) i x) ∧
    ∀ᶠ x : ActualGaussianFiniteCKAdapter.NativePoint (parameterCount N) in 𝓝 0, ∀ i : Fin 45,
      ActualGaussianProjectedCKExistence.projectedProfile (parameterCount N) 0
        (initialGamma N VC) (initialK N VC) i (coordinateConjugate x) =
      conj (ActualGaussianProjectedCKExistence.projectedProfile (parameterCount N) 0
        (initialGamma N VC) (initialK N VC) i x) := by
  have hData := (same_selected_initial_data_reflection N rB VC r VG hr hContract).2
  have hAn0 := initial_state_analytic N VC 0 hData.self_of_nhds.1
  have hPoint : AnalyticAt ℂ (ActualGaussianFiniteCKAdapter.profilePoint (parameterCount N) 0) 0 :=
    (analyticAt_const.add ((ActualGaussianFiniteCKAdapter.nativeParameterCLM (parameterCount N)).analyticAt 0)).prod
      ((ActualGaussianFiniteCKAdapter.initialPointCLM (parameterCount N)).analyticAt 0)
  have hz : ActualGaussianFiniteCKAdapter.profilePoint (parameterCount N) 0 0 = 0 :=
    ActualGaussianFiniteCKAdapter.profilePoint_zero (parameterCount N) 0
  have hComp : AnalyticAt ℂ (fun x => initialState45 N VC
      (ActualGaussianFiniteCKAdapter.profilePoint (parameterCount N) 0 x)) 0 :=
    hAn0.comp_of_eq hPoint hz
  constructor
  · intro i
    let E : ActualGaussianFirstOrderSystem.State →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj i : ActualGaussianFiniteCKAdapter.FiniteState →L[ℂ] ℂ).comp
        (ActualGaussianFiniteCKAdapter.stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ActualGaussianSymmetricRHS.symmetrizer)
    simpa only [ActualGaussianProjectedCKExistence.projectedProfile, ActualGaussianFiniteCKAdapter.profileState,
      initialState45, E, Function.comp_apply] using! (E.analyticAt _).comp hComp
  · constructor
    · intro i x
      unfold ActualGaussianProjectedCKExistence.projectedProfile ActualGaussianFiniteCKAdapter.nativeProfile
      have hSym : ActualGaussianSymmetricRHS.SymmetricRows
          (ActualGaussianFiniteCKAdapter.profileState (parameterCount N)
            (initialGamma N VC) (initialK N VC)
            (ActualGaussianFiniteCKAdapter.profilePoint (parameterCount N) 0 x)) :=
        initial_state_symmetric N VC (ActualGaussianFiniteCKAdapter.profilePoint (parameterCount N) 0 x)
      exact congrArg (fun U : ActualGaussianFirstOrderSystem.State =>
        ActualGaussianFiniteCKAdapter.stateIsometry U i)
          ((ActualGaussianSymmetricRHS.symmetrizer_properties _).2.2.mpr hSym)
    · have ht : Tendsto (ActualGaussianFiniteCKAdapter.profilePoint (parameterCount N) 0) (𝓝 0) (𝓝 0) := by
        simpa only [hz] using hPoint.continuousAt.tendsto
      filter_upwards [ht.eventually hData] with x hx
      have hState : initialState45 N VC
          (ActualGaussianFiniteCKAdapter.profilePoint (parameterCount N) 0 (coordinateConjugate x)) =
        cState45 (initialState45 N VC (ActualGaussianFiniteCKAdapter.profilePoint (parameterCount N) 0 x)) := by
        rw [profile_point_conjugate]
        exact hx.2.1
      intro i
      change ActualGaussianFiniteCKAdapter.stateIsometry (ActualGaussianSymmetricRHS.symmetrizer
        (initialState45 N VC (ActualGaussianFiniteCKAdapter.profilePoint (parameterCount N) 0
          (coordinateConjugate x)))) i = _
      rw [hState, symmetrizer_conjugate, encode45_conjugate]
      rfl

end ProjectiveTwistorEinsteinGerms.ActualSelectedGaussianInitialReflection


namespace ProjectiveTwistorEinsteinGerms.ActualGaussianRHSReflection

open FixedTangent PlaneWaves ComplexConjugate CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual ActualConstraintJets
open ActualGaussianFirstOrderSystem ActualGaussianFiniteCKAdapter ActualGaussianSymmetricRHS
open ActualGaussianProjectedCKExistence ActualSelectedSeedReflection
open ActualSelectedGaussianInitialReflection
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- Entry conjugation on the SAME original45 state,not Matrix.star. -/
def conjugateState (U : State) : State := fun row i j => conj (U row i j)

def conjugateGradient (W : Gradient) : Gradient := fun a => conjugateState (W a)

private theorem inverse_conjugate (G : SpatialMatrix) :
    (Matrix.of (fun i j : SpatialIndex => conj (G i j)))⁻¹ =
      Matrix.of (fun i j : SpatialIndex => conj ((Matrix.of G)⁻¹ i j)) := by
  change ((Matrix.of G).conjTranspose.transpose)⁻¹ =
    ((Matrix.of G)⁻¹).conjTranspose.transpose
  rw [Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv]

private theorem jet_conjugate (U : State) : metricJetCLM (conjugateState U) =
    ActualGaussianMetricJetReflection.kappa (metricJetCLM U) := by
  apply Prod.ext
  · funext i j; rfl
  · funext a i j; rfl

private theorem drift_conjugate (a : SpatialIndex) (U : State) :
    metricDriftCLM a (conjugateState U) =
      ActualGaussianMetricJetReflection.kappa (metricDriftCLM a U) := by
  apply Prod.ext
  · funext i j; rfl
  · funext b i j; simp [metricDriftCLM, ActualGaussianMetricJetReflection.kappa]

private theorem highest_input_conjugate (a : SpatialIndex) (W : Gradient) :
    highestInputCLM a (conjugateGradient W) =
      ActualGaussianMetricJetReflection.kappa (highestInputCLM a W) := by
  apply Prod.ext
  · funext i j; simp [highestInputCLM, ActualGaussianMetricJetReflection.kappa]
  · funext b i j; rfl

private theorem ricci_reflection (U : State) (W : Gradient)
    (hd : (U (.inl (0 : Fin 2))).det ≠ 0) :
    (∀ i j, ricciLower (conjugateState U) i j = conj (ricciLower U i j)) ∧
    (∀ i j, ricciHighestCLM (conjugateState U) (conjugateGradient W) i j =
      conj (ricciHighestCLM U W i j)) := by
  have hc (i j k : SpatialIndex) :
      connectionCoefficient i j k (metricJetCLM (conjugateState U)) =
      conj (connectionCoefficient i j k (metricJetCLM U)) := by
    rw [jet_conjugate]
    exact ActualGaussianMetricJetReflection.connectionCoefficient_conjugate (metricJetCLM U) i j k
  have hD (a i j k : SpatialIndex) :
      fderiv ℂ (connectionCoefficient i j k) (metricJetCLM (conjugateState U))
        (metricDriftCLM a (conjugateState U)) =
      conj (fderiv ℂ (connectionCoefficient i j k) (metricJetCLM U) (metricDriftCLM a U)) := by
    rw [jet_conjugate, drift_conjugate]
    exact ActualGaussianMetricJetReflection.fderiv_connectionCoefficient_conjugate
      (metricJetCLM U) (metricDriftCLM a U) hd i j k
  have hH (a i j k : SpatialIndex) :
      fderiv ℂ (connectionCoefficient i j k) (metricJetCLM (conjugateState U))
        (highestInputCLM a (conjugateGradient W)) =
      conj (fderiv ℂ (connectionCoefficient i j k) (metricJetCLM U) (highestInputCLM a W)) := by
    rw [jet_conjugate, highest_input_conjugate]
    exact ActualGaussianMetricJetReflection.fderiv_connectionCoefficient_conjugate
      (metricJetCLM U) (highestInputCLM a W) hd i j k
  constructor
  · intro i j
    simp only [ricciLower, hD, hc, map_sum, map_add, map_sub, map_mul]
  · intro i j
    simp only [ricciHighest_apply, hH, map_sum, map_sub]

/-- Actual full45 RHS reflection. DF is the actual MetricJet derivative,
supplied by the genuine inverse-unit germ,not an independent witness. -/
theorem rhs_conjugate (Lambda : ℂ) (U : State) (W : Gradient)
    (hd : (U (.inl (0 : Fin 2))).det ≠ 0) :
    rhs (conj Lambda) (conjugateState U) (conjugateGradient W) = conjugateState (rhs Lambda U W) := by
  have hi (i j : SpatialIndex) :
      (Matrix.of ((conjugateState U) (.inl (0 : Fin 2))))⁻¹ i j =
        conj ((Matrix.of (U (.inl (0 : Fin 2))))⁻¹ i j) :=
    congrArg (fun G : Matrix SpatialIndex SpatialIndex ℂ => G i j)
      (inverse_conjugate (U (.inl (0 : Fin 2))))
  have ht : traceK (conjugateState U) = conj (traceK U) := by
    unfold traceK
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hK : conjugateState U (.inl (1 : Fin 2)) i j =
        conj (U (.inl (1 : Fin 2)) i j) := rfl
    simpa only [map_mul] using! congrArg₂ (fun a b : ℂ => a * b) (hi i j) hK
  have hs (i j : SpatialIndex) : squareK (conjugateState U) i j = conj (squareK U i j) := by
    unfold squareK
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro l _
    have hK (a b : SpatialIndex) : conjugateState U (.inl (1 : Fin 2)) a b =
        conj (U (.inl (1 : Fin 2)) a b) := rfl
    simpa only [map_mul] using!
      congrArg₂ (fun a b : ℂ => a * b)
        (congrArg₂ (fun a b : ℂ => a * b) (hK i k) (hi k l)) (hK l j)
  have hr (i j : SpatialIndex) : ricciJet (conjugateState U) (conjugateGradient W) i j =
      conj (ricciJet U W i j) := by
    simp only [ricciJet, (ricci_reflection U W hd).1, (ricci_reflection U W hd).2, map_add]
  have hc := rhs_components (conj Lambda) (conjugateState U) (conjugateGradient W)
  have ho := rhs_components Lambda U W
  funext row i j
  change rhs (conj Lambda) (conjugateState U) (conjugateGradient W) row i j = conj (rhs Lambda U W row i j)
  cases row with
  | inl b =>
    refine Fin.cases ?_ (fun k : Fin 1 => ?_) b
    · rw [hc.1, ho.1]
      simp only [conjugateState, map_mul, map_ofNat]
    · fin_cases k
      change rhs (conj Lambda) (conjugateState U) (conjugateGradient W)
          (.inl (1 : Fin 2)) i j = conj (rhs Lambda U W (.inl (1 : Fin 2)) i j)
      calc
        _ = -ricciJet (conjugateState U) (conjugateGradient W) i j -
            traceK (conjugateState U) * conjugateState U (.inl (1 : Fin 2)) i j +
            2 * squareK (conjugateState U) i j + conj Lambda * conjugateState U (.inl (0 : Fin 2)) i j :=
          hc.2.1 i j
        _ = conj (-ricciJet U W i j - traceK U * U (.inl (1 : Fin 2)) i j +
            2 * squareK U i j + Lambda * U (.inl (0 : Fin 2)) i j) := by
          rw [hr, ht, hs]
          simp only [conjugateState, map_neg, map_add, map_sub, map_mul, map_ofNat]
        _ = _ := congrArg (starRingEnd ℂ) (ho.2.1 i j).symm
  | inr a =>
    rw [hc.2.2, ho.2.2]
    simp only [conjugateGradient, conjugateState, map_mul, map_ofNat]

private theorem symmetrizer_conjugate (U : State) :
    symmetrizer (conjugateState U) = conjugateState (symmetrizer U) := by
  funext row i j
  rw [symmetrizer_apply]
  change (conj (U row i j) + conj (U row j i)) / 2 = conj (symmetrizer U row i j)
  rw [symmetrizer_apply]
  simp only [map_div₀, map_add, map_ofNat]

private theorem gradient_symmetrizer_conjugate (W : Gradient) :
    gradientSymmetrizer (conjugateGradient W) = conjugateGradient (gradientSymmetrizer W) := by
  funext a
  exact symmetrizer_conjugate (W a)

/-- The determinant is that of the ACTUAL PROJECTED gamma. -/
theorem projected_rhs_conjugate (Lambda : ℂ) (U : State) (W : Gradient)
    (hd : ((symmetrizer U) (.inl (0 : Fin 2))).det ≠ 0) :
    projectedRhs (conj Lambda) (conjugateState U) (conjugateGradient W) =
      conjugateState (projectedRhs Lambda U W) := by
  rw [projectedRhs_eq, projectedRhs_eq, symmetrizer_conjugate, gradient_symmetrizer_conjugate,
    rhs_conjugate Lambda (symmetrizer U) (gradientSymmetrizer W) hd, symmetrizer_conjugate]

private theorem conjugate_add (U V : State) :
    conjugateState (U + V) = conjugateState U + conjugateState V := by
  funext row i j
  exact map_add (starRingEnd ℂ) (U row i j) (V row i j)

private theorem projected_f0_conjugate (Lambda : ℂ) (U : State)
    (hd : ((symmetrizer U) (.inl (0 : Fin 2))).det ≠ 0) :
    projectedF0 (conj Lambda) (conjugateState U) = conjugateState (projectedF0 Lambda U) := by
  have h := projected_rhs_conjugate Lambda U 0 hd
  have hZero : conjugateGradient (0 : Gradient) = 0 := by
    funext a row i j
    exact map_zero (starRingEnd ℂ)
  simpa only [projectedRhs, hZero, map_zero, add_zero] using! h

private theorem projected_highest_conjugate (U : State) (W : Gradient)
    (hd : ((symmetrizer U) (.inl (0 : Fin 2))).det ≠ 0) :
    projectedHighestCLM (conjugateState U) (conjugateGradient W) =
      conjugateState (projectedHighestCLM U W) := by
  have h := projected_rhs_conjugate 0 U W hd
  have h0 : projectedF0 0 (conjugateState U) = conjugateState (projectedF0 0 U) := by
    simpa only [map_zero] using projected_f0_conjugate 0 U hd
  simp only [map_zero, projectedRhs, h0, conjugate_add] at h
  exact add_left_cancel h

private theorem source_state_conjugate (q : Nat) (z : Source q) :
    sourceStateCLM q (coordinateConjugate z) = conjugateState (sourceStateCLM q z) := by
  funext row i j
  rfl

private theorem encode_conjugate (U : State) :
    stateIsometry (conjugateState U) = coordinateConjugate (stateIsometry U) := by
  funext i
  rfl

private theorem gradient_basis_conjugate (j : Fin 45) (a : SpatialIndex) :
    conjugateGradient (gradientBasis j a) = gradientBasis j a := by
  funext b i k l
  by_cases h : b = a
  · subst b
    simp only [conjugateGradient, conjugateState, gradientBasis, Pi.single_eq_same]
    change conj ((Pi.single j (1 : ℂ) : FiniteState) (stateIndexEquiv (i, k, l))) =
      (Pi.single j (1 : ℂ) : FiniteState) (stateIndexEquiv (i, k, l))
    by_cases hs : stateIndexEquiv (i, k, l) = j <;> simp [hs]
  · simp [conjugateGradient, conjugateState, gradientBasis, h]

/-- The SAME actual projected native coefficient functions,Lambda0=0 and
joint complex source Lambda. Highest columns use the actual affine CLM. -/
theorem projected_native_coefficients_conjugate (q : Nat) (z : Source q)
    (hd : ((symmetrizer (sourceStateCLM q z)) (.inl (0 : Fin 2))).det ≠ 0) :
    (∀ i, projectedNativeF0 q 0 i (coordinateConjugate z) = conj (projectedNativeF0 q 0 i z)) ∧
    (∀ i j a, projectedNativeA q i j a (coordinateConjugate z) = conj (projectedNativeA q i j a z)) := by
  have hLambda : sourceLambdaCLM q (coordinateConjugate z) = conj (sourceLambdaCLM q z) := rfl
  constructor
  · intro i
    unfold projectedNativeF0
    rw [source_state_conjugate, hLambda]
    simp only [zero_add]
    rw [projected_f0_conjugate _ _ hd, encode_conjugate]
    rfl
  · intro i j a
    unfold projectedNativeA
    rw [source_state_conjugate]
    have hHigh := projected_highest_conjugate (sourceStateCLM q z) (gradientBasis j a) hd
    rw [gradient_basis_conjugate] at hHigh
    rw [hHigh, encode_conjugate]
    rfl

private theorem native_coefficients_analytic (q : Nat) (z : Source q)
    (hd : ((symmetrizer (sourceStateCLM q z)) (.inl (0 : Fin 2))).det ≠ 0) :
    (∀ i, AnalyticAt ℂ (projectedNativeF0 q 0 i) z) ∧
    ∀ i j a, AnalyticAt ℂ (projectedNativeA q i j a) z := by
  let H : Source q → ℂ × State := fun s => (sourceLambdaCLM q s, sourceStateCLM q s)
  have hH : AnalyticAt ℂ H z := ((sourceLambdaCLM q).analyticAt z).prod ((sourceStateCLM q).analyticAt z)
  have hc := analyticAt_projected_coefficients (H z) hd
  let E (i : Fin 45) : State →L[ℂ] ℂ := (ContinuousLinearMap.proj i : FiniteState →L[ℂ] ℂ).comp
    stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap
  constructor
  · intro i
    have h := ((E i).analyticAt _).comp (hc.1.comp hH)
    change AnalyticAt ℂ (fun s : Source q =>
      stateIsometry (projectedF0 (sourceLambdaCLM q s) (sourceStateCLM q s)) i) z at h
    have he : (fun s : Source q =>
        stateIsometry (projectedF0 (sourceLambdaCLM q s) (sourceStateCLM q s)) i) =
        projectedNativeF0 q 0 i := by
      funext s
      unfold projectedNativeF0
      rw [zero_add]
    rw [he] at h
    exact h
  · intro i j a
    simpa only [projectedNativeA, H, E, Function.comp_def,
      ContinuousLinearMap.comp_apply] using!
      ((E i).analyticAt _).comp ((hc.2 (gradientBasis j a)).comp hH)

/-- Actual NONZERO initialized source center for the SAME projected profile.
The extension is the existing normal-independent profile extension. -/
def initializedSourceCenter (N : Nat)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) :
    Source (ActualFiniteWaveConstraintData.parameterCount N) :=
  CKActualQuasilinearPDEGerm.sourceTuple (ActualFiniteWaveConstraintData.parameterCount N + 1) 3 45
    (ActualQuasilinearInitialProfile.extension (ActualFiniteWaveConstraintData.parameterCount N + 1) 3 45
      (projectedProfile (ActualFiniteWaveConstraintData.parameterCount N) 0
        (initialGamma N VC) (initialK N VC))) 0

/-- Contract-only coefficient neighborhood at sourceTuple(extension b)0,
not source0. Gamma=I and the real source center are DERIVED from the same
initial profile. This is not an Einstein-existence/rest-witness theorem. -/
theorem same_selected_projected_source_neighborhood (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    let q := ActualFiniteWaveConstraintData.parameterCount N
    let z0 := initializedSourceCenter N VC
    coordinateConjugate z0 = z0 ∧
    (∀ i, AnalyticAt ℂ (projectedNativeF0 q 0 i) z0) ∧
    (∀ i j a, AnalyticAt ℂ (projectedNativeA q i j a) z0) ∧
    ∃ rho : ℝ, 0 < rho ∧ ∀ z : Source q, z ∈ Metric.ball z0 rho →
      ((symmetrizer (sourceStateCLM q z)) (.inl (0 : Fin 2))).det ≠ 0 ∧
      ((symmetrizer (sourceStateCLM q (coordinateConjugate z))) (.inl (0 : Fin 2))).det ≠ 0 ∧
      (∀ i, projectedNativeF0 q 0 i (coordinateConjugate z) = conj (projectedNativeF0 q 0 i z)) ∧
      (∀ i j a, projectedNativeA q i j a (coordinateConjugate z) = conj (projectedNativeA q i j a z)) := by
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let b := projectedProfile q 0 (initialGamma N VC) (initialK N VC)
  let z0 := initializedSourceCenter N VC
  let U0 := initialState45 N VC (0 : ActualConstraintJets.CoefficientBase
    (ActualFiniteWaveConstraintData.FiniteParameters N × ℂ))
  have hInit := same_selected_initial_data_reflection N rB VC r VG hr hContract
  have hProfile := same_selected_projected_profile_reflection N rB VC r VG hr hContract
  have hbReal (i : Fin 45) : conj (b i 0) = b i 0 := by
    have h := (hProfile.2.2.self_of_nhds) i
    have hz : coordinateConjugate (0 : NativePoint q) = 0 := by
      funext a
      exact map_zero (starRingEnd ℂ)
    change b i (coordinateConjugate (0 : NativePoint q)) = conj (b i 0) at h
    rw [hz] at h
    exact h.symm
  have hzReal : coordinateConjugate z0 = z0 := by
    funext s
    cases s <;> simp [z0, initializedSourceCenter, CKActualQuasilinearPDEGerm.sourceTuple,
      ActualQuasilinearInitialProfile.extension, coordinateConjugate, hbReal, b, q]
  have hb0 : (fun i => b i 0) = stateIsometry U0 := by
    funext i
    have h := hProfile.2.1 i (0 : NativePoint q)
    simpa only [b, nativeProfile, profileState, profilePoint_zero, U0, initialState45] using! h
  have hState : sourceStateCLM q z0 = U0 := by
    change decodeStateCLM (fun i => ActualQuasilinearInitialProfile.extension (q + 1) 3 45 b i 0) = U0
    simp only [ActualQuasilinearInitialProfile.extension, map_zero]
    rw [hb0]
    change stateIsometry.symm (stateIsometry U0) = U0
    exact stateIsometry.symm_apply_apply U0
  have hSym : SymmetricRows U0 := initial_state_symmetric N VC 0
  have hProjected : (symmetrizer (sourceStateCLM q z0)) (.inl (0 : Fin 2)) = (1 : SpatialMatrix) := by
    rw [hState, (symmetrizer_properties U0).2.2.mpr hSym]
    exact hInit.1
  have hd0 : ((symmetrizer (sourceStateCLM q z0)) (.inl (0 : Fin 2))).det ≠ 0 := by
    rw [hProjected]
    simp
  obtain ⟨hF0, hA⟩ := native_coefficients_analytic q z0 hd0
  have hGamma (i j : SpatialIndex) : AnalyticAt ℂ (fun z : Source q =>
      (symmetrizer (sourceStateCLM q z)) (.inl (0 : Fin 2)) i j) z0 :=
    ((ActualGaussianFirstOrderSystem.entry (.inl (0 : Fin 2)) i j).analyticAt _).comp
      ((symmetrizer.analyticAt _).comp ((sourceStateCLM q).analyticAt z0))
  have hDet := AnalyticMatrixInverse.analyticAt_det
    (fun z : Source q => (symmetrizer (sourceStateCLM q z)) (.inl (0 : Fin 2))) hGamma
  have hUnit := hDet.continuousAt.eventually_ne hd0
  have hCont : Continuous (fun z : Source q => coordinateConjugate z) :=
    continuous_pi (fun s => Complex.continuous_conj.comp (continuous_apply s))
  have ht : Tendsto (fun z : Source q => coordinateConjugate z) (𝓝 z0) (𝓝 z0) := by
    simpa only [hzReal] using (hCont.continuousAt (x := z0)).tendsto
  obtain ⟨rho, hRho, hSub⟩ := Metric.mem_nhds_iff.mp (hUnit.and (ht.eventually hUnit))
  refine ⟨hzReal, hF0, hA, rho, hRho, ?_⟩
  intro z hz
  exact ⟨(hSub hz).1, (hSub hz).2,
    (projected_native_coefficients_conjugate q z (hSub hz).1).1,
    (projected_native_coefficients_conjugate q z (hSub hz).1).2⟩

end ProjectiveTwistorEinsteinGerms.ActualGaussianRHSReflection


namespace ProjectiveTwistorEinsteinGerms.ActualSelectedGaussianReflection

open FixedTangent PlaneWaves ComplexConjugate CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual ActualConstraintJets
open ActualGaussianFirstOrderSystem ActualGaussianFiniteCKAdapter ActualGaussianSymmetricRHS
open ActualGaussianProjectedCKExistence ActualGaussianAnalyticEvolution
open ActualFiniteWaveConstraintData ActualSelectedSeedReflection
open ActualSelectedGaussianInitialReflection ActualGaussianRHSReflection
open CKMajorizedSeriesAnalyticReconstruction
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- All parameter/Lambda/Point slots,not the physical spin real structure. -/
def jointConjugate (q : Nat) (w : CoefficientBase (Parameter q)) : CoefficientBase (Parameter q) :=
  ((coordinateConjugate w.1.1, conj w.1.2), coordinateConjugate w.2)

private def nativeToActualCLM (q : Nat) : NativePoint q →L[ℂ] CoefficientBase (Parameter q) :=
  (nativeParameterCLM q).prod (gaussianPointCLM.comp
    ((ContinuousLinearMap.proj (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3)).prod
      (nativeSpatialCLM q)))

private theorem pullback_zero (q : Nat) (w : CoefficientBase (Parameter q)) :
    pullbackChart q 0 w = actualToNativeCLM q w := by
  change actualToNativeCLM q (w - (0 : CoefficientBase (Parameter q))) = actualToNativeCLM q w
  rw [sub_zero]

private theorem native_parameters_zero (q : Nat) (x : NativePoint q) :
    nativeParameters q 0 x = nativeParameterCLM q x := by
  change (0 : Parameter q) + nativeParameterCLM q x = nativeParameterCLM q x
  exact zero_add _

private theorem chart_right_inverse (q : Nat) (x : NativePoint q) :
    actualToNativeCLM q (nativeToActualCLM q x) = x := by
  funext j
  obtain ⟨s, rfl⟩ := (jointIndexEquiv (q + 1) 3).symm.surjective j
  cases s with
  | none => simp [actualToNativeCLM, nativeToActualCLM, gaussianPointCLM,
      ActualQuasilinearInitialProfile.normalIndex]
  | some b =>
    cases b with
    | inr a => simp [actualToNativeCLM, nativeToActualCLM, nativeSpatialCLM, gaussianPointCLM]
    | inl b =>
      cases hb : parameterIndexEquiv q b with
      | inl i =>
        have hbInv : (parameterIndexEquiv q).symm (.inl i) = b :=
          (congrArg (parameterIndexEquiv q).symm hb).symm.trans
            ((parameterIndexEquiv q).symm_apply_apply b)
        simp [actualToNativeCLM, nativeToActualCLM, nativeParameterCLM, hb, hbInv]
      | inr k =>
        have hbInv : (parameterIndexEquiv q).symm (.inr k) = b :=
          (congrArg (parameterIndexEquiv q).symm hb).symm.trans
            ((parameterIndexEquiv q).symm_apply_apply b)
        fin_cases k
        change (parameterIndexEquiv q).symm (Sum.inr (0 : Fin 1)) = b at hbInv
        change parameterIndexEquiv q b = Sum.inr (0 : Fin 1) at hb
        simp [actualToNativeCLM, nativeToActualCLM, nativeParameterCLM, lambdaIndex, hb, hbInv]

private theorem chart_left_inverse (q : Nat) (w : CoefficientBase (Parameter q)) :
    nativeToActualCLM q (actualToNativeCLM q w) = w := by
  have hd := pullback_data q 0 w
  simp only [pullback_zero] at hd
  have hp : nativeParameterCLM q (actualToNativeCLM q w) = w.1 := by
    simpa only [native_parameters_zero] using! hd.1
  apply Prod.ext hp
  funext i
  obtain ⟨a, rfl⟩ := chartIndex.surjective i
  refine Fin.cases ?_ (fun b => ?_) a
  · change slicePoint
      (actualToNativeCLM q w (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3))
      (nativeSpatialCLM q (actualToNativeCLM q w)) (chartIndex 0) = w.2 (chartIndex 0)
    rw [slicePoint_time]
    exact hd.2.1
  · change slicePoint
      (actualToNativeCLM q w (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3))
      (nativeSpatialCLM q (actualToNativeCLM q w)) (chartIndex b.succ) = w.2 (chartIndex b.succ)
    rw [slicePoint_spatial]
    exact hd.2.2 b

private theorem chart_directions (q : Nat) :
    nativeToActualCLM q (Pi.single (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) (1 : ℂ)) =
      (0, direction 0) ∧
    ∀ a : SpatialIndex, nativeToActualCLM q
      (Pi.single (ActualQuasilinearInitialProfile.tangentIndex (q + 1) 3 a) (1 : ℂ)) =
      (0, direction a.succ) := by
  have hi : Function.Injective (actualToNativeCLM q) := by
    intro u v h
    have hh := congrArg (nativeToActualCLM q) h
    simpa only [chart_left_inverse] using hh
  constructor
  · apply hi
    rw [chart_right_inverse, (pullback_directions q).1]
  · intro a
    apply hi
    rw [chart_right_inverse, (pullback_directions q).2 a]

private theorem native_state_pullback (q : Nat) (V : Fin 45 → NativePoint q → ℂ) :
    nativeState q V = fun x => actualFamily q 0 V (nativeToActualCLM q x) := by
  funext x
  change nativeState q V x = nativeState q V (pullbackChart q 0 (nativeToActualCLM q x))
  rw [pullback_zero, chart_right_inverse]

private theorem native_encode (q : Nat) (V : Fin 45 → NativePoint q → ℂ) :
    (fun x => stateIsometry (nativeState q V x)) = fun x i => V i x := by
  funext x
  exact stateIsometry.apply_symm_apply (fun i => V i x)

private theorem native_analytic (q : Nat) (V : Fin 45 → NativePoint q → ℂ) (x : NativePoint q)
    (hf : AnalyticAt ℂ (actualFamily q 0 V) (nativeToActualCLM q x)) :
    AnalyticAt ℂ (fun y i => V i y) x := by
  have hS : AnalyticAt ℂ (nativeState q V) x := by
    rw [native_state_pullback]
    exact hf.comp ((nativeToActualCLM q).analyticAt x)
  have hE : AnalyticAt ℂ
      (fun y : NativePoint q => stateIsometry (nativeState q V y)) x := by
    simpa only [Function.comp_def] using!
      (stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt (nativeState q V x)).comp
        (f := nativeState q V) hS
  rw [native_encode q V] at hE
  exact hE

private theorem joint_equation_of_evolution (q : Nat)
    (G0 K0 : Parameter q → SpatialField) (U : CoefficientBase (Parameter q) → State) (r : ℝ)
    (hFlow : EvolutionFamily q 0 G0 K0 U r)
    (v : CoefficientBase (Parameter q)) (hv : v ∈ Metric.ball 0 r) : StateEquation q U v := by
  have hAn := hFlow.1 v hv
  let I : Point →L[ℂ] CoefficientBase (Parameter q) :=
    (0 : Point →L[ℂ] Parameter q).prod (ContinuousLinearMap.id ℂ Point)
  have hI : HasFDerivAt (fun y : Point => (v.1, y)) I v.2 :=
    (hasFDerivAt_const v.1 v.2).prodMk (hasFDerivAt_id v.2)
  have hD : HasFDerivAt (fun y : Point => U (v.1, y))
      ((fderiv ℂ U v).comp I) v.2 := by
    simpa only [Function.comp_def] using!
      hAn.differentiableAt.hasFDerivAt.comp v.2 hI
  have h := ActualGaussianSelectedZeroAmplitudeFlow.evolution_original_equation
    q 0 G0 K0 U r hFlow v hv
  unfold ActualGaussianFirstOrderSystem.Equation actualGradient at h
  simp only [hD.fderiv] at h
  change StateEquation q U v at h
  exact h

private theorem projected_equation_of_evolution (q : Nat)
    (G0 K0 : Parameter q → SpatialField) (U : CoefficientBase (Parameter q) → State) (r : ℝ)
    (hFlow : EvolutionFamily q 0 G0 K0 U r)
    (hRows : ∀ v ∈ Metric.ball (0 : CoefficientBase (Parameter q)) r, SymmetricRows (U v))
    (v : CoefficientBase (Parameter q)) (hv : v ∈ Metric.ball 0 r) : ProjectedStateEquation q U v := by
  have hAn := hFlow.1 v hv
  have hFix : (fun y => symmetrizer (U y)) =ᶠ[𝓝 v] U := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with y hy
    exact (symmetrizer_properties (U y)).2.2.mpr (hRows y hy)
  have hD := symmetrizer.hasFDerivAt.comp v hAn.differentiableAt.hasFDerivAt
  have hL : symmetrizer.comp (fderiv ℂ U v) = fderiv ℂ U v :=
    hD.fderiv.symm.trans (hFix.fderiv_eq (𝕜 := ℂ))
  have hDS (e : CoefficientBase (Parameter q)) : symmetrizer (fderiv ℂ U v e) = fderiv ℂ U v e :=
    congrArg (fun L : CoefficientBase (Parameter q) →L[ℂ] State => L e) hL
  have hG : gradientSymmetrizer (fun a => fderiv ℂ U v (0, direction a.succ)) =
      (fun a => fderiv ℂ U v (0, direction a.succ)) := by
    funext a
    exact hDS _
  have hEq := joint_equation_of_evolution q G0 K0 U r hFlow v hv
  unfold StateEquation at hEq
  unfold ProjectedStateEquation
  rw [projectedRhs_eq, (symmetrizer_properties (U v)).2.2.mpr (hRows v hv), hG, ← hEq, hDS]

private def finiteBasis (a : SpatialIndex) (j : Fin 45) : FiniteGradient :=
  Pi.single a (Pi.single j (1 : ℂ))

private theorem finite_basis_entry (a b : SpatialIndex) (j k : Fin 45) :
    finiteBasis a j b k = if b = a then (if k = j then 1 else 0) else 0 := by
  classical
  by_cases h : b = a
  · subst b
    simp [finiteBasis, Pi.single_apply]
  · simp [finiteBasis, h]

private theorem finite_expansion (W : FiniteGradient) :
    W = ∑ a : SpatialIndex, ∑ j : Fin 45, W a j • finiteBasis a j := by
  classical
  funext a j
  simp only [Finset.sum_apply, Pi.smul_apply, finite_basis_entry, smul_eq_mul]
  simp [mul_ite]

private theorem projected_columns (U : State) (W : FiniteGradient) (i : Fin 45) :
    stateIsometry (projectedHighestCLM U (decodeGradientCLM W)) i =
      ∑ j : Fin 45, ∑ a : SpatialIndex,
        (stateIsometry (projectedHighestCLM U (gradientBasis j a)) i * W a j) := by
  classical
  let H : FiniteGradient →L[ℂ] FiniteState :=
    stateIsometry.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((projectedHighestCLM U).comp decodeGradientCLM)
  have hB (a : SpatialIndex) (j : Fin 45) : decodeGradientCLM (finiteBasis a j) = gradientBasis j a := by
    funext b
    by_cases h : b = a
    · subst b; simp [decodeGradientCLM, finiteBasis, gradientBasis]
    · simp [decodeGradientCLM, finiteBasis, gradientBasis, h]
  calc
    _ = H W i := rfl
    _ = H (∑ a : SpatialIndex, ∑ j : Fin 45, W a j • finiteBasis a j) i :=
      congrArg (fun Z => H Z i) (finite_expansion W)
    _ = ∑ a : SpatialIndex, ∑ j : Fin 45, W a j * H (finiteBasis a j) i := by
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      change W a j * stateIsometry (projectedHighestCLM U (decodeGradientCLM (finiteBasis a j))) i = _
      rw [hB]
      exact mul_comm _ _

private theorem scalar_equation_of_native (q : Nat) (V : Fin 45 → NativePoint q → ℂ)
    (x : NativePoint q) (hV : AnalyticAt ℂ (fun y i => V i y) x)
    (he : NativeProjectedEquation q 0 (nativeState q V) x) :
    ActualQuasilinearInitialProfile.Equation (q + 1) 3 45
      (projectedNativeF0 q 0) (projectedNativeA q) V x := by
  have hd (e : NativePoint q) : stateIsometry (fderiv ℂ (nativeState q V) x e) =
      fderiv ℂ (fun y i => V i y) x e := by
    have h : HasFDerivAt (nativeState q V)
        (decodeStateCLM.comp (fderiv ℂ (fun y i => V i y) x)) x :=
      decodeStateCLM.hasFDerivAt.comp x hV.differentiableAt.hasFDerivAt
    rw [h.fderiv]
    exact stateIsometry.apply_symm_apply _
  have hs (i : Fin 45) (e : NativePoint q) : fderiv ℂ (V i) x e =
      stateIsometry (fderiv ℂ (nativeState q V) x e) i := by
    rw [hd]
    exact congrArg (fun L => L e) (fderiv_apply hV.differentiableAt i)
  let W : FiniteGradient := fun a j => fderiv ℂ (V j) x
    (Pi.single (ActualQuasilinearInitialProfile.tangentIndex (q + 1) 3 a) (1 : ℂ))
  have hW : decodeGradientCLM W = nativeGradient q (nativeState q V) x := by
    funext a
    apply stateIsometry.injective
    funext j
    change stateIsometry (stateIsometry.symm (W a)) j = _
    rw [stateIsometry.apply_symm_apply]
    exact hs j _
  have hR (i : Fin 45) : stateIsometry
      (projectedRhs (nativeParameters q 0 x).2 (nativeState q V x)
        (nativeGradient q (nativeState q V) x)) i =
      projectedNativeF0 q 0 i (CKActualQuasilinearPDEGerm.sourceTuple (q + 1) 3 45 V x) +
        ∑ j : Fin 45, ∑ a : SpatialIndex,
          (projectedNativeA q i j a (CKActualQuasilinearPDEGerm.sourceTuple (q + 1) 3 45 V x) * W a j) := by
    rw [projectedRhs, map_add, Pi.add_apply, ← hW, projected_columns]
    rfl
  intro i
  change fderiv ℂ (V i) x (Pi.single (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3) (1 : ℂ)) = _
  rw [hs, he, hR]

private theorem native_equation_from_joint (q : Nat) (V : Fin 45 → NativePoint q → ℂ)
    (x : NativePoint q) (hF : AnalyticAt ℂ (actualFamily q 0 V) (nativeToActualCLM q x))
    (he : ProjectedStateEquation q (actualFamily q 0 V) (nativeToActualCLM q x)) :
    NativeProjectedEquation q 0 (nativeState q V) x := by
  have hD (e : NativePoint q) : fderiv ℂ (nativeState q V) x e =
      fderiv ℂ (actualFamily q 0 V) (nativeToActualCLM q x) (nativeToActualCLM q e) := by
    have h : HasFDerivAt (fun y => actualFamily q 0 V (nativeToActualCLM q y))
        ((fderiv ℂ (actualFamily q 0 V) (nativeToActualCLM q x)).comp (nativeToActualCLM q)) x := by
      simpa only [Function.comp_def] using!
        hF.differentiableAt.hasFDerivAt.comp x (nativeToActualCLM q).hasFDerivAt
    rw [← native_state_pullback] at h
    rw [h.fderiv]
    rfl
  have hG : nativeGradient q (nativeState q V) x =
      (fun a => fderiv ℂ (actualFamily q 0 V) (nativeToActualCLM q x) (0, direction a.succ)) := by
    funext a
    exact (hD _).trans (congrArg (fderiv ℂ (actualFamily q 0 V) (nativeToActualCLM q x))
      ((chart_directions q).2 a))
  unfold NativeProjectedEquation
  rw [hD, (chart_directions q).1, hG]
  have hState : nativeState q V x = actualFamily q 0 V (nativeToActualCLM q x) :=
    congrFun (native_state_pullback q V) x
  rw [hState]
  have hLambda : (nativeParameters q 0 x).2 = (nativeToActualCLM q x).1.2 := by
    change (0 : ℂ) + (nativeParameterCLM q x).2 = (nativeParameterCLM q x).2
    exact zero_add _
  rw [hLambda]
  exact he

/-- Genuine native projected PDE and the SAME nonzero native profile are
recovered from the chosen actual EvolutionFamily. No new V is selected. -/
theorem same_selected_native_data (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint (parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (parameterCount N) → ℂ) (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    (∀ i, AnalyticAt ℂ (VG i) 0) ∧
    (∀ i, ∀ᶠ x : NativePoint (parameterCount N) in 𝓝 0,
      x (ActualQuasilinearInitialProfile.normalIndex (parameterCount N + 1) 3) = 0 →
        VG i x = projectedProfile (parameterCount N) 0 (initialGamma N VC) (initialK N VC) i x) ∧
    ∀ᶠ x : NativePoint (parameterCount N) in 𝓝 0,
      ActualQuasilinearInitialProfile.Equation (parameterCount N + 1) 3 45
        (projectedNativeF0 (parameterCount N) 0) (projectedNativeA (parameterCount N)) VG x := by
  let q := parameterCount N
  let U := actualFamily q 0 VG
  have hFlow : EvolutionFamily q 0 (initialGamma N VC) (initialK N VC) U r := hContract.2.2.2.1
  have hRows : ∀ v ∈ Metric.ball (0 : CoefficientBase (Parameter q)) r, SymmetricRows (U v) :=
    hContract.2.2.2.2.2.1
  have hProf := (same_selected_projected_profile_reflection N rB VC r VG hr hContract).2.1
  have hT : Tendsto (nativeToActualCLM q) (𝓝 (0 : NativePoint q)) (𝓝 0) := by
    simpa only [map_zero] using (nativeToActualCLM q).continuous.tendsto 0
  have hNear := hT.eventually (Metric.ball_mem_nhds (0 : CoefficientBase (Parameter q)) hr)
  have hV0 := native_analytic q VG 0 (by simpa only [map_zero] using hFlow.1 0 (Metric.mem_ball_self hr))
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact ((ContinuousLinearMap.proj i : FiniteState →L[ℂ] ℂ).analyticAt _).comp hV0
  · intro i
    filter_upwards [hNear] with x hx
    intro hn
    let v := nativeToActualCLM q x
    have hv : v ∈ Metric.ball (0 : CoefficientBase (Parameter q)) r := hx
    have ht : v.2 (chartIndex 0) = 0 := by
      change slicePoint (x (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3))
        (nativeSpatialCLM q x) (chartIndex 0) = 0
      rw [slicePoint_time]
      exact hn
    have he : v = profilePoint q 0 x := by
      apply Prod.ext
      · change nativeParameterCLM q x = nativeParameters q 0 x
        exact (native_parameters_zero q x).symm
      · change slicePoint (x (ActualQuasilinearInitialProfile.normalIndex (q + 1) 3))
          (nativeSpatialCLM q x) = slicePoint 0 (nativeSpatialCLM q x)
        rw [hn]
    have hPlane : U v = actualState (initialGamma N VC v.1) (initialK N VC v.1) v.2 :=
      hContract.2.2.2.2.2.2.2.1 v hv ht
    have hDecode : U v = nativeState q VG x := by
      change actualFamily q 0 VG (nativeToActualCLM q x) = nativeState q VG x
      exact (congrFun (native_state_pullback q VG) x).symm
    calc
      VG i x = stateIsometry (nativeState q VG x) i :=
        (congrFun (congrFun (native_encode q VG) x) i).symm
      _ = stateIsometry (U v) i :=
        congrArg (fun S : State => stateIsometry S i) hDecode.symm
      _ = stateIsometry (actualState (initialGamma N VC v.1) (initialK N VC v.1) v.2) i :=
        congrArg (fun S => stateIsometry S i) hPlane
      _ = nativeProfile q 0 (initialGamma N VC) (initialK N VC) i x := by rw [he]; rfl
      _ = _ := (hProf i x).symm
  · filter_upwards [hNear] with x hx
    have hAn := hFlow.1 (nativeToActualCLM q x) hx
    apply scalar_equation_of_native q VG x (native_analytic q VG x hAn)
    apply native_equation_from_joint q VG x hAn
    exact projected_equation_of_evolution q (initialGamma N VC) (initialK N VC) U r
      hFlow hRows (nativeToActualCLM q x) hx

private theorem continuous_conjugate {ι : Type*} :
    Continuous (fun x : ι → ℂ => coordinateConjugate x) :=
  continuous_pi (fun i => Complex.continuous_conj.comp (continuous_apply i))

private theorem conjugate_zero_tendsto {ι : Type*} :
    Tendsto (fun x : ι → ℂ => coordinateConjugate x) (𝓝 0) (𝓝 0) := by
  have hz : coordinateConjugate (0 : ι → ℂ) = 0 := by
    funext i
    exact map_zero (starRingEnd ℂ)
  have ht := (continuous_conjugate.continuousAt (x := (0 : ι → ℂ))).tendsto
  rw [hz] at ht
  exact ht

private theorem mirror_derivative (K : Nat) (f : (Fin K → ℂ) → ℂ) (x : Fin K → ℂ)
    (hf : AnalyticAt ℂ f (coordinateConjugate x)) (b : Fin K) :
    fderiv ℂ (fun y => conj (f (coordinateConjugate y))) x (Pi.single b (1 : ℂ)) =
      conj (fderiv ℂ f (coordinateConjugate x) (Pi.single b (1 : ℂ))) := by
  have hD := FinitePiAnalyticReflection.hasFDerivAt_conjugate_reflection K f x
    (fderiv ℂ f (coordinateConjugate x)) hf.differentiableAt.hasFDerivAt
  have he := congrArg (fun L : (Fin K → ℂ) →L[ℂ] ℂ => L (Pi.single b (1 : ℂ))) hD.fderiv
  change fderiv ℂ (fun y => conj (f (coordinateConjugate y))) x (Pi.single b (1 : ℂ)) =
    conj (fderiv ℂ f (coordinateConjugate x)
      (fun j => conj ((Pi.single b (1 : ℂ) : Fin K → ℂ) j))) at he
  have hb : (fun j => conj ((Pi.single b (1 : ℂ) : Fin K → ℂ) j)) = Pi.single b (1 : ℂ) := by
    funext j
    by_cases h : j = b <;> simp [h]
  rw [hb] at he
  exact he

private theorem source_tuple_mirror (q : Nat) (V : Fin 45 → NativePoint q → ℂ) (x : NativePoint q) :
    CKActualQuasilinearPDEGerm.sourceTuple (q + 1) 3 45
      (fun i y => conj (V i (coordinateConjugate y))) x =
    coordinateConjugate (CKActualQuasilinearPDEGerm.sourceTuple (q + 1) 3 45 V (coordinateConjugate x)) := by
  funext s
  cases s with
  | inl c => simp [CKActualQuasilinearPDEGerm.sourceTuple, coordinateConjugate]
  | inr i => rfl

/-- Initialized uniqueness ONCE,with the actual nonzero profile/source
center. Lambda is joint complex and reflected,not silently fixed. -/
theorem same_selected_native_reflection (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint (parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (parameterCount N) → ℂ) (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    (fun x : NativePoint (parameterCount N) => fun i => VG i (coordinateConjugate x)) =ᶠ[𝓝 0]
      (fun x => coordinateConjugate (fun i => VG i x)) := by
  let q := parameterCount N
  let p := q + 1
  let b := projectedProfile q 0 (initialGamma N VC) (initialK N VC)
  let F0 := projectedNativeF0 q 0
  let A := projectedNativeA q
  let V : Fin 45 → NativePoint q → ℂ := fun i x => conj (VG i (coordinateConjugate x))
  let z0 := initializedSourceCenter N VC
  obtain ⟨hU, hPlaneU, hPDEU⟩ := same_selected_native_data N rB VC r VG hr hContract
  obtain ⟨_hzReal, hF0, hA, rho, hRho, hRef⟩ :=
    same_selected_projected_source_neighborhood N rB VC r VG hr hContract
  have hProfile := same_selected_projected_profile_reflection N rB VC r VG hr hContract
  have hV (i : Fin 45) : AnalyticAt ℂ (V i) 0 := by
    have hz : coordinateConjugate (0 : NativePoint q) = 0 := by
      funext j
      exact map_zero (starRingEnd ℂ)
    have hAt : AnalyticAt ℂ (VG i) (coordinateConjugate (0 : NativePoint q)) := by
      rw [hz]
      exact hU i
    have h := FinitePiAnalyticReflection.analyticAt_conjugate_reflection (1 + p + 3) (VG i) 0 hAt
    simpa only [V, coordinateConjugate] using! h
  have hU0 (i : Fin 45) : VG i 0 = b i 0 := (hPlaneU i).self_of_nhds rfl
  have hSource0 : CKActualQuasilinearPDEGerm.sourceTuple p 3 45 VG 0 = z0 := by
    funext s
    cases s <;> simp [CKActualQuasilinearPDEGerm.sourceTuple, z0, initializedSourceCenter,
      ActualQuasilinearInitialProfile.extension, hU0, b, p, q]
  have hSC : ContinuousAt (fun x : NativePoint q => CKActualQuasilinearPDEGerm.sourceTuple p 3 45 VG x) 0 := by
    apply continuousAt_pi.mpr
    intro s
    cases s with
    | inl c => exact (continuous_apply ((jointIndexEquiv p 3).symm c)).continuousAt
    | inr i => exact (hU i).continuousAt
  have hST : Tendsto (fun x : NativePoint q => CKActualQuasilinearPDEGerm.sourceTuple p 3 45 VG x)
      (𝓝 0) (𝓝 z0) := by
    simpa only [hSource0] using hSC.tendsto
  have hK : Tendsto (fun x : NativePoint q => coordinateConjugate x) (𝓝 0) (𝓝 0) :=
    conjugate_zero_tendsto
  have hNearAn : ∀ᶠ x : NativePoint q in 𝓝 0, ∀ i, AnalyticAt ℂ (VG i) x :=
    Filter.eventually_all.mpr (fun i => (hU i).eventually_analyticAt)
  have hAllPlane : ∀ᶠ x : NativePoint q in 𝓝 0, ∀ i,
      x (ActualQuasilinearInitialProfile.normalIndex p 3) = 0 → VG i x = b i x :=
    Filter.eventually_all.mpr hPlaneU
  have hMirrorPlane (i : Fin 45) : ∀ᶠ x : NativePoint q in 𝓝 0,
      x (ActualQuasilinearInitialProfile.normalIndex p 3) = 0 → V i x = b i x := by
    filter_upwards [hK.eventually hAllPlane, hProfile.2.2] with x hx hb
    intro hn
    have hnK : coordinateConjugate x (ActualQuasilinearInitialProfile.normalIndex p 3) = 0 := by
      simp only [coordinateConjugate, hn, map_zero]
    have hPlane : VG i (coordinateConjugate x) = b i (coordinateConjugate x) := hx i hnK
    have hB : b i (coordinateConjugate x) = conj (b i x) := hb i
    change conj (VG i (coordinateConjugate x)) = b i x
    rw [hPlane, hB]
    exact starRingEnd_self_apply _
  have hPDEV : ∀ᶠ x : NativePoint q in 𝓝 0,
      ActualQuasilinearInitialProfile.Equation p 3 45 F0 A V x := by
    filter_upwards [hK.eventually hPDEU, hK.eventually hNearAn,
      (hST.comp hK).eventually (Metric.ball_mem_nhds z0 hRho)] with x hx hAn hs
    intro i
    have hD (j : Fin 45) (e : Fin (1 + p + 3)) : fderiv ℂ (V j) x (Pi.single e (1 : ℂ)) =
        conj (fderiv ℂ (VG j) (coordinateConjugate x) (Pi.single e (1 : ℂ))) := by
      exact mirror_derivative (1 + p + 3) (VG j) x (hAn j) e
    let z := CKActualQuasilinearPDEGerm.sourceTuple p 3 45 VG (coordinateConjugate x)
    have hc := hRef z hs
    have hcF (k : Fin 45) : F0 k (coordinateConjugate z) = conj (F0 k z) := hc.2.2.1 k
    have hcA (k j : Fin 45) (a : SpatialIndex) :
        A k j a (coordinateConjugate z) = conj (A k j a z) := hc.2.2.2 k j a
    have ht : CKActualQuasilinearPDEGerm.sourceTuple p 3 45 V x = coordinateConjugate z :=
      source_tuple_mirror q VG x
    have ho := congrArg (starRingEnd ℂ) (hx i)
    change fderiv ℂ (V i) x (Pi.single (ActualQuasilinearInitialProfile.normalIndex p 3) (1 : ℂ)) =
      F0 i (CKActualQuasilinearPDEGerm.sourceTuple p 3 45 V x) +
        ∑ j : Fin 45, ∑ a : SpatialIndex,
          (A i j a (CKActualQuasilinearPDEGerm.sourceTuple p 3 45 V x) *
            fderiv ℂ (V j) x (Pi.single (ActualQuasilinearInitialProfile.tangentIndex p 3 a) (1 : ℂ)))
    simp_rw [hD, ht]
    change conj (fderiv ℂ (VG i) (coordinateConjugate x)
        (Pi.single (ActualQuasilinearInitialProfile.normalIndex p 3) (1 : ℂ))) =
      F0 i (coordinateConjugate z) + ∑ j : Fin 45, ∑ a : SpatialIndex,
        (A i j a (coordinateConjugate z) *
          conj (fderiv ℂ (VG j) (coordinateConjugate x)
            (Pi.single (ActualQuasilinearInitialProfile.tangentIndex p 3 a) (1 : ℂ))))
    rw [hcF i]
    simp only [hcA]
    simpa only [F0, A, z, p, map_add, map_sum, map_mul] using! ho
  have hUnique := ActualQuasilinearInitialProfileUniqueness.initialized_analytic_germ_unique
    p 3 45 b F0 A hProfile.1 hF0 hA VG V hU hV hPlaneU hMirrorPlane hPDEU hPDEV
  filter_upwards [hUnique] with x hx
  funext i
  have he := congrArg (starRingEnd ℂ) (congrFun hx i)
  simpa only [V, coordinateConjugate, starRingEnd_self_apply] using! he.symm

private theorem chart_conjugate (q : Nat) (w : CoefficientBase (Parameter q)) :
    actualToNativeCLM q (jointConjugate q w) = coordinateConjugate (actualToNativeCLM q w) := by
  funext j
  cases hj : jointIndexEquiv (q + 1) 3 j with
  | none => simp [actualToNativeCLM, hj, jointConjugate, coordinateConjugate]
  | some b =>
    cases b with
    | inr a => simp [actualToNativeCLM, hj, jointConjugate, coordinateConjugate]
    | inl b =>
      cases hb : parameterIndexEquiv q b <;>
        simp [actualToNativeCLM, hj, hb, jointConjugate, coordinateConjugate]

private theorem state_decode_conjugate (u : FiniteState) :
    decodeStateCLM (coordinateConjugate u) = conjugateState (decodeStateCLM u) := by
  funext row i j
  rfl

/-- Attachment to the SAME actual family and auxiliary metric. This is a
joint component-conjugation germ,not physical sigma/signature/givenmark. -/
theorem same_selected_gaussian_reflection (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint (parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (parameterCount N) → ℂ) (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    let q := parameterCount N
    let U := actualFamily q 0 VG
    ∀ᶠ w : CoefficientBase (Parameter q) in 𝓝 0,
      U (jointConjugate q w) = conjugateState (U w) ∧
      (∀ i j, ActualGaussianHolonomicity.recoveredGamma U
        (coordinateConjugate w.1.1, conj w.1.2) (coordinateConjugate w.2) i j =
          conj (ActualGaussianHolonomicity.recoveredGamma U w.1 w.2 i j)) ∧
      (∀ a b, GaussianCoordinateResidual.metric
        (ActualGaussianHolonomicity.recoveredGamma U (coordinateConjugate w.1.1, conj w.1.2))
          (coordinateConjugate w.2) a b =
        conj (GaussianCoordinateResidual.metric (ActualGaussianHolonomicity.recoveredGamma U w.1) w.2 a b)) := by
  let q := parameterCount N
  let U := actualFamily q 0 VG
  have hN := same_selected_native_reflection N rB VC r VG hr hContract
  have hT : Tendsto (actualToNativeCLM q) (𝓝 (0 : CoefficientBase (Parameter q))) (𝓝 0) := by
    simpa only [map_zero] using (actualToNativeCLM q).continuous.tendsto 0
  filter_upwards [hT.eventually hN] with w hw
  have hS : U (jointConjugate q w) = conjugateState (U w) := by
    change decodeStateCLM (fun i => VG i (pullbackChart q 0 (jointConjugate q w))) =
      conjugateState (decodeStateCLM (fun i => VG i (pullbackChart q 0 w)))
    simp only [pullback_zero, chart_conjugate]
    exact (congrArg decodeStateCLM hw).trans (state_decode_conjugate _)
  refine ⟨hS, ?_, ?_⟩
  · intro i j
    exact congrArg (fun S : State => S (.inl (0 : Fin 2)) i j) hS
  · intro a b
    obtain ⟨c, rfl⟩ := chartIndex.surjective a
    obtain ⟨d, rfl⟩ := chartIndex.surjective b
    simp only [GaussianCoordinateResidual.metric, Equiv.symm_apply_apply]
    have hG (i j : SpatialIndex) :
        ActualGaussianHolonomicity.recoveredGamma U
          (coordinateConjugate w.1.1, conj w.1.2) (coordinateConjugate w.2) i j =
            conj (ActualGaussianHolonomicity.recoveredGamma U w.1 w.2 i j) := by
      exact congrArg (fun S : State => S (.inl (0 : Fin 2)) i j) hS
    refine Fin.cases ?_ (fun i => ?_) c
    · refine Fin.cases ?_ (fun j => ?_) d <;> simp [blockMetric]
    · refine Fin.cases ?_ (fun j => ?_) d
      · simp [blockMetric]
      · exact hG i j

end ProjectiveTwistorEinsteinGerms.ActualSelectedGaussianReflection


namespace ProjectiveTwistorEinsteinGerms.MetricSolderLorentzReality

open FixedTangent PlaneWaves LorentzWavePair ComplexConjugate
open MetricFrameOperations IndefiniteMetricFrame ActualTTGaussianFrameEquiv
open GaussianCoordinateResidual ActualGaussianFiniteCKAdapter
open ActualGaussianSelectedNativeJetVariation ActualGaussianSelectedMovingFrameVariation
open scoped BigOperators Topology Matrix.Norms.Elementwise

/-- Gaussian coordinatewise conjugation; NO physical spin-slot swap. -/
def kappa (x : Point) : Point := fun a => conj (x a)

/-- The computed Gram in the physical sigma coordinates of the SAME
Gaussian matrix A. S is the existing CLM inverse of the fixed T. -/
def physicalGram (A : Matrix Index Index ℂ) : Matrix Index Index ℂ :=
  Matrix.of (fun a b => pair A (S (Pi.single a (1 : ℂ))) (S (Pi.single b (1 : ℂ))))

private theorem sigma_single (a : Index) :
    sigma (Pi.single a (1 : ℂ)) = Pi.single a.swap (1 : ℂ) := by
  funext b
  simp [sigma, Pi.single_apply, Prod.swap_eq_iff_eq_swap]

/-- Computed S intertwines the TWO DIFFERENT real structures. -/
theorem S_sigma (x : Point) : S (sigma x) = kappa (S x) := by
  funext a
  simpa only [S_apply, kappa] using!
    congrFun (PhysicalFrame.pointToCoordinates_sigma x) (chartIndex.symm a)

/-- The actual fixed T carries Gaussian kappa to physical sigma. -/
theorem T_kappa (x : Point) : sigma (ActualTTGaussianWave.T x) = ActualTTGaussianWave.T (kappa x) := by
  apply TEquiv.symm.injective
  change S (sigma (ActualTTGaussianWave.T x)) = S (ActualTTGaussianWave.T (kappa x))
  rw [S_sigma, inverse_identities.1 x, inverse_identities.1 (kappa x)]

/-- Gaussian entrywise-real A gives PHYSICAL sigmaMatrix-real S-Gram.
Matrix transpose/adjoint are not used in place of either involution. -/
theorem physicalGram_sigma (A : Matrix Index Index ℂ)
    (hA : ∀ a b, conj (A a b) = A a b) : sigmaMatrix (physicalGram A) = physicalGram A := by
  have hs (a i : Index) : conj (S (Pi.single a.swap (1 : ℂ)) i) = S (Pi.single a (1 : ℂ)) i := by
    have h := congrFun (S_sigma (Pi.single a.swap (1 : ℂ))) i
    rw [sigma_single, Prod.swap_swap] at h
    exact h.symm
  ext a b
  change conj (pair A (S (Pi.single a.swap (1 : ℂ))) (S (Pi.single b.swap (1 : ℂ)))) =
    pair A (S (Pi.single a (1 : ℂ))) (S (Pi.single b (1 : ℂ)))
  simp only [pair, map_sum, map_mul, hA, hs]

/-- The actual Gram--Schmidt solder is supplied by the EXISTING branch,
not a chosen real square root. Its vector output is in Gaussian coordinates. -/
theorem gaussian_solder_intertwines (A : Matrix Index Index ℂ)
    (hA : ∀ a b, conj (A a b) = A a b) (hD : Admissible (physicalGram A)) (x : Point) :
    kappa (S (MetricSolder.solder (physicalGram A) x)) =
      S (MetricSolder.solder (physicalGram A) (sigma x)) := by
  calc
    _ = S (sigma (MetricSolder.solder (physicalGram A) x)) := (S_sigma _).symm
    _ = _ := congrArg S (RealMetricFrame.solder_sigma (physicalGram A) hD (physicalGram_sigma A hA) x).symm

/-- Conditional attachment to the SAME selected family and derived
positive parameter ball. The missing nonlinear-family kappa reflection
must later supply hA on real parameters. It is NOT asserted at arbitrary
complex p. No root,frame,admissibility or involution witness is a final input. -/
theorem same_selected_origin_lorentz_of_kappa (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ r ∧
      ∀ p ∈ Metric.ball (0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) rho,
      ∃ hD : Admissible (originGram N VG p),
      ∃ hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a,
      (∀ a b, conj ((-(metricFamily N VG p 0)) a b) = (-(metricFamily N VG p 0)) a b) →
      ∃ hReal : sigmaMatrix (originGram N VG p) = originGram N VG p,
        (∀ j : Fin 4, sigma (frameVector (originGram N VG p) j) = frameVector (originGram N VG p) j) ∧
        (∀ x : Point, kappa (movingSolder N VG p x) = movingSolder N VG p (sigma x)) ∧
        (∀ j : Fin 4, kappa (movingSolder N VG p (PhysicalFrame.frame j)) =
          movingSolder N VG p (PhysicalFrame.frame j)) ∧
        (∀ j l : Fin 4,
          pair (-(metricFamily N VG p 0)) (movingSolder N VG p (PhysicalFrame.frame j))
            (movingSolder N VG p (PhysicalFrame.frame l)) =
          if j = l then (if j = 0 then 1 else -1) else 0) ∧
        ∀ j l : Fin 4, RealMetricFrame.realPair (originGram N VG p)
          (RealMetricFrame.realBasis (originGram N VG p) hD hSym hReal j)
          (RealMetricFrame.realBasis (originGram N VG p) hD hSym hReal l) =
          if j = l then (if j = 0 then 1 else -1) else 0 := by
  have hMoving := same_selected_moving_frame_variation N rB VC r VG hr hContract
    (0 : ActualFiniteWaveConstraintData.FiniteParameters N)
  rcases Metric.mem_nhds_iff.mp hMoving.2.2.2.1 with ⟨epsilon, hepsilon, hball⟩
  refine ⟨min epsilon r, lt_min hepsilon hr, min_le_right _ _, ?_⟩
  intro p hp
  have hpE : p ∈ Metric.ball (0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) epsilon :=
    lt_of_lt_of_le hp (min_le_left epsilon r)
  obtain ⟨hD, hSym, _hAn, hIso⟩ := hball hpE
  refine ⟨hD, hSym, ?_⟩
  intro hA
  have hReal : sigmaMatrix (originGram N VG p) = originGram N VG p := by
    change sigmaMatrix (physicalGram (-(metricFamily N VG p 0))) = physicalGram (-(metricFamily N VG p 0))
    exact physicalGram_sigma _ hA
  have hI (x : Point) : kappa (movingSolder N VG p x) = movingSolder N VG p (sigma x) := by
    change kappa (S (MetricSolder.solder (physicalGram (-(metricFamily N VG p 0))) x)) =
      S (MetricSolder.solder (physicalGram (-(metricFamily N VG p 0))) (sigma x))
    exact gaussian_solder_intertwines _ hA hD x
  refine ⟨hReal, IndefiniteMetricFrame.frame_fixed (originGram N VG p) hD hReal, hI, ?_, ?_, ?_⟩
  · intro j
    simpa only [PhysicalFrame.frame_sigma] using hI (PhysicalFrame.frame j)
  · intro j l
    exact (hIso (PhysicalFrame.frame j) (PhysicalFrame.frame l)).trans (pair_metric_frame j l)
  · exact RealMetricFrame.realBasis_gram (originGram N VG p) hD hSym hReal

end ProjectiveTwistorEinsteinGerms.MetricSolderLorentzReality

namespace ProjectiveTwistorEinsteinGerms.RealCoordinateMetricRestriction

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature ComplexConjugate
open CoordinateMetricNegation MetricSolderLorentzReality
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- Original REAL Pi coordinates,embedded componentwise into original Point. -/
def embed : (Index → ℝ) →L[ℝ] Point :=
  ContinuousLinearMap.pi (fun a => Complex.ofRealCLM.comp
    (ContinuousLinearMap.proj a : (Index → ℝ) →L[ℝ] ℝ))

/-- This norm identity concerns the componentwise real embedding ONLY;
the fixed physical T/S transformations are not isometries. -/
theorem norm_embed (x : Index → ℝ) : ‖embed x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro a
    change ‖(x a : ℂ)‖ ≤ ‖x‖
    simpa only [Complex.norm_real] using norm_le_pi_norm x a
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (embed x))).mpr
    intro a
    have h := norm_le_pi_norm (embed x) a
    change ‖(x a : ℂ)‖ ≤ ‖embed x‖ at h
    simpa only [Complex.norm_real] using h

/-- Actual REAL matrix entries of the SAME field on real coordinates. -/
def metric (g : MetricField) (x : Index → ℝ) : Matrix Index Index ℝ :=
  Matrix.of (fun a b => (g (embed x) a b).re)

/-- Ordinary real scalar derivative along the same coordinate-line formula. -/
def «partial» (a : Index) (f : (Index → ℝ) → ℝ) (x : Index → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (fun b => x b + if b = a then t else 0)) 0

/-- Actual real coordinate Christoffel formula,using ordinary MATRIX inverse. -/
def connection (h : (Index → ℝ) → Matrix Index Index ℝ) (x : Index → ℝ)
    (b c m : Index) : ℝ :=
  ∑ n, (h x)⁻¹ m n *
    ((«partial» b (fun y => h y c n) x + «partial» c (fun y => h y b n) x -
      «partial» n (fun y => h y b c) x) / 2)

/-- Complex-to-real restriction uses restriction of the actual power series,
then the real-linear embedding and reCLM. It is not its converse. -/
theorem analyticAt_entry (g : MetricField) (x : Index → ℝ) (a b : Index)
    (hg : AnalyticAt ℂ (fun z => g z a b) (embed x)) :
    AnalyticAt ℝ (fun y => metric g y a b) x := by
  have hR : AnalyticAt ℝ (fun z => g z a b) (embed x) := hg.restrictScalars
  have hE : AnalyticAt ℝ (fun y => g (embed y) a b) x := by
    simpa only [Function.comp_apply] using! hR.comp (embed.analyticAt x)
  simpa only [metric, Function.comp_apply, Complex.reCLM_apply] using!
    (Complex.reCLM.analyticAt (g (embed x) a b)).comp (f := fun y => g (embed y) a b) hE

private theorem kappa_embed (x : Index → ℝ) : kappa (embed x) = embed x := by
  funext a
  change conj (x a : ℂ) = (x a : ℂ)
  simp

private theorem embed_shift (x : Index → ℝ) (a : Index) (t : ℝ) :
    embed (fun b => x b + if b = a then t else 0) = shift (embed x) a (t : ℂ) := by
  funext b
  by_cases hb : b = a
  · subst b
    simp [embed, shift]
  · simp [embed, shift, hb]

private theorem tendsto_shift (x : Index → ℝ) (a : Index) :
    Tendsto (fun t : ℝ => fun b => x b + if b = a then t else 0) (𝓝 0) (𝓝 x) := by
  have hc : Continuous (fun t : ℝ => fun b => x b + if b = a then t else 0) := by
    apply continuous_pi
    intro b
    by_cases hb : b = a
    · simpa only [hb, ite_true] using continuous_const_add (x b)
    · simp only [hb, ite_false, add_zero]
      exact continuous_const
  have hz : (fun b => x b + if b = a then (0 : ℝ) else 0) = x := by
    funext b
    simp
  simpa only [hz] using (hc.continuousAt (x := (0 : ℝ))).tendsto

private theorem cast_of_conj {z : ℂ} (hz : conj z = z) : (z.re : ℂ) = z := by
  have hi : z.im = 0 := by
    have h := congrArg Complex.im hz
    simp only [Complex.conj_im] at h
    linarith
  apply Complex.ext
  · rfl
  · exact hi.symm

/-- A VALUE germ on the real slice is used along the actual real line.
The independent functions here are only an internal calculus lemma;
the final caller constructs F as re(g(embed x)) and proves this germ. -/
private theorem partial_cast {f : Point → ℂ} {F : (Index → ℝ) → ℝ} {x : Index → ℝ}
    (hf : AnalyticAt ℂ f (embed x))
    (hF : (fun y => (F y : ℂ)) =ᶠ[𝓝 x] (fun y => f (embed y))) (a : Index) :
    («partial» a F x : ℂ) = coordPartial a f (embed x) := by
  let l : ℝ → Index → ℝ := fun t b => x b + if b = a then t else 0
  have hf' : AnalyticAt ℂ f (shift (embed x) a 0) := by
    simpa only [CoordinateFields.shift_zero] using hf
  have hc : HasDerivAt (fun z : ℂ => f (shift (embed x) a z))
      (coordPartial a f (embed x)) 0 :=
    (hf'.comp (FiniteWaveGeometry.analyticAt_shift (embed x) a)).differentiableAt.hasDerivAt
  have hr : HasDerivAt (fun t : ℝ => f (embed (l t))) (coordPartial a f (embed x)) 0 := by
    simpa only [l, embed_shift, Complex.ofReal_zero] using! hc.comp_ofReal
  have hre : HasDerivAt (fun t : ℝ => (f (embed (l t))).re)
      (coordPartial a f (embed x)).re 0 := by
    simpa only [Function.comp_apply, Complex.reCLM_apply] using!
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hr
  have hline : (fun t : ℝ => (F (l t) : ℂ)) =ᶠ[𝓝 0] (fun t => f (embed (l t))) :=
    hF.comp_tendsto (tendsto_shift x a)
  have hRealLine : (fun t : ℝ => F (l t)) =ᶠ[𝓝 0] (fun t => (f (embed (l t))).re) := by
    filter_upwards [hline] with t ht
    simpa only [Complex.ofReal_re] using congrArg Complex.re ht
  have hD : HasDerivAt (fun t : ℝ => F (l t)) (coordPartial a f (embed x)).re 0 :=
    hre.congr_of_eventuallyEq hRealLine
  have hDC : HasDerivAt (fun t : ℝ => f (embed (l t)))
      ((coordPartial a f (embed x)).re : ℂ) 0 :=
    hD.ofReal_comp.congr_of_eventuallyEq hline.symm
  change ((deriv (fun t : ℝ => F (l t)) 0 : ℝ) : ℂ) = _
  rw [hD.deriv]
  exact hDC.unique hr

private theorem inverse_cast (g : MetricField) (x : Index → ℝ)
    (hV : ∀ a b, (metric g x a b : ℂ) = g (embed x) a b)
    (hd : (g (embed x)).det ≠ 0) :
    (metric g x).det ≠ 0 ∧ ∀ a b, (((metric g x)⁻¹ a b : ℝ) : ℂ) = ordinaryInverse g (embed x) a b := by
  have hM : Complex.ofRealHom.mapMatrix (metric g x) = g (embed x) := by
    ext a b
    exact hV a b
  have hdet := Complex.ofRealHom.map_det (metric g x)
  rw [hM] at hdet
  have hdR : (metric g x).det ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hdet
    exact hd hdet.symm
  have hp : g (embed x) * Complex.ofRealHom.mapMatrix ((metric g x)⁻¹) = 1 := by
    rw [← hM, ← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdR), map_one]
  have hi := Matrix.inv_eq_right_inv hp
  refine ⟨hdR, ?_⟩
  intro a b
  simpa only [ordinaryInverse] using! (congrArg (fun M : Matrix Index Index ℂ => M a b) hi).symm

/-- FIRST actual restriction gate. No inverse,derivative,connection or
reality-of-jets witness is an input. Ricci/native/signature remain separate. -/
theorem actual_metric_inverse_connection_restriction (g : MetricField)
    (hg : ∀ a b, AnalyticAt ℂ (fun z => g z a b) (0 : Point)) (hd : (g 0).det ≠ 0)
    (hG : ∀ᶠ z in 𝓝 (0 : Point), ∀ a b, conj (g (kappa z) a b) = g z a b) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball (0 : Index → ℝ) r,
      (∀ a b, AnalyticAt ℝ (fun y => metric g y a b) x) ∧
      (∀ a b, (metric g x a b : ℂ) = g (embed x) a b) ∧
      (metric g x).det ≠ 0 ∧
      (∀ a b, (((metric g x)⁻¹ a b : ℝ) : ℂ) = ordinaryInverse g (embed x) a b) ∧
      (∀ a b c, («partial» a (fun y => metric g y b c) x : ℂ) = metricFirst g (embed x) a b c) ∧
      ∀ b c m, (connection (metric g) x b c m : ℂ) =
        CoordinateFields.connection g (ordinaryInverse g) (embed x) b c m := by
  have ht : Tendsto embed (𝓝 (0 : Index → ℝ)) (𝓝 (0 : Point)) := by
    simpa only [map_zero] using (embed.continuous.continuousAt (x := (0 : Index → ℝ))).tendsto
  have hn : ∀ᶠ z : Point in 𝓝 0, ∀ a b, AnalyticAt ℂ (fun y => g y a b) z :=
    Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (fun b => (hg a b).eventually_analyticAt))
  have hdet : ∀ᶠ z : Point in 𝓝 0, (g z).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hd
  have hValues : ∀ᶠ x : Index → ℝ in 𝓝 0, ∀ a b, (metric g x a b : ℂ) = g (embed x) a b := by
    filter_upwards [ht.eventually hG] with x hx
    intro a b
    exact cast_of_conj (by simpa only [kappa_embed] using! hx a b)
  have hAll : ∀ᶠ x : Index → ℝ in 𝓝 0,
      (∀ a b, AnalyticAt ℂ (fun y => g y a b) (embed x)) ∧
      (g (embed x)).det ≠ 0 ∧
      (∀ a b, (metric g x a b : ℂ) = g (embed x) a b) ∧
      (∀ᶠ y in 𝓝 x, ∀ a b, (metric g y a b : ℂ) = g (embed y) a b) := by
    filter_upwards [ht.eventually hn, ht.eventually hdet, hValues, hValues.eventually_nhds]
      with x ha hdX hv hvN
    exact ⟨ha, hdX, hv, hvN⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hAll
  refine ⟨r, hr, ?_⟩
  intro x hx
  obtain ⟨ha, hdX, hv, hvN⟩ := hball hx
  obtain ⟨hdR, hI⟩ := inverse_cast g x hv hdX
  have hP (a b c : Index) : («partial» a (fun y => metric g y b c) x : ℂ) =
      metricFirst g (embed x) a b c :=
    partial_cast (ha b c) (hvN.mono (fun y hy => hy b c)) a
  refine ⟨fun a b => analyticAt_entry g x a b (ha a b), hv, hdR, hI, hP, ?_⟩
  intro b c m
  have hL (n : Index) :
      Complex.ofRealHom ((«partial» b (fun y => metric g y c n) x +
        «partial» c (fun y => metric g y b n) x - «partial» n (fun y => metric g y b c) x) / 2) =
      lowerConnection (metricFirst g (embed x)) b c n := by
    simp only [map_div₀, map_sub, map_add, map_ofNat]
    simp only [Complex.ofRealHom_eq_coe, hP, lowerConnection]
  change Complex.ofRealHom (∑ n, (metric g x)⁻¹ m n *
      ((«partial» b (fun y => metric g y c n) x + «partial» c (fun y => metric g y b n) x -
        «partial» n (fun y => metric g y b c) x) / 2)) =
    ∑ n, ordinaryInverse g (embed x) m n * lowerConnection (metricFirst g (embed x)) b c n
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul, hL n]
  apply congrArg (fun z : ℂ => z * lowerConnection (metricFirst g (embed x)) b c n)
  simpa only [Complex.ofRealHom_eq_coe] using hI m n

end ProjectiveTwistorEinsteinGerms.RealCoordinateMetricRestriction

namespace ProjectiveTwistorEinsteinGerms.RealCoordinateCurvatureRestriction

open FixedTangent PlaneWaves ComplexConjugate CoordinateFields CoordinateCurvature
open CoordinateMetricNegation CoordinateMetricDilationCurvature MetricSolderLorentzReality
open RealCoordinateMetricRestriction
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- Actual real coordinate curvature with upper output. -/
def raisedCurvature (h : (Index → ℝ) → Matrix Index Index ℝ) (x : Index → ℝ)
    (a b c m : Index) : ℝ :=
  «partial» a (fun y => RealCoordinateMetricRestriction.connection h y b c m) x -
    «partial» b (fun y => RealCoordinateMetricRestriction.connection h y a c m) x +
    ∑ n, (RealCoordinateMetricRestriction.connection h x a n m *
        RealCoordinateMetricRestriction.connection h x b c n -
      RealCoordinateMetricRestriction.connection h x b n m *
        RealCoordinateMetricRestriction.connection h x a c n)

def curvature (h : (Index → ℝ) → Matrix Index Index ℝ) (x : Index → ℝ)
    (a b c d : Index) : ℝ := ∑ m, h x d m * raisedCurvature h x a b c m

def ricci (h : (Index → ℝ) → Matrix Index Index ℝ) (x : Index → ℝ)
    (b c : Index) : ℝ := ∑ a, ∑ d, (h x)⁻¹ a d * curvature h x a b c d

def scalarCurvature (h : (Index → ℝ) → Matrix Index Index ℝ) (x : Index → ℝ) : ℝ :=
  ∑ b, ∑ c, (h x)⁻¹ b c * ricci h x b c

def schouten (h : (Index → ℝ) → Matrix Index Index ℝ) (x : Index → ℝ)
    (b c : Index) : ℝ := (ricci h x b c - scalarCurvature h x / 6 * h x b c) / 2

def weyl (h : (Index → ℝ) → Matrix Index Index ℝ) (x : Index → ℝ)
    (a b c d : Index) : ℝ :=
  curvature h x a b c d - h x a d * schouten h x b c +
    h x b d * schouten h x a c + h x a c * schouten h x b d -
      h x b c * schouten h x a d

/-- ALL original ordered derivative/curvature slots;real scalar derivative
and real connection insertion in EVERY existing slot. -/
def nativeJet (h : (Index → ℝ) → Matrix Index Index ℝ) :
    (k : ℕ) → (Index → ℝ) → (CoordinateCovariantJets.Slots k → Index) → ℝ
  | 0, x, v => weyl h x (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  | k + 1, x, v =>
      «partial» (v (.inl 0)) (fun y => nativeJet h k y (CoordinateCovariantJets.tail v)) x -
        ∑ j : CoordinateCovariantJets.Slots k, ∑ m : Index,
          RealCoordinateMetricRestriction.connection h x (v (.inl 0)) (CoordinateCovariantJets.tail v j) m *
            nativeJet h k x (Function.update (CoordinateCovariantJets.tail v) j m)

/- SAME-FILE private proof reuse ONLY. This is not a private export from
another module:root appends fixed214 and this text to the same Leaf. -/
private theorem derivative_cast {f : Point → ℂ} {F : (Index → ℝ) → ℝ} {x : Index → ℝ}
    (hf : AnalyticAt ℂ f (embed x))
    (he : (fun y => (F y : ℂ)) =ᶠ[𝓝 x] (fun y => f (embed y))) (a : Index) :
    («partial» a F x : ℂ) = coordPartial a f (embed x) :=
  RealCoordinateMetricRestriction.partial_cast hf he a

private theorem coord_analytic {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f x) (a : Index) : AnalyticAt ℂ (coordPartial a f) x := by
  have he : GaussianCoordinateConnection.chartPartial
      (GaussianCoordinateResidual.chartIndex.symm a) f = coordPartial a f := by
    funext y
    simp only [GaussianCoordinateConnection.chartPartial, Equiv.apply_symm_apply]
  rw [← he]
  exact GaussianCoordinateRicci.analyticAt_chartPartial hf
    (GaussianCoordinateResidual.chartIndex.symm a)

private theorem real_analytic_of_cast {f : Point → ℂ} {F : (Index → ℝ) → ℝ} {x : Index → ℝ}
    (hf : AnalyticAt ℂ f (embed x))
    (he : (fun y => (F y : ℂ)) =ᶠ[𝓝 x] (fun y => f (embed y))) : AnalyticAt ℝ F x := by
  have hR : AnalyticAt ℝ f (embed x) := hf.restrictScalars
  have hC : AnalyticAt ℝ (fun y => f (embed y)) x := by
    simpa only [Function.comp_apply] using! hR.comp (embed.analyticAt x)
  have hRe : AnalyticAt ℝ (fun y => (f (embed y)).re) x := by
    simpa only [Function.comp_apply, Complex.reCLM_apply] using!
      (Complex.reCLM.analyticAt (f (embed x))).comp (f := fun y => f (embed y)) hC
  apply hRe.congr
  filter_upwards [he] with y hy
  simpa only [Complex.ofReal_re] using (congrArg Complex.re hy).symm

private theorem ricci_analytic (g : MetricField) {z : Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) z) (hd : (g z).det ≠ 0)
    (b c : Index) : AnalyticAt ℂ (fun y => WaveMetricGeometry.ricci g (ordinaryInverse g) y b c) z := by
  have hA := analyticAt_ordinary_geometry g z hg hd
  have hR (a b c m : Index) : AnalyticAt ℂ
      (fun y => CoordinateFields.raisedCurvature g (ordinaryInverse g) y a b c m) z := by
    unfold CoordinateFields.raisedCurvature
    apply ((coord_analytic (hA.2.1 b c m) a).fun_sub
      (coord_analytic (hA.2.1 a c m) b)).fun_add
    exact Finset.analyticAt_fun_sum Finset.univ (fun n _ =>
      ((hA.2.1 a n m).fun_mul (hA.2.1 b c n)).fun_sub
        ((hA.2.1 b n m).fun_mul (hA.2.1 a c n)))
  have hL (a b c d : Index) : AnalyticAt ℂ
      (fun y => CoordinateFields.curvature g (ordinaryInverse g) y a b c d) z := by
    unfold CoordinateFields.curvature
    exact Finset.analyticAt_fun_sum Finset.univ (fun m _ => (hg d m).fun_mul (hR a b c m))
  unfold WaveMetricGeometry.ricci
  exact Finset.analyticAt_fun_sum Finset.univ (fun a _ =>
    Finset.analyticAt_fun_sum Finset.univ (fun d _ => (hA.1 a d).fun_mul (hL a b c d)))

/-- Same g only:actual real Ricci and all ordered native casts on ONE
positive real Pi ball. Whole-neighborhood connection/induction germs
are constructed BEFORE each real derivative is compared. -/
theorem actual_curvature_ricci_native_restriction (g : MetricField)
    (hg : ∀ a b, AnalyticAt ℂ (fun z => g z a b) (0 : Point)) (hd : (g 0).det ≠ 0)
    (hG : ∀ᶠ z in 𝓝 (0 : Point), ∀ a b, conj (g (kappa z) a b) = g z a b) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball (0 : Index → ℝ) r,
      (∀ a b, AnalyticAt ℝ (fun y => metric g y a b) x) ∧
      (∀ a b, (metric g x a b : ℂ) = g (embed x) a b) ∧
      (metric g x).det ≠ 0 ∧
      (∀ a b c d, (raisedCurvature (metric g) x a b c d : ℂ) =
        CoordinateFields.raisedCurvature g (ordinaryInverse g) (embed x) a b c d) ∧
      (∀ a b c d, (curvature (metric g) x a b c d : ℂ) =
        CoordinateFields.curvature g (ordinaryInverse g) (embed x) a b c d) ∧
      (∀ b c, (ricci (metric g) x b c : ℂ) = WaveMetricGeometry.ricci g (ordinaryInverse g) (embed x) b c) ∧
      (∀ b c, AnalyticAt ℝ (fun y => ricci (metric g) y b c) x) ∧
      (scalarCurvature (metric g) x : ℂ) = WaveMetricGeometry.scalarCurvature g (ordinaryInverse g) (embed x) ∧
      (∀ a b c d, (weyl (metric g) x a b c d : ℂ) =
        WaveMetricGeometry.weyl g (ordinaryInverse g) (embed x) a b c d) ∧
      (∀ k (v : CoordinateCovariantJets.Slots k → Index), (nativeJet (metric g) k x v : ℂ) =
        CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k (embed x) v) ∧
      ∀ k (v : CoordinateCovariantJets.Slots k → Index), AnalyticAt ℝ (fun y => nativeJet (metric g) k y v) x := by
  obtain ⟨r0, hr0, hBase⟩ := actual_metric_inverse_connection_restriction g hg hd hG
  have ht : Tendsto embed (𝓝 (0 : Index → ℝ)) (𝓝 (0 : Point)) := by
    simpa only [map_zero] using (embed.continuous.continuousAt (x := (0 : Index → ℝ))).tendsto
  have hNear : ∀ᶠ z : Point in 𝓝 0,
      (∀ a b, AnalyticAt ℂ (fun y => g y a b) z) ∧ (g z).det ≠ 0 :=
    (Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr
      (fun b => (hg a b).eventually_analyticAt))).and
        ((AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hd)
  obtain ⟨e, he, hReg⟩ := Metric.mem_nhds_iff.mp (ht.eventually hNear)
  let r := min r0 e
  have hr : 0 < r := lt_min hr0 he
  let D := Metric.ball (0 : Index → ℝ) r
  have hBR (x : Index → ℝ) (hx : x ∈ D) := hBase x (lt_of_lt_of_le hx (min_le_left r0 e))
  have hRG (x : Index → ℝ) (hx : x ∈ D) := hReg (lt_of_lt_of_le hx (min_le_right r0 e))
  have hAn (x : Index → ℝ) (hx : x ∈ D) :=
    analyticAt_ordinary_geometry g (embed x) (hRG x hx).1 (hRG x hx).2
  have hValue (x : Index → ℝ) (hx : x ∈ D) (a b : Index) := (hBR x hx).2.1 a b
  have hInv (x : Index → ℝ) (hx : x ∈ D) (a b : Index) := (hBR x hx).2.2.2.1 a b
  have hConn (x : Index → ℝ) (hx : x ∈ D) (a b m : Index) := (hBR x hx).2.2.2.2.2 a b m
  have hDP (x : Index → ℝ) (hx : x ∈ D) (a b c m : Index) :
      («partial» a (fun y => RealCoordinateMetricRestriction.connection (metric g) y b c m) x : ℂ) =
      coordPartial a (fun z => CoordinateFields.connection g (ordinaryInverse g) z b c m) (embed x) := by
    have hConnGerm : (fun y => (RealCoordinateMetricRestriction.connection (metric g) y b c m : ℂ))
        =ᶠ[𝓝 x] (fun y => CoordinateFields.connection g (ordinaryInverse g) (embed y) b c m) := by
      have hLocal : ∀ᶠ y : Index → ℝ in 𝓝 x, y ∈ D := Metric.isOpen_ball.mem_nhds hx
      filter_upwards [hLocal] with y hy
      exact hConn y hy b c m
    exact derivative_cast ((hAn x hx).2.1 b c m) hConnGerm a
  have hRaised (x : Index → ℝ) (hx : x ∈ D) (a b c m : Index) :
      (raisedCurvature (metric g) x a b c m : ℂ) =
      CoordinateFields.raisedCurvature g (ordinaryInverse g) (embed x) a b c m := by
    change Complex.ofRealHom (raisedCurvature (metric g) x a b c m) = _
    simp only [raisedCurvature, CoordinateFields.raisedCurvature, map_add, map_sub, map_sum, map_mul]
    simp only [Complex.ofRealHom_eq_coe, hDP x hx, hConn x hx]
  have hLower (x : Index → ℝ) (hx : x ∈ D) (a b c d : Index) :
      (curvature (metric g) x a b c d : ℂ) = CoordinateFields.curvature g (ordinaryInverse g) (embed x) a b c d := by
    change Complex.ofRealHom (curvature (metric g) x a b c d) = _
    simp only [curvature, CoordinateFields.curvature, map_sum, map_mul]
    simp only [Complex.ofRealHom_eq_coe, hValue x hx, hRaised x hx]
  have hRic (x : Index → ℝ) (hx : x ∈ D) (b c : Index) :
      (ricci (metric g) x b c : ℂ) = WaveMetricGeometry.ricci g (ordinaryInverse g) (embed x) b c := by
    change Complex.ofRealHom (ricci (metric g) x b c) = _
    simp only [ricci, WaveMetricGeometry.ricci, map_sum, map_mul]
    simp only [Complex.ofRealHom_eq_coe, hInv x hx, hLower x hx]
  have hScalar (x : Index → ℝ) (hx : x ∈ D) :
      (scalarCurvature (metric g) x : ℂ) = WaveMetricGeometry.scalarCurvature g (ordinaryInverse g) (embed x) := by
    change Complex.ofRealHom (scalarCurvature (metric g) x) = _
    simp only [scalarCurvature, WaveMetricGeometry.scalarCurvature, map_sum, map_mul]
    simp only [Complex.ofRealHom_eq_coe, hInv x hx, hRic x hx]
  have hSchouten (x : Index → ℝ) (hx : x ∈ D) (b c : Index) :
      (schouten (metric g) x b c : ℂ) = WaveMetricGeometry.schouten g (ordinaryInverse g) (embed x) b c := by
    change Complex.ofRealHom (schouten (metric g) x b c) = _
    simp only [schouten, WaveMetricGeometry.schouten, map_div₀, map_ofNat, map_sub, map_mul]
    simp only [Complex.ofRealHom_eq_coe, hRic x hx, hScalar x hx, hValue x hx]
  have hW (x : Index → ℝ) (hx : x ∈ D) (a b c d : Index) :
      (weyl (metric g) x a b c d : ℂ) = WaveMetricGeometry.weyl g (ordinaryInverse g) (embed x) a b c d := by
    change Complex.ofRealHom (weyl (metric g) x a b c d) = _
    simp only [weyl, WaveMetricGeometry.weyl, map_add, map_sub, map_mul]
    simp only [Complex.ofRealHom_eq_coe, hLower x hx, hValue x hx, hSchouten x hx]
  have hNative : ∀ k (x : Index → ℝ), x ∈ D → ∀ v : CoordinateCovariantJets.Slots k → Index,
      (nativeJet (metric g) k x v : ℂ) = CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k (embed x) v := by
    intro k
    induction k with
    | zero => intro x hx v; exact hW x hx _ _ _ _
    | succ k ih =>
        intro x hx v
        have hIHGerm : (fun y => (nativeJet (metric g) k y (CoordinateCovariantJets.tail v) : ℂ))
            =ᶠ[𝓝 x] (fun y => CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k (embed y) (CoordinateCovariantJets.tail v)) := by
          have hLocal : ∀ᶠ y : Index → ℝ in 𝓝 x, y ∈ D := Metric.isOpen_ball.mem_nhds hx
          filter_upwards [hLocal] with y hy
          exact ih y hy _
        have hD := derivative_cast ((hAn x hx).2.2.2 k (CoordinateCovariantJets.tail v)) hIHGerm (v (.inl 0))
        change Complex.ofRealHom («partial» (v (.inl 0))
          (fun y => nativeJet (metric g) k y (CoordinateCovariantJets.tail v)) x -
            ∑ j : CoordinateCovariantJets.Slots k, ∑ m : Index,
              RealCoordinateMetricRestriction.connection (metric g) x (v (.inl 0)) (CoordinateCovariantJets.tail v j) m *
                nativeJet (metric g) k x (Function.update (CoordinateCovariantJets.tail v) j m)) = _
        simp only [CoordinateCovariantJets.nativeJet_succ, CoordinateCovariantJets.step,
          map_sub, map_sum, map_mul]
        simp only [Complex.ofRealHom_eq_coe, hD, hConn x hx, ih x hx]
  refine ⟨r, hr, ?_⟩
  intro x hx
  have hRicAn (b c : Index) : AnalyticAt ℝ (fun y => ricci (metric g) y b c) x := by
    apply real_analytic_of_cast (ricci_analytic g (hRG x hx).1 (hRG x hx).2 b c)
    have hLocal : ∀ᶠ y : Index → ℝ in 𝓝 x, y ∈ D := Metric.isOpen_ball.mem_nhds hx
    filter_upwards [hLocal] with y hy
    exact hRic y hy b c
  have hNativeAn (k : ℕ) (v : CoordinateCovariantJets.Slots k → Index) :
      AnalyticAt ℝ (fun y => nativeJet (metric g) k y v) x := by
    apply real_analytic_of_cast ((hAn x hx).2.2.2 k v)
    have hLocal : ∀ᶠ y : Index → ℝ in 𝓝 x, y ∈ D := Metric.isOpen_ball.mem_nhds hx
    filter_upwards [hLocal] with y hy
    exact hNative k y hy v
  exact ⟨(hBR x hx).1, hValue x hx, (hBR x hx).2.2.1, hRaised x hx, hLower x hx,
    hRic x hx, hRicAn, hScalar x hx, hW x hx, fun k v => hNative k x hx v, hNativeAn⟩

/-- Conditional real Einstein EQUATION,from an actual upstream complex
Ricci equation on the SAME g. This does not assert Lorentz signature or
an N-only source construction;the upstream equation must come from242. -/
theorem real_einstein_equation_of_complex_germ (g : MetricField)
    (hg : ∀ a b, AnalyticAt ℂ (fun z => g z a b) (0 : Point)) (hd : (g 0).det ≠ 0)
    (hG : ∀ᶠ z in 𝓝 (0 : Point), ∀ a b, conj (g (kappa z) a b) = g z a b)
    (Lambda : ℝ)
    (hE : ∀ᶠ z in 𝓝 (0 : Point), ∀ a b,
      WaveMetricGeometry.ricci g (ordinaryInverse g) z a b = (Lambda : ℂ) * g z a b) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball (0 : Index → ℝ) r,
      (∀ a b, AnalyticAt ℝ (fun y => metric g y a b) x) ∧
      (metric g x).det ≠ 0 ∧
      (∀ a b, AnalyticAt ℝ (fun y => ricci (metric g) y a b) x) ∧
      ∀ a b, ricci (metric g) x a b = Lambda * metric g x a b := by
  obtain ⟨r0, hr0, hR⟩ := actual_curvature_ricci_native_restriction g hg hd hG
  have ht : Tendsto embed (𝓝 (0 : Index → ℝ)) (𝓝 (0 : Point)) := by
    simpa only [map_zero] using (embed.continuous.continuousAt (x := (0 : Index → ℝ))).tendsto
  obtain ⟨e, he, hEB⟩ := Metric.mem_nhds_iff.mp (ht.eventually hE)
  refine ⟨min r0 e, lt_min hr0 he, ?_⟩
  intro x hx
  have hxR := hR x (lt_of_lt_of_le hx (min_le_left r0 e))
  have hxE := hEB (lt_of_lt_of_le hx (min_le_right r0 e))
  refine ⟨hxR.1, hxR.2.2.1, hxR.2.2.2.2.2.2.1, ?_⟩
  intro a b
  apply Complex.ofReal_injective
  change (ricci (metric g) x a b : ℂ) = Complex.ofRealHom (Lambda * metric g x a b)
  calc
    (ricci (metric g) x a b : ℂ) =
        WaveMetricGeometry.ricci g (ordinaryInverse g) (embed x) a b := hxR.2.2.2.2.2.1 a b
    _ = (Lambda : ℂ) * g (embed x) a b := hxE a b
    _ = Complex.ofRealHom (Lambda * metric g x a b) := by
      rw [map_mul]
      simp only [Complex.ofRealHom_eq_coe, hxR.2.1 a b]

end ProjectiveTwistorEinsteinGerms.RealCoordinateCurvatureRestriction

namespace ProjectiveTwistorEinsteinGerms.RealGaussianLorentzBasis

open Module FixedTangent PlaneWaves LorentzWavePair ComplexConjugate
open MetricFrameOperations IndefiniteMetricFrame ActualTTGaussianFrameEquiv
open MetricSolderLorentzReality GaussianCoordinateResidual RealCoordinateMetricRestriction
open scoped BigOperators Topology Matrix.Norms.Elementwise

/-- Same original real Pi tangent,with the entrywise real matrix of A. -/
def realMatrix (A : Matrix Index Index ℂ) : Matrix Index Index ℝ :=
  Matrix.of (fun a b => (A a b).re)

/-- Actual real bilinear contraction,no auxiliary inner product. -/
def realPair (A : Matrix Index Index ℝ) (u v : Index → ℝ) : ℝ :=
  ∑ a, ∑ b, A a b * u a * v b

/-- Constructed from the existing explicit real physical frame and the
same chartIndex reindex. Inverses are computed,not supplied witnesses. -/
def realCoordinates : ↥hermitianSubspace ≃ₗ[ℝ] (Index → ℝ) :=
  PhysicalFrame.realFrameEquiv.symm.trans
    (LinearEquiv.piCongrLeft ℝ (fun _ : Index => ℝ) chartIndex)

/-- The equivalence is EXACTLY Re(Sv),and S maps its domain into kappa-fixed
Gaussian vectors. No isometry between H and the Gaussian Pi norm. -/
theorem realCoordinates_cast (v : ↥hermitianSubspace) :
    embed (realCoordinates v) = S (v : Point) := by
  funext a
  obtain ⟨j, rfl⟩ := chartIndex.surjective a
  have hReindex : realCoordinates v (chartIndex j) = PhysicalFrame.realFrameEquiv.symm v j := by
    change (Equiv.piCongrLeft (fun _ : Index => ℝ) chartIndex)
      (PhysicalFrame.realFrameEquiv.symm v) (chartIndex j) = PhysicalFrame.realFrameEquiv.symm v j
    exact Equiv.piCongrLeft_apply_apply (fun _ : Index => ℝ) chartIndex
      (PhysicalFrame.realFrameEquiv.symm v) j
  have hFrame : PhysicalFrame.realFrameEquiv.symm v j =
      (PhysicalFrame.pointToCoordinates (v : Point) j).re := by
    rfl
  calc
    embed (realCoordinates v) (chartIndex j) = ((realCoordinates v (chartIndex j) : ℝ) : ℂ) := rfl
    _ = ((PhysicalFrame.realFrameEquiv.symm v j : ℝ) : ℂ) :=
      congrArg (fun t : ℝ => (t : ℂ)) hReindex
    _ = ((PhysicalFrame.pointToCoordinates (v : Point) j).re : ℂ) :=
      congrArg (fun t : ℝ => (t : ℂ)) hFrame
    _ = PhysicalFrame.pointToCoordinates (v : Point) j :=
      PhysicalFrame.real_coordinates_cast (v : Point)
        ((mem_hermitianSubspace _).mp v.property) j
    _ = S (v : Point) (chartIndex j) := by
      simpa only [Equiv.symm_apply_apply] using (S_apply (v : Point) (chartIndex j)).symm

/-- BOTH actual complex inverse and real-structure compatibility of the
inverse. This is not a merely injective map onto an unspecified real image. -/
theorem realCoordinates_inverse (y : Index → ℝ) :
    (realCoordinates.symm y : Point) = ActualTTGaussianWave.T (embed y) ∧
      sigma (ActualTTGaussianWave.T (embed y)) = ActualTTGaussianWave.T (embed y) := by
  have hc := realCoordinates_cast (realCoordinates.symm y)
  rw [realCoordinates.apply_symm_apply] at hc
  refine ⟨?_, ?_⟩
  · calc
      (realCoordinates.symm y : Point) =
          ActualTTGaussianWave.T (S (realCoordinates.symm y : Point)) :=
        (inverse_identities.2.1 _).symm
      _ = _ := congrArg ActualTTGaussianWave.T hc.symm
  · have hFix : kappa (embed y) = embed y := by
      funext a
      change conj (y a : ℂ) = (y a : ℂ)
      simp
    exact (T_kappa (embed y)).trans (congrArg ActualTTGaussianWave.T hFix)

theorem physicalGram_symmetric (A : Matrix Index Index ℂ)
    (hA : ∀ a b, A a b = A b a) (a b : Index) :
    physicalGram A a b = physicalGram A b a :=
  MetricFrameOperations.pair_symm A hA _ _

/-- An actual basis of the ORIGINAL REAL4,obtained by mapping the existing
sigma-fixed real basis through the computed equivalence. All helpers in
this computed definition are public. -/
def realBasis (A : Matrix Index Index ℂ)
    (hReal : ∀ a b, conj (A a b) = A a b) (hSym : ∀ a b, A a b = A b a)
    (hD : Admissible (physicalGram A)) : Basis (Fin 4) ℝ (Index → ℝ) :=
  (RealMetricFrame.realBasis (physicalGram A) hD (physicalGram_symmetric A hSym)
    (physicalGram_sigma A hReal)).map realCoordinates

/-- The constructed real basis is precisely Re(S(solder(M) frame_j)). -/
theorem realBasis_cast (A : Matrix Index Index ℂ)
    (hReal : ∀ a b, conj (A a b) = A a b) (hSym : ∀ a b, A a b = A b a)
    (hD : Admissible (physicalGram A)) (j : Fin 4) :
    embed (realBasis A hReal hSym hD j) =
      S (MetricSolder.solder (physicalGram A) (PhysicalFrame.frame j)) := by
  rw [realBasis, Basis.map_apply, realCoordinates_cast, RealMetricFrame.realBasis_apply,
    MetricSolder.solder_on_seed (physicalGram A) hD (physicalGram_symmetric A hSym) j]

private theorem cast_of_conj {z : ℂ} (hz : conj z = z) : (z.re : ℂ) = z := by
  have hi : z.im = 0 := by
    have h := congrArg Complex.im hz
    simp only [Complex.conj_im] at h
    linarith
  apply Complex.ext
  · rfl
  · exact hi.symm

private theorem real_pair_cast (A : Matrix Index Index ℂ)
    (hReal : ∀ a b, conj (A a b) = A a b) (u v : Index → ℝ) :
    (realPair (realMatrix A) u v : ℂ) = MetricFrameOperations.pair A (embed u) (embed v) := by
  change Complex.ofRealHom (∑ a, ∑ b, (A a b).re * u a * v b) = _
  simp only [map_sum, map_mul, MetricFrameOperations.pair]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp only [Complex.ofRealHom_eq_coe]
  rw [cast_of_conj (hReal a b)]
  rfl

/- SAME-FILE private proof reuse from the already adopted moving326.
It proves finite bilinearity for ANY actual CLM;not an input witness. -/
private theorem gram_pair (A : Matrix Index Index ℂ) (u v : Point) :
    MetricFrameOperations.pair (physicalGram A) u v = MetricFrameOperations.pair A (S u) (S v) :=
  ActualGaussianSelectedMovingFrameVariation.pair_linear_pullback A S u v

private theorem real_pair_transport (A : Matrix Index Index ℂ)
    (hReal : ∀ a b, conj (A a b) = A a b) (u v : ↥hermitianSubspace) :
    realPair (realMatrix A) (realCoordinates u) (realCoordinates v) =
      RealMetricFrame.realPair (physicalGram A) u v := by
  apply Complex.ofReal_injective
  calc
    (realPair (realMatrix A) (realCoordinates u) (realCoordinates v) : ℂ) =
        MetricFrameOperations.pair A (embed (realCoordinates u)) (embed (realCoordinates v)) :=
      real_pair_cast A hReal _ _
    _ = MetricFrameOperations.pair A (S (u : Point)) (S (v : Point)) := by
      rw [realCoordinates_cast, realCoordinates_cast]
    _ = MetricFrameOperations.pair (physicalGram A) (u : Point) (v : Point) := (gram_pair A _ _).symm
    _ = _ := (RealMetricFrame.realPair_cast (physicalGram A) (physicalGram_sigma A hReal) u v).symm

private def pairLeftLinear (A : Matrix Index Index ℝ) (w : Index → ℝ) : (Index → ℝ) →ₗ[ℝ] ℝ where
  toFun u := realPair A u w
  map_add' u v := by
    simp only [realPair, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [realPair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

/-- GENUINE real Lorentz basis plus BOTH actual nondegeneracy kernels.
No real basis,frame inverse or Gram witness is an input. Admissibility
is the actual computed Gram/root domain,not a supplied normalization. -/
theorem actual_real_lorentz_basis (A : Matrix Index Index ℂ)
    (hReal : ∀ a b, conj (A a b) = A a b) (hSym : ∀ a b, A a b = A b a)
    (hD : Admissible (physicalGram A)) :
    (∀ j l : Fin 4,
      realPair (realMatrix A) (realBasis A hReal hSym hD j) (realBasis A hReal hSym hD l) =
        if j = l then (if j = 0 then 1 else -1) else 0) ∧
    (∀ u : Index → ℝ, (∀ v, realPair (realMatrix A) u v = 0) → u = 0) ∧
    (∀ v : Index → ℝ, (∀ u, realPair (realMatrix A) u v = 0) → v = 0) := by
  let B := realBasis A hReal hSym hD
  have hGram (j l : Fin 4) : realPair (realMatrix A) (B j) (B l) =
      if j = l then (if j = 0 then 1 else -1) else 0 := by
    change realPair (realMatrix A) (realBasis A hReal hSym hD j) (realBasis A hReal hSym hD l) = _
    simp only [realBasis, Basis.map_apply]
    rw [real_pair_transport A hReal]
    exact RealMetricFrame.realBasis_gram (physicalGram A) hD (physicalGram_symmetric A hSym)
      (physicalGram_sigma A hReal) j l
  have hLeft (u : Index → ℝ) (hu : ∀ v, realPair (realMatrix A) u v = 0) : u = 0 := by
    apply B.repr.injective
    ext k
    have he := congrArg (pairLeftLinear (realMatrix A) (B k)) (B.sum_repr u)
    simp only [map_sum, map_smul, smul_eq_mul] at he
    change (∑ j : Fin 4, B.repr u j * realPair (realMatrix A) (B j) (B k)) =
      realPair (realMatrix A) u (B k) at he
    rw [hu (B k)] at he
    have hk : B.repr u k * (if k = 0 then (1 : ℝ) else -1) = 0 := by
      simpa only [hGram, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using he
    have hc : B.repr u k = 0 :=
      (mul_eq_zero.mp hk).resolve_right (by split_ifs <;> norm_num)
    simpa only [map_zero, Finsupp.zero_apply] using hc
  have hPairSym (u v : Index → ℝ) : realPair (realMatrix A) u v = realPair (realMatrix A) v u := by
    apply Complex.ofReal_injective
    rw [real_pair_cast A hReal, real_pair_cast A hReal]
    exact MetricFrameOperations.pair_symm A hSym _ _
  exact ⟨hGram, hLeft, fun v hv => hLeft v (fun u => (hPairSym v u).trans (hv u))⟩

end ProjectiveTwistorEinsteinGerms.RealGaussianLorentzBasis

namespace ProjectiveTwistorEinsteinGerms.RealLorentzEinsteinRestriction

open Module FixedTangent PlaneWaves LorentzWavePair ComplexConjugate CoordinateFields
open CoordinateMetricNegation MetricSolderLorentzReality ActualTTGaussianFrameEquiv
open RealCoordinateMetricRestriction IndefiniteMetricFrame
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- Nondegeneracy comes from the CONSTRUCTED real basis,then the actual
real matrix kernel and genuine real-to-complex ring embedding. No unit
or inverse witness is added to the final generic theorem. -/
private theorem det_ne_zero_of_origin_domain (A : Matrix Index Index ℂ)
    (hReal : ∀ a b, conj (A a b) = A a b) (hSym : ∀ a b, A a b = A b a)
    (hD : Admissible (physicalGram A)) : A.det ≠ 0 := by
  let M := RealGaussianLorentzBasis.realMatrix A
  have hKernel := (RealGaussianLorentzBasis.actual_real_lorentz_basis A hReal hSym hD).2.2
  have hPair (u v : Index → ℝ) : RealGaussianLorentzBasis.realPair M u v =
      ∑ a, u a * (M.mulVec v) a := by
    simp only [RealGaussianLorentzBasis.realPair, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hInjective : Function.Injective M.mulVec := by
    intro u v huv
    have hz : M.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    apply sub_eq_zero.mp
    apply hKernel (u - v)
    intro w
    rw [hPair, hz]
    simp
  have hUnit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp hInjective
  have hdR : M.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hUnit)
  have hCast : Complex.ofRealHom.mapMatrix M = A := by
    ext a b
    change ((A a b).re : ℂ) = A a b
    exact RealGaussianLorentzBasis.cast_of_conj (hReal a b)
  have hdet := Complex.ofRealHom.map_det M
  rw [hCast] at hdet
  simp only [Complex.ofRealHom_eq_coe] at hdet
  intro hz
  have hzero : (M.det : ℂ) = 0 := by simpa only [hz] using hdet
  exact hdR (Complex.ofReal_injective (by simpa only [Complex.ofReal_zero] using hzero))

private theorem eventually_gram_admissible (g : MetricField)
    (hg : ∀ a b, AnalyticAt ℂ (fun z => g z a b) (0 : Point))
    (hD0 : Admissible (physicalGram (g 0))) :
    ∀ᶠ z in 𝓝 (0 : Point), Admissible (physicalGram (g z)) := by
  have hM (a b : Index) : AnalyticAt ℂ (fun z => physicalGram (g z) a b) (0 : Point) :=
    MetricFrameOperations.analyticAt_pair hg (fun _ => analyticAt_const) (fun _ => analyticAt_const)
  have hScalar (j : Fin 4) : ∀ᶠ z in 𝓝 (0 : Point),
      scalar (physicalGram (g z)) j ∈ AnalyticSquareRoot.domain :=
    (AnalyticMetricFrame.analyticAt_scalar hM hD0 j).continuousAt.eventually
      (AnalyticSquareRoot.isOpen_domain.mem_nhds (hD0 j))
  filter_upwards [hScalar 0, hScalar 1, hScalar 2, hScalar 3] with z h0 h1 h2 h3
  intro j
  fin_cases j <;> assumption

/-- SAME g,actual real Ricci,and actual real Lorentz basis at EVERY real
point of one common ball. No basis,signature,curvature reality,determinant
or real-solution witness is an input. Origin admissibility is computed
from physicalGram(g0);flat physicalGram(g0)=eta supplies it as a special case. -/
theorem exists_real_lorentz_einstein_ball (g : MetricField)
    (hg : ∀ a b, AnalyticAt ℂ (fun z => g z a b) (0 : Point))
    (hG : ∀ᶠ z in 𝓝 (0 : Point), ∀ a b, conj (g (kappa z) a b) = g z a b)
    (hSym : ∀ᶠ z in 𝓝 (0 : Point), ∀ a b, g z a b = g z b a)
    (hD0 : Admissible (physicalGram (g 0))) (Lambda : ℝ)
    (hE : ∀ᶠ z in 𝓝 (0 : Point), ∀ a b,
      WaveMetricGeometry.ricci g (ordinaryInverse g) z a b = (Lambda : ℂ) * g z a b) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball (0 : Index → ℝ) r,
      (∀ a b, AnalyticAt ℝ (fun y => metric g y a b) x) ∧
      (∀ a b, metric g x a b = metric g x b a) ∧
      (metric g x).det ≠ 0 ∧
      (∀ a b, AnalyticAt ℝ (fun y => RealCoordinateCurvatureRestriction.ricci (metric g) y a b) x) ∧
      (∀ a b, RealCoordinateCurvatureRestriction.ricci (metric g) x a b = Lambda * metric g x a b) ∧
      ∃ B : Basis (Fin 4) ℝ (Index → ℝ),
        (∀ j, embed (B j) = S (MetricSolder.solder (physicalGram (g (embed x))) (PhysicalFrame.frame j))) ∧
        (∀ j l : Fin 4, RealGaussianLorentzBasis.realPair (metric g x) (B j) (B l) =
          if j = l then (if j = 0 then 1 else -1) else 0) ∧
        (∀ u : Index → ℝ, (∀ v, RealGaussianLorentzBasis.realPair (metric g x) u v = 0) → u = 0) ∧
        (∀ v : Index → ℝ, (∀ u, RealGaussianLorentzBasis.realPair (metric g x) u v = 0) → v = 0) := by
  have hk0 : kappa (0 : Point) = 0 := by funext a; simp [kappa]
  have hReal0 (a b : Index) : conj (g 0 a b) = g 0 a b := by
    simpa only [hk0] using! hG.self_of_nhds a b
  have hd0 : (g 0).det ≠ 0 :=
    det_ne_zero_of_origin_domain (g 0) hReal0 hSym.self_of_nhds hD0
  obtain ⟨rE, hrE, hRealE⟩ := RealCoordinateCurvatureRestriction.real_einstein_equation_of_complex_germ
    g hg hd0 hG Lambda hE
  have ht : Tendsto embed (𝓝 (0 : Index → ℝ)) (𝓝 (0 : Point)) := by
    simpa only [map_zero] using (embed.continuous.continuousAt (x := (0 : Index → ℝ))).tendsto
  have hK (x : Index → ℝ) : kappa (embed x) = embed x := by
    funext a
    change conj (x a : ℂ) = (x a : ℂ)
    simp
  have hNear : ∀ᶠ x : Index → ℝ in 𝓝 0,
      (∀ a b, conj (g (embed x) a b) = g (embed x) a b) ∧
      (∀ a b, g (embed x) a b = g (embed x) b a) ∧
      Admissible (physicalGram (g (embed x))) := by
    filter_upwards [ht.eventually hG, ht.eventually hSym,
      ht.eventually (eventually_gram_admissible g hg hD0)] with x hx hs hD
    refine ⟨?_, hs, hD⟩
    intro a b
    simpa only [hK x] using! hx a b
  obtain ⟨e, he, hData⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨min rE e, lt_min hrE he, ?_⟩
  intro x hx
  obtain ⟨hAnR, hdR, hRicAn, hRicE⟩ := hRealE x (lt_of_lt_of_le hx (min_le_left rE e))
  obtain ⟨hRealX, hSymX, hDX⟩ := hData (lt_of_lt_of_le hx (min_le_right rE e))
  have hSymR (a b : Index) : metric g x a b = metric g x b a :=
    congrArg Complex.re (hSymX a b)
  let B := RealGaussianLorentzBasis.realBasis (g (embed x)) hRealX hSymX hDX
  have hMat : RealGaussianLorentzBasis.realMatrix (g (embed x)) = metric g x := rfl
  refine ⟨hAnR, hSymR, hdR, hRicAn, hRicE, B, ?_, ?_⟩
  · intro j
    exact RealGaussianLorentzBasis.realBasis_cast (g (embed x)) hRealX hSymX hDX j
  · simpa only [hMat] using!
      RealGaussianLorentzBasis.actual_real_lorentz_basis (g (embed x)) hRealX hSymX hDX

end ProjectiveTwistorEinsteinGerms.RealLorentzEinsteinRestriction

namespace ProjectiveTwistorEinsteinGerms.ActualNativeConjugateReadouts

open FixedTangent PlaneWaves LorentzWavePair ComplexConjugate CoordinateFields CoordinateCurvature
open CoordinateCovariantJets OrderZeroCurvature HighestSpinor
open CoordinateMetricNegation CoordinateMetricDilationCurvature MetricSolderLorentzReality
open MetricFrameOperations IndefiniteMetricFrame ActualTTGaussianFrameEquiv
open GaussianCoordinateResidual ActualConstraintJets ActualGaussianFiniteCKAdapter
open ActualGaussianSelectedNativeJetVariation ActualGaussianSelectedMovingFrameVariation
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private def RG (f : Point → ℂ) : Prop :=
  (fun x => conj (f (kappa x))) =ᶠ[𝓝 (0 : Point)] f

private theorem kappa_zero : kappa (0 : Point) = 0 := by funext a; simp [kappa]

private theorem kappa_continuous : Continuous kappa := by
  apply continuous_pi
  intro a
  exact Complex.continuous_conj.comp (continuous_apply a)

private theorem kappa_tendsto : Tendsto kappa (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
  simpa only [kappa_zero] using (kappa_continuous.continuousAt (x := (0 : Point))).tendsto

private theorem kappa_shift (x : Point) (a : Index) (t : ℂ) :
    kappa (shift x a t) = shift (kappa x) a (conj t) := by
  funext b
  by_cases h : b = a <;> simp [kappa, shift, h]

private theorem coord_congr {f F : Point → ℂ} {x : Point}
    (h : f =ᶠ[𝓝 x] F) (a : Index) : coordPartial a f x = coordPartial a F x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [CoordinateFields.shift_zero] using
      ((CoordinateFields.continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (h.comp_tendsto ht).deriv_eq

private theorem coord_reflection {f : Point → ℂ} {x : Point}
    (hf : AnalyticAt ℂ f (kappa x)) (a : Index) :
    coordPartial a (fun y => conj (f (kappa y))) x = conj (coordPartial a f (kappa x)) := by
  have hf' : AnalyticAt ℂ f (shift (kappa x) a 0) := by
    simpa only [CoordinateFields.shift_zero] using hf
  have hd : HasDerivAt (fun t : ℂ => f (shift (kappa x) a t))
      (coordPartial a f (kappa x)) 0 :=
    (hf'.comp (FiniteWaveGeometry.analyticAt_shift (kappa x) a)).differentiableAt.hasDerivAt
  have hc : HasDerivAt (fun t : ℂ => conj (f (shift (kappa x) a (conj t))))
      (conj (coordPartial a f (kappa x))) 0 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    have hs := hd.hasFDerivAt.star_star
    simp only [star_zero] at hs
    have hFun : (star ∘ (fun t : ℂ => f (shift (kappa x) a t)) ∘ star) =
        (fun t : ℂ => conj (f (shift (kappa x) a (conj t)))) := rfl
    rw [hFun] at hs
    apply hs.congr_fderiv
    apply ContinuousLinearMap.ext
    intro z
    simp
  change deriv (fun t : ℂ => conj (f (kappa (shift x a t)))) 0 = _
  simpa only [kappa_shift] using! hc.deriv

private theorem rg_add {f h : Point → ℂ} (hf : RG f) (hh : RG h) : RG (fun x => f x + h x) := by
  filter_upwards [hf, hh] with x hx hy
  simp only [map_add, hx, hy]

private theorem rg_sub {f h : Point → ℂ} (hf : RG f) (hh : RG h) : RG (fun x => f x - h x) := by
  filter_upwards [hf, hh] with x hx hy
  simp only [map_sub, hx, hy]

private theorem rg_mul {f h : Point → ℂ} (hf : RG f) (hh : RG h) : RG (fun x => f x * h x) := by
  filter_upwards [hf, hh] with x hx hy
  simp only [map_mul, hx, hy]

private theorem rg_div {f : Point → ℂ} (hf : RG f) (c : ℂ) (hc : conj c = c) : RG (fun x => f x / c) := by
  filter_upwards [hf] with x hx
  simp only [map_div₀, hx, hc]

private theorem rg_sum {I : Type*} [Fintype I] (F : I → Point → ℂ)
    (hF : ∀ i, RG (F i)) : RG (fun x => ∑ i, F i x) := by
  have hn : ∀ᶠ x in 𝓝 (0 : Point), ∀ i, conj (F i (kappa x)) = F i x := Filter.eventually_all.mpr hF
  filter_upwards [hn] with x hx
  simpa only [map_sum] using! Finset.sum_congr rfl (fun i _ => hx i)

/-- The reflection identity is used as a germ at EACH nearby point before
coordinate differentiation;neither point values nor Real-AN imply this. -/
private theorem rg_coord {f : Point → ℂ} (hf : AnalyticAt ℂ f (0 : Point))
    (a : Index) (hR : RG f) : RG (coordPartial a f) := by
  have hn : ∀ᶠ x in 𝓝 (0 : Point), AnalyticAt ℂ f (kappa x) :=
    kappa_tendsto.eventually hf.eventually_analyticAt
  filter_upwards [hR.eventually_nhds, hn] with x he ha
  exact (coord_reflection ha a).symm.trans (coord_congr he a)

private theorem inverse_rg (g : MetricField)
    (hG : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, conj (g (kappa x) a b) = g x a b)
    (a b : Index) : RG (fun x => ordinaryInverse g x a b) := by
  let B : Matrix Index Index ℂ → Matrix Index Index ℂ :=
    fun M => Matrix.of (fun i j => conj (M i j))
  have hB (M : Matrix Index Index ℂ) : B M = M.conjTranspose.transpose := by
    ext i j
    rfl
  have hInverse (M : Matrix Index Index ℂ) : B (M⁻¹) = (B M)⁻¹ := by
    rw [hB, hB, Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv]
  filter_upwards [hG] with x hx
  have hm : B (g (kappa x)) = g x := by
    ext i j
    exact hx i j
  have hi := congrArg (fun M : Matrix Index Index ℂ => M a b) (hInverse (g (kappa x)))
  change conj ((g (kappa x))⁻¹ a b) = ((B (g (kappa x)))⁻¹) a b at hi
  simpa only [ordinaryInverse, hm] using! hi

private theorem native_germs (g : MetricField)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (0 : Point)) (hd : (g 0).det ≠ 0)
    (hG : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, conj (g (kappa x) a b) = g x a b) :
    ∀ k (v : CoordinateCovariantJets.Slots k → Index), RG (fun x => nativeJet g (ordinaryInverse g) k x v) := by
  have hAn := analyticAt_ordinary_geometry g 0 hg hd
  have hM (a b : Index) : RG (fun x => g x a b) := hG.mono (fun x hx => hx a b)
  have hI (a b : Index) : RG (fun x => ordinaryInverse g x a b) := inverse_rg g hG a b
  have hF (a b c : Index) : RG (fun x => metricFirst g x a b c) := rg_coord (hg b c) a (hM b c)
  have hL (a b c : Index) : RG (fun x => lowerConnection (metricFirst g x) a b c) :=
    rg_div (rg_sub (rg_add (hF a b c) (hF b a c)) (hF c a b)) 2 (by norm_num [map_ofNat])
  have hC (a b m : Index) : RG (fun x => connection g (ordinaryInverse g) x a b m) := by
    change RG (fun x => ∑ n, ordinaryInverse g x m n * lowerConnection (metricFirst g x) a b n)
    exact rg_sum _ (fun n => rg_mul (hI m n) (hL a b n))
  have hR (a b c d : Index) : RG (fun x => raisedCurvature g (ordinaryInverse g) x a b c d) :=
    rg_add (rg_sub (rg_coord (hAn.2.1 b c d) a (hC b c d))
      (rg_coord (hAn.2.1 a c d) b (hC a c d)))
      (rg_sum _ (fun n => rg_sub (rg_mul (hC a n d) (hC b c n)) (rg_mul (hC b n d) (hC a c n))))
  have hLC (a b c d : Index) : RG (fun x => curvature g (ordinaryInverse g) x a b c d) :=
    rg_sum _ (fun m => rg_mul (hM d m) (hR a b c m))
  have hRic (b c : Index) : RG (fun x => WaveMetricGeometry.ricci g (ordinaryInverse g) x b c) :=
    rg_sum _ (fun a => rg_sum _ (fun d => rg_mul (hI a d) (hLC a b c d)))
  have hSc : RG (fun x => WaveMetricGeometry.scalarCurvature g (ordinaryInverse g) x) :=
    rg_sum _ (fun b => rg_sum _ (fun c => rg_mul (hI b c) (hRic b c)))
  have hP (b c : Index) : RG (fun x => WaveMetricGeometry.schouten g (ordinaryInverse g) x b c) :=
    rg_div (rg_sub (hRic b c) (rg_mul (rg_div hSc 6 (by norm_num [map_ofNat]))
      (hM b c))) 2 (by norm_num [map_ofNat])
  have hW (a b c d : Index) : RG (fun x => WaveMetricGeometry.weyl g (ordinaryInverse g) x a b c d) :=
    rg_sub (rg_add (rg_add (rg_sub (hLC a b c d) (rg_mul (hM a d) (hP b c)))
      (rg_mul (hM b d) (hP a c))) (rg_mul (hM a c) (hP b d))) (rg_mul (hM b c) (hP a d))
  intro k
  induction k with
  | zero => intro v; exact hW _ _ _ _
  | succ k ih =>
      intro v
      exact rg_sub (rg_coord (hAn.2.2.2 k (tail v)) (v (.inl 0)) (ih (tail v)))
        (rg_sum _ (fun j => rg_sum _ (fun m =>
          rg_mul (hC (v (.inl 0)) (tail v j) m) (ih (Function.update (tail v) j m)))))

/-- Derived actual all-order native reality at the origin. Final inputs
are the SAME metric's An,actual unit,and local field reflection ONLY. -/
theorem actual_native_conj_at_zero (g : MetricField)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (0 : Point)) (hd : (g 0).det ≠ 0)
    (hG : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, conj (g (kappa x) a b) = g x a b) :
    ∀ k (v : CoordinateCovariantJets.Slots k → Index),
      conj (nativeJet g (ordinaryInverse g) k 0 v) = nativeJet g (ordinaryInverse g) k 0 v := by
  intro k v
  simpa only [kappa_zero] using! (native_germs g hg hd hG k v).self_of_nhds

/-- Actual native tensor in the computed SAME origin Gram solder. -/
def tensor (g : MetricField) (k : ℕ) (D : Fin k → Index) : Tensor := fun a b c d =>
  FrameContraction.transform
    (fun i => S (MetricSolder.solder (physicalGram (g 0)) (Pi.single i (1 : ℂ))))
    (nativeJet g (ordinaryInverse g) k 0) (Sum.elim D ![a,b,c,d])

private theorem sigma_single (a : Index) : sigma (Pi.single a (1 : ℂ)) = Pi.single a.swap (1 : ℂ) := by
  funext b
  simp [sigma, Pi.single_apply, Prod.swap_eq_iff_eq_swap]

private theorem upper_conj (a b : SpinIndex) : conj (epsilonUpper a b) = epsilonUpper a b := by
  simp only [epsilonUpper, map_neg, LorentzWavePair.epsilonLower_conj]

private theorem record_average_conj {k : ℕ} (A : HighestSpinor.Array k) :
    record (average (fun u v => conj (A u v))) = fun q => conj (record (average A) q) := by
  funext q
  simp only [record, average, map_mul, map_inv₀, map_natCast, map_sum]

/-- Both ORIGINAL -1/4 readouts and separate factorial averages. Minus
derivative pairs are (v_i,u_i),not (u_i,v_i);the old record convention is
kept. No native/curvature/frame/normalization identity is an input. -/
theorem minus_records_conj (g : MetricField)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (0 : Point)) (hd : (g 0).det ≠ 0)
    (hG : ∀ᶠ x in 𝓝 (0 : Point), ∀ a b, conj (g (kappa x) a b) = g x a b)
    (hD : Admissible (physicalGram (g 0))) :
    ∀ k : ℕ,
    let AP : HighestSpinor.Array k := fun u v => readPlus (tensor g k (fun i => (u (.inl i),v i)))
      (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))
    let AM : HighestSpinor.Array k := fun u v => readMinus (tensor g k (fun i => (v i,u (.inl i))))
      (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))
    record (average AM) = fun q => conj (record (average AP) q) := by
  have hA0 (a b : Index) : conj (g 0 a b) = g 0 a b := by
    simpa only [kappa_zero] using! hG.self_of_nhds a b
  have hFrame (a m : Index) :
      conj (S (MetricSolder.solder (physicalGram (g 0)) (Pi.single a (1 : ℂ))) m) =
      S (MetricSolder.solder (physicalGram (g 0)) (Pi.single a.swap (1 : ℂ))) m := by
    simpa only [kappa, sigma_single] using!
      congrFun (gaussian_solder_intertwines (g 0) hA0 hD (Pi.single a (1 : ℂ))) m
  have hN := actual_native_conj_at_zero g hg hd hG
  have hTransform (k : ℕ) (v : CoordinateCovariantJets.Slots k → Index) :
      conj (FrameContraction.transform
        (fun i => S (MetricSolder.solder (physicalGram (g 0)) (Pi.single i (1 : ℂ))))
        (nativeJet g (ordinaryInverse g) k 0) v) =
      FrameContraction.transform
        (fun i => S (MetricSolder.solder (physicalGram (g 0)) (Pi.single i (1 : ℂ))))
        (nativeJet g (ordinaryInverse g) k 0) (fun j => (v j).swap) := by
    simp only [FrameContraction.transform, map_sum, map_mul, map_prod, hFrame, hN]
  have hT (k : ℕ) (D : Fin k → Index) (a b c d : Index) :
      conj (tensor g k D a b c d) =
      tensor g k (fun i => (D i).swap) a.swap b.swap c.swap d.swap := by
    have hslots : (fun j : CoordinateCovariantJets.Slots k => ((Sum.elim D ![a,b,c,d]) j).swap) =
        Sum.elim (fun i => (D i).swap) ![a.swap,b.swap,c.swap,d.swap] := by
      funext j
      cases j with
      | inl i => rfl
      | inr i => fin_cases i <;> rfl
    simpa only [tensor, hslots] using! hTransform k (Sum.elim D ![a,b,c,d])
  intro k
  let AP : HighestSpinor.Array k := fun u v => readPlus (tensor g k (fun i => (u (.inl i),v i)))
    (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))
  have hAM : (fun (u : HighestSpinor.Slots k → SpinIndex) (v : Fin k → SpinIndex) =>
      readMinus (tensor g k (fun i => (v i,u (.inl i))))
        (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))) = fun u v => conj (AP u v) := by
    funext u v
    have hc : conj (-(1/4 : ℂ)) = -(1/4 : ℂ) := by
      simp only [map_neg, map_div₀, map_one, map_ofNat]
    simp only [AP, readMinus, readPlus, map_mul, hc, map_sum, upper_conj, hT, Prod.swap]
  change record (average (fun u v =>
      readMinus (tensor g k (fun i => (v i,u (.inl i))))
        (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3)))) =
    fun q => conj (record (average AP) q)
  rw [hAM]
  exact record_average_conj AP

private theorem matrix_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix Index Index ℂ} {x : E} (hM : AnalyticAt ℂ M x) (a b : Index) :
    AnalyticAt ℂ (fun y => M y a b) x := by
  let L : Matrix Index Index ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj b : (Index → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj a : Matrix Index Index ℂ →L[ℂ] (Index → ℂ))
  have h : AnalyticAt ℂ (fun y => L (M y)) x := by
    simpa only [Function.comp_apply] using! (L.analyticAt (M x)).comp (f := M) hM
  exact h

private theorem det_of_right_inverse (A B : Matrix Index Index ℂ) (h : A * B = 1) : A.det ≠ 0 := by
  have he : A.det * B.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det h
  intro hz
  rw [hz, zero_mul] at he
  exact zero_ne_one he

/-- Exact conditional same-family attachment. Actual metric reflection
at fixed p must be supplied later from nonlinear family reality on REAL
parameters. No independent derivative/native/readout reality premise. -/
theorem same_selected_minus_of_metric_reflection (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ r ∧
      ∀ p ∈ Metric.ball (0 : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) rho,
      (∀ᶠ x in 𝓝 (0 : Point), ∀ a b,
        conj ((-(metricFamily N VG p)) (kappa x) a b) = (-(metricFamily N VG p)) x a b) →
      ∀ (k : Fin (N + 1)) q,
        ActualGaussianSelectedMovingReadouts.minusRecords N VG p k q =
          conj (ActualGaussianSelectedMovingReadouts.plusRecords N VG p k q) := by
  let P := Parameter (ActualFiniteWaveConstraintData.parameterCount N)
  obtain ⟨rho, hrho, hrhor, hFrame⟩ :=
    same_selected_origin_lorentz_of_kappa N rB VC r VG hr hContract
  obtain ⟨hInput, _⟩ := ActualGaussianSelectedMetricVariation.same_selected_metric_inverse_variation
    N rB VC r VG hr hContract (0 : ActualFiniteWaveConstraintData.FiniteParameters N)
  refine ⟨rho, hrho, hrhor, ?_⟩
  intro p hp hReflect
  obtain ⟨hD, _hSym, _hConditional⟩ := hFrame p hp
  have hpR : p ∈ Metric.ball (0 : P) r := lt_of_lt_of_le hp hrhor
  have hpN : ‖p‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hpR
  have hpBall : (p,(0 : Point)) ∈ Metric.ball (0 : CoefficientBase P) r := by
    rw [Metric.mem_ball, dist_zero_right]
    change max ‖p‖ ‖(0 : Point)‖ < r
    simpa only [norm_zero, max_eq_left (norm_nonneg p)] using hpN
  have hb := hInput (p,0) hpBall
  have hJoint : AnalyticAt ℂ (fun z : CoefficientBase P => metricFamily N VG z.1 z.2) (p,0) := by
    simpa only [metricFamily] using! hb.2.2.1
  have hFixed : AnalyticAt ℂ (metricFamily N VG p) (0 : Point) := by
    simpa only [Function.comp_apply] using!
      hJoint.comp (f := fun x : Point => (p,x)) (analyticAt_const.prod analyticAt_id)
  let g : MetricField := -(metricFamily N VG p)
  have hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (0 : Point) := by
    intro a b
    simpa only [g, Pi.neg_apply, Matrix.neg_apply] using! (matrix_entry hFixed a b).neg
  have hprod : metricFamily N VG p 0 * GaussianCoordinateResidual.inverse
      (ActualGaussianHolonomicity.recoveredGamma
        (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG) p) 0 = 1 := by
    simpa only [metricFamily] using! hb.2.2.2.2.1
  have hnprod : g 0 * (-GaussianCoordinateResidual.inverse
      (ActualGaussianHolonomicity.recoveredGamma
        (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG) p) 0) = 1 := by
    simpa only [g, Pi.neg_apply, neg_mul_neg] using! hprod
  have hd : (g 0).det ≠ 0 := det_of_right_inverse _ _ hnprod
  have h := minus_records_conj g hg hd hReflect hD
  have hTensor (k : ℕ) (D : Fin k → Index) :
      tensor g k D = ActualGaussianSelectedMovingReadouts.tensor N VG p k D := rfl
  intro k q
  simpa only [ActualGaussianSelectedMovingReadouts.minusRecords,
    ActualGaussianSelectedMovingReadouts.plusRecords, ActualGaussianSelectedMovingReadouts.minusArray,
    ActualGaussianSelectedMovingReadouts.plusArray, hTensor] using! congrFun (h k.val) q

end ProjectiveTwistorEinsteinGerms.ActualNativeConjugateReadouts

namespace ProjectiveTwistorEinsteinGerms.ActualSelectedGaussianRealSlice

open FixedTangent PlaneWaves LorentzWavePair ComplexConjugate CoordinateFields CKConstraintNormal
open GaussianCoordinateResidual ActualConstraintJets ActualGaussianFiniteCKAdapter
open ActualGaussianSelectedNativeJetVariation ActualGaussianSelectedMovingFrameVariation
open ActualGaussianSelectedOriginSpinMark ActualSelectedSeedReflection
open ActualSelectedGaussianReflection MetricSolderLorentzReality
open MetricFrameOperations IndefiniteMetricFrame
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- The original real amplitude coordinates and REAL auxiliary Lambda. -/
def realParameter (N : Nat) (u : SelectedLorentzPrefix.Parameters N × ℝ) :
    Parameter (ActualFiniteWaveConstraintData.parameterCount N) :=
  (ActualFiniteWaveConstraintData.realCoordinates N u.1, (u.2 : ℂ))

private theorem real_parameter_norm (N : Nat) (u : SelectedLorentzPrefix.Parameters N × ℝ) :
    ‖realParameter N u‖ = ‖u‖ := by
  change max ‖ActualFiniteWaveConstraintData.realCoordinates N u.1‖ ‖(u.2 : ℂ)‖ =
    max ‖u.1‖ ‖u.2‖
  rw [ActualFiniteWaveConstraintData.realCoordinates_norm, Complex.norm_real]

private theorem real_parameter_fixed (N : Nat) (u : SelectedLorentzPrefix.Parameters N × ℝ) :
    (coordinateConjugate (realParameter N u).1, conj (realParameter N u).2) = realParameter N u := by
  apply Prod.ext
  · funext j
    change conj ((u.1 (ActualFiniteWaveConstraintData.modeEquiv N j) : ℝ) : ℂ) =
      ((u.1 (ActualFiniteWaveConstraintData.modeEquiv N j) : ℝ) : ℂ)
    exact Complex.conj_ofReal _
  · exact Complex.conj_ofReal _

private theorem parameter_ball (N : Nat) (u : SelectedLorentzPrefix.Parameters N × ℝ) {s : ℝ}
    (hu : u ∈ Metric.ball 0 s) : realParameter N u ∈ Metric.ball 0 s := by
  simpa only [Metric.mem_ball, dist_zero_right, real_parameter_norm] using hu

private theorem joint_zero_ball {q : Nat} (p : Parameter q) {s : ℝ}
    (hp : p ∈ Metric.ball 0 s) : (p, (0 : Point)) ∈ Metric.ball (0 : CoefficientBase (Parameter q)) s := by
  have hn : ‖p‖ < s := by simpa only [Metric.mem_ball, dist_zero_right] using hp
  rw [Metric.mem_ball, dist_zero_right]
  change max ‖p‖ ‖(0 : Point)‖ < s
  simpa only [norm_zero, max_eq_left (norm_nonneg p)] using hn

private theorem fixed_parameter_ball {q : Nat} (p : Parameter q) {s : ℝ}
    (hp : p ∈ Metric.ball 0 s) :
    ∀ᶠ x : Point in 𝓝 0, (p, x) ∈ Metric.ball (0 : CoefficientBase (Parameter q)) s := by
  have hAt : AnalyticAt ℂ (fun x : Point => (p, x)) (0 : Point) :=
    analyticAt_const.prod analyticAt_id
  exact hAt.continuousAt.tendsto.eventually
    (Metric.isOpen_ball.mem_nhds (joint_zero_ball p hp))

private theorem matrix_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix Index Index ℂ} {x : E} (hM : AnalyticAt ℂ M x) (a b : Index) :
    AnalyticAt ℂ (fun y => M y a b) x := by
  let L : Matrix Index Index ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj b : (Index → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj a : Matrix Index Index ℂ →L[ℂ] (Index → ℂ))
  have h : AnalyticAt ℂ (fun y => L (M y)) x := by
    simpa only [Function.comp_apply] using! (L.analyticAt (M x)).comp (f := M) hM
  exact h

private theorem det_of_right_inverse (A B : Matrix Index Index ℂ) (h : A * B = 1) : A.det ≠ 0 := by
  have he : A.det * B.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det h
  intro hz
  rw [hz, zero_mul] at he
  exact zero_ne_one he

private theorem block_symmetric (G : CKConstraintNormal.SpatialMatrix)
    (hG : ∀ i j, G i j = G j i) : ∀ a b : Fin 4, blockMetric G a b = blockMetric G b a := by
  intro a b
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b <;> rfl
  · refine Fin.cases ?_ (fun j => ?_) b
    · rfl
    · exact hG i j

private theorem metric_symmetric_of_rows (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (v : CoefficientBase (Parameter (ActualFiniteWaveConstraintData.parameterCount N)))
    (hRows : ActualGaussianSymmetricRHS.SymmetricRows
      (actualFamily (ActualFiniteWaveConstraintData.parameterCount N) 0 VG v)) :
    ∀ a b, (-(metricFamily N VG v.1)) v.2 a b = (-(metricFamily N VG v.1)) v.2 b a := by
  intro a b
  change -(blockMetric _ (chartIndex.symm a) (chartIndex.symm b)) =
    -(blockMetric _ (chartIndex.symm b) (chartIndex.symm a))
  apply congrArg Neg.neg
  exact block_symmetric _ (fun i j => hRows (.inl (0 : Fin 2)) i j) _ _

/-- A derived positive original-REAL-Pi parameter ball. The hypotheses of
the metric/solder/native reality APIs are supplied internally from the same
Contract. Full-spin labels and their nontrivial center are retained.
Auxiliary Lambda is real here; no Einstein or physical-Lambda assertion. -/
theorem same_selected_real_metric_and_readouts (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ r ∧
      ∀ u : SelectedLorentzPrefix.Parameters N × ℝ, u ∈ Metric.ball 0 rho →
      let p := realParameter N u
      let g : MetricField := -(metricFamily N VG p)
      (∀ a b, AnalyticAt ℂ (fun x => g x a b) (0 : Point)) ∧
      (g 0).det ≠ 0 ∧
      (∀ᶠ x : Point in 𝓝 0, ∀ a b, g x a b = g x b a) ∧
      (∀ᶠ x : Point in 𝓝 0, ∀ a b, conj (g (kappa x) a b) = g x a b) ∧
      ∃ hD : Admissible (originGram N VG p),
      ∃ hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a,
      ∃ hReal : sigmaMatrix (originGram N VG p) = originGram N VG p,
        (∀ x : Point, kappa (movingSolder N VG p x) = movingSolder N VG p (sigma x)) ∧
        (∀ j l : Fin 4, RealMetricFrame.realPair (originGram N VG p)
          (RealMetricFrame.realBasis (originGram N VG p) hD hSym hReal j)
          (RealMetricFrame.realBasis (originGram N VG p) hD hSym hReal l) =
          if j = l then (if j = 0 then 1 else -1) else 0) ∧
        (∀ label : FullSpinGroup.Spin, (markedFrame N VG p hD hSym label).1 = label) ∧
        (∀ (label : FullSpinGroup.Spin) (t : FullSpinSolder.TensorSpace),
          (markedFrame N VG p hD hSym label).2 t = spinSolder N VG p label t) ∧
        (∀ (label : FullSpinGroup.Spin) (t s : FullSpinSolder.TensorSpace),
          pair (g 0) ((markedFrame N VG p hD hSym label).2 t)
            ((markedFrame N VG p hD hSym label).2 s) =
              pair FixedTangent.metric (FullSpinSolder.tensorEquiv t) (FullSpinSolder.tensorEquiv s)) ∧
        (markedFrame N VG p hD hSym FullSpinGroup.central).2 =
          (markedFrame N VG p hD hSym 1).2 ∧
        markedFrame N VG p hD hSym FullSpinGroup.central ≠ markedFrame N VG p hD hSym 1 ∧
        ∀ (k : Fin (N + 1)) q, ActualGaussianSelectedMovingReadouts.minusRecords N VG p k q =
          conj (ActualGaussianSelectedMovingReadouts.plusRecords N VG p k q) := by
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let P := Parameter q
  have hJoint := same_selected_gaussian_reflection N rB VC r VG hr hContract
  have hMetric : ∀ᶠ v : CoefficientBase P in 𝓝 0, ∀ a b,
      metricFamily N VG (coordinateConjugate v.1.1, conj v.1.2) (coordinateConjugate v.2) a b =
        conj (metricFamily N VG v.1 v.2 a b) := by
    filter_upwards [hJoint] with v hv
    exact hv.2.2
  obtain ⟨delta, hDelta, hDeltaBall⟩ := Metric.mem_nhds_iff.mp hMetric
  obtain ⟨_hFlatGram, _hFlatSpin, rMark, hRMark, _hMarkR, hMark⟩ :=
    same_selected_origin_full_spin_mark N rB VC r VG hr hContract
  obtain ⟨rGraph, hRGraph, _hGraphR, hGraph⟩ :=
    ActualNativeConjugateReadouts.same_selected_minus_of_metric_reflection N rB VC r VG hr hContract
  obtain ⟨hInput, _hVariation⟩ :=
    ActualGaussianSelectedMetricVariation.same_selected_metric_inverse_variation
      N rB VC r VG hr hContract (0 : ActualFiniteWaveConstraintData.FiniteParameters N)
  let rho := min r (min delta (min rMark rGraph))
  have hRho : 0 < rho := lt_min hr (lt_min hDelta (lt_min hRMark hRGraph))
  refine ⟨rho, hRho, min_le_left _ _, ?_⟩
  intro u hu
  let p := realParameter N u
  let g : MetricField := -(metricFamily N VG p)
  have hp : p ∈ Metric.ball (0 : P) rho := parameter_ball N u hu
  have hpR : p ∈ Metric.ball (0 : P) r := Metric.ball_subset_ball (min_le_left _ _) hp
  have hpDelta : p ∈ Metric.ball (0 : P) delta :=
    Metric.ball_subset_ball ((min_le_right r _).trans (min_le_left delta _)) hp
  have hpMark : p ∈ Metric.ball (0 : P) rMark :=
    Metric.ball_subset_ball ((min_le_right r _).trans ((min_le_right delta _).trans (min_le_left rMark rGraph))) hp
  have hpGraph : p ∈ Metric.ball (0 : P) rGraph :=
    Metric.ball_subset_ball ((min_le_right r _).trans ((min_le_right delta _).trans (min_le_right rMark rGraph))) hp
  have hpFixed : (coordinateConjugate p.1, conj p.2) = p := real_parameter_fixed N u
  have hReflect : ∀ᶠ x : Point in 𝓝 0, ∀ a b, conj (g (kappa x) a b) = g x a b := by
    filter_upwards [fixed_parameter_ball p hpDelta] with x hx
    intro a b
    have hAt : metricFamily N VG (coordinateConjugate p.1, conj p.2) (coordinateConjugate x) a b =
        conj (metricFamily N VG p x a b) := hDeltaBall hx a b
    rw [hpFixed] at hAt
    change conj (-(metricFamily N VG p (coordinateConjugate x) a b)) = -(metricFamily N VG p x a b)
    rw [hAt]
    simp only [map_neg, starRingEnd_self_apply]
  have hSymGerm : ∀ᶠ x : Point in 𝓝 0, ∀ a b, g x a b = g x b a := by
    filter_upwards [fixed_parameter_ball p hpR] with x hx
    exact metric_symmetric_of_rows N VG (p, x) (hContract.2.2.2.2.2.1 (p, x) hx)
  have hb := hInput (p, 0) (joint_zero_ball p hpR)
  have hJointAn : AnalyticAt ℂ (fun v : CoefficientBase P => metricFamily N VG v.1 v.2) (p, 0) := by
    simpa only [metricFamily] using! hb.2.2.1
  have hFixedAn : AnalyticAt ℂ (metricFamily N VG p) (0 : Point) := by
    simpa only [Function.comp_apply] using!
      hJointAn.comp (f := fun x : Point => (p, x)) (analyticAt_const.prod analyticAt_id)
  have hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (0 : Point) := by
    intro a b
    simpa only [g, Pi.neg_apply, Matrix.neg_apply] using! (matrix_entry hFixedAn a b).neg
  have hProduct : metricFamily N VG p 0 * GaussianCoordinateResidual.inverse
      (ActualGaussianHolonomicity.recoveredGamma (actualFamily q 0 VG) p) 0 = 1 := by
    simpa only [metricFamily] using! hb.2.2.2.2.1
  have hNegativeProduct : g 0 * (-GaussianCoordinateResidual.inverse
      (ActualGaussianHolonomicity.recoveredGamma (actualFamily q 0 VG) p) 0) = 1 := by
    simpa only [g, Pi.neg_apply, neg_mul_neg] using! hProduct
  have hd : (g 0).det ≠ 0 := det_of_right_inverse _ _ hNegativeProduct
  obtain ⟨hD, hSym, hLabel, hSolder, _hPure, hPair, _hAn, _hFiber, hCenterEq, hCenterNe⟩ := hMark p hpMark
  have hk0 : kappa (0 : Point) = 0 := by
    funext a
    exact map_zero (starRingEnd ℂ)
  have hRealMetric (a b : Index) : conj (g 0 a b) = g 0 a b := by
    simpa only [hk0] using! hReflect.self_of_nhds a b
  have hReal : sigmaMatrix (originGram N VG p) = originGram N VG p :=
    physicalGram_sigma (g 0) hRealMetric
  have hIntertwine (x : Point) : kappa (movingSolder N VG p x) = movingSolder N VG p (sigma x) := by
    change kappa (ActualTTGaussianFrameEquiv.S (MetricSolder.solder (physicalGram (g 0)) x)) =
      ActualTTGaussianFrameEquiv.S (MetricSolder.solder (physicalGram (g 0)) (sigma x))
    exact gaussian_solder_intertwines (g 0) hRealMetric hD x
  refine ⟨hg, hd, hSymGerm, hReflect, hD, hSym, hReal, hIntertwine, ?_, hLabel, hSolder, ?_,
    hCenterEq, hCenterNe, ?_⟩
  · exact RealMetricFrame.realBasis_gram (originGram N VG p) hD hSym hReal
  · exact hPair
  · exact hGraph p hpGraph hReflect

end ProjectiveTwistorEinsteinGerms.ActualSelectedGaussianRealSlice

namespace ProjectiveTwistorEinsteinGerms.FiniteRecordDilationWeights

open ActualGaussianFiniteCKAdapter ActualGaussianSelectedJointLambdaJacobian
open ActualGaussianSelectedJointLambdaInverse
open scoped Topology Matrix.Norms.Elementwise
open Filter

/-- Inverse native order k+2 weight, as the ACTUAL complex scalar.
The space and norm are the existing dependent Records space. -/
def inverseRecords (N : Nat) (s : ℝ) (U : SelectedWaveReadouts.Records N) :
    SelectedWaveReadouts.Records N := fun k => ((s : ℂ) ^ (k.val + 2))⁻¹ • U k

/-- The last coordinate is REAL auxiliary Lambda, with inverse weight2. -/
def inverseTarget (N : Nat) (s : ℝ) (T : SelectedWaveReadouts.Records N × ℝ) :
    SelectedWaveReadouts.Records N × ℝ :=
  (inverseRecords N s T.1, (s ^ 2)⁻¹ * T.2)

private theorem coefficient_norm_le (s : ℝ) (hs : 1 ≤ s) (k : ℕ) :
    ‖((s : ℂ) ^ (k + 2))⁻¹‖ ≤ (s ^ 2)⁻¹ := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  rw [norm_inv, norm_pow, Complex.norm_of_nonneg hs0.le]
  have hp : s ^ 2 ≤ s ^ (k + 2) := pow_right_mono₀ hs (by omega)
  simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hs0 2) hp

private theorem finite_pi_weights_norm_le {I : Type*} [Fintype I] {V : I → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℂ (V i)]
    (s : ℝ) (hs : 1 ≤ s) (w : I → ℕ) (U : ∀ i, V i) :
    ‖fun i => ((s : ℂ) ^ (w i + 2))⁻¹ • U i‖ ≤ (s ^ 2)⁻¹ * ‖U‖ := by
  have hc : 0 ≤ (s ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg s)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg U))).mpr
  intro k
  change ‖((s : ℂ) ^ (w k + 2))⁻¹ • U k‖ ≤ (s ^ 2)⁻¹ * ‖U‖
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_right (coefficient_norm_le s hs (w k)) (norm_nonneg (U k))).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm U k) hc)

private theorem records_norm_le (N : Nat) (s : ℝ) (hs : 1 ≤ s)
    (U : SelectedWaveReadouts.Records N) :
    ‖inverseRecords N s U‖ ≤ (s ^ 2)⁻¹ * ‖U‖ :=
  finite_pi_weights_norm_le s hs (fun k : Fin (N + 1) => k.val) U

/-- Uniform over the FINITE prefix, in its ORIGINAL Pi/product norm.
No positivity/nonemptiness assumption on the number of record blocks. -/
theorem inverse_weights_norm (N : Nat) (s : ℝ) (hs : 1 ≤ s)
    (T : SelectedWaveReadouts.Records N × ℝ) :
    ‖inverseRecords N s T.1‖ ≤ (s ^ 2)⁻¹ * ‖T.1‖ ∧
    ‖inverseTarget N s T‖ ≤ (s ^ 2)⁻¹ * ‖T‖ := by
  have hc : 0 ≤ (s ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg s)
  refine ⟨records_norm_le N s hs T.1, ?_⟩
  change max ‖inverseRecords N s T.1‖ ‖(s ^ 2)⁻¹ * T.2‖ ≤
    (s ^ 2)⁻¹ * max ‖T.1‖ ‖T.2‖
  rw [norm_mul, Real.norm_of_nonneg hc]
  exact max_le
    ((records_norm_le N s hs T.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hc))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hc)

/-- An explicit positive REAL dilation enters ANY original target
neighborhood. The proof uses s=norm(T)/epsilon+2, not a limit import. -/
theorem exists_inverse_weighted_in_neighborhood (N : Nat)
    (T : SelectedWaveReadouts.Records N × ℝ)
    {A : Set (SelectedWaveReadouts.Records N × ℝ)} (hA : A ∈ 𝓝 0) :
    ∃ s : ℝ, 1 < s ∧ inverseTarget N s T ∈ A := by
  rcases Metric.mem_nhds_iff.mp hA with ⟨epsilon, hepsilon, hball⟩
  let a : ℝ := ‖T‖ / epsilon
  let s : ℝ := a + 2
  have ha : 0 ≤ a := div_nonneg (norm_nonneg T) hepsilon.le
  have hs : 1 < s := by change 1 < a + 2; linarith
  have hpower : ‖T‖ / epsilon < s ^ 2 := by
    change a < (a + 2) ^ 2
    nlinarith [sq_nonneg a]
  have hlarge : ‖T‖ < s ^ 2 * epsilon := (div_lt_iff₀ hepsilon).mp hpower
  have hs2 : 0 < s ^ 2 := pow_pos (lt_trans zero_lt_one hs) 2
  have hsmall : (s ^ 2)⁻¹ * ‖T‖ < epsilon := by
    have h : ‖T‖ / s ^ 2 < epsilon :=
      (div_lt_iff₀ hs2).mpr (by simpa only [mul_comm] using hlarge)
    simpa only [div_eq_mul_inv, mul_comm] using h
  refine ⟨s, hs, hball ?_⟩
  simpa only [Metric.mem_ball, dist_zero_right] using
    ((inverse_weights_norm N s hs.le T).2.trans_lt hsmall)

/-- The forward weights exactly cancel the inverse weights. Complex
record multiplication is not confused with the real Lambda coordinate. -/
theorem restore_weights (N : Nat) (s : ℝ) (hs : 0 < s)
    (T : SelectedWaveReadouts.Records N × ℝ) :
    (fun k : Fin (N + 1) => (s : ℂ) ^ (k.val + 2) • inverseRecords N s T.1 k) = T.1 ∧
    s ^ 2 * (inverseTarget N s T).2 = T.2 := by
  have hsR : s ≠ 0 := ne_of_gt hs
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hsR
  constructor
  · funext k
    change (s : ℂ) ^ (k.val + 2) • (((s : ℂ) ^ (k.val + 2))⁻¹ • T.1 k) = T.1 k
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hsC), one_smul]
  · change s ^ 2 * ((s ^ 2)⁻¹ * T.2) = T.2
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hsR), one_mul]

/-- Select the SAME actual G inverse once. For every requested positive
original parameter radius delta,one positive REAL dilation puts the
weighted target in this actual target,and its inverse lies in both balls.
The weighted output is restored algebraically;identifying it with actual
dilated-metric readouts and physical Lambda remains the next caller. -/
theorem exists_same_selected_inverse_weighted_target (N : Nat) (rB : ℝ)
    (VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
      (ActualFiniteWaveConstraintData.parameterCount N) → ℂ) (r : ℝ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (hr : 0 < r)
    (hContract : ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG) :
    ∃ e : OpenPartialHomeomorph (SelectedLorentzPrefix.Parameters N × ℝ)
        (SelectedWaveReadouts.Records N × ℝ),
      (e : (SelectedLorentzPrefix.Parameters N × ℝ) → (SelectedWaveReadouts.Records N × ℝ)) =
        jointReadoutWithLambda N VG ∧
      (0 : SelectedLorentzPrefix.Parameters N × ℝ) ∈ e.source ∧
      (0 : SelectedWaveReadouts.Records N × ℝ) ∈ e.target ∧ e.symm 0 = 0 ∧
      ∀ (T : SelectedWaveReadouts.Records N × ℝ) (delta : ℝ), 0 < delta → ∃ s : ℝ, 1 < s ∧
      let y := inverseTarget N s T
      y ∈ e.target ∧ e.symm y ∈ e.source ∧
      e.symm y ∈ Metric.ball (0 : SelectedLorentzPrefix.Parameters N × ℝ) r ∧
      e.symm y ∈ Metric.ball (0 : SelectedLorentzPrefix.Parameters N × ℝ) delta ∧
      AnalyticAt ℝ (e.symm : (SelectedWaveReadouts.Records N × ℝ) →
        (SelectedLorentzPrefix.Parameters N × ℝ)) y ∧
      jointReadoutWithLambda N VG (e.symm y) = y ∧
      (∀ k : Fin (N + 1), (s : ℂ) ^ (k.val + 2) •
        (jointReadoutWithLambda N VG (e.symm y)).1 k = T.1 k) ∧
      s ^ 2 * (jointReadoutWithLambda N VG (e.symm y)).2 = T.2 := by
  let E := SelectedLorentzPrefix.Parameters N × ℝ
  let F := SelectedWaveReadouts.Records N × ℝ
  obtain ⟨e, hForward, hSource0, hTarget0, hInv0, _hLeft, hRight, _hInvAn0, hNear⟩ :=
    exists_same_selected_joint_analytic_inverse N rB VC r VG hr hContract
  refine ⟨e, hForward, hSource0, hTarget0, hInv0, ?_⟩
  intro T delta hdelta
  have hSmall : ∀ᶠ y in 𝓝 (0 : F), e.symm y ∈ Metric.ball (0 : E) delta := by
    have hmem : e.symm (0 : F) ∈ Metric.ball (0 : E) delta := by
      simpa only [hInv0] using Metric.mem_ball_self hdelta
    exact (e.continuousAt_symm hTarget0).eventually (Metric.isOpen_ball.mem_nhds hmem)
  let A : Set F := {y | y ∈ e.target ∧ AnalyticAt ℝ (e.symm : F → E) y ∧
    e.symm y ∈ Metric.ball (0 : E) r ∧ e.symm y ∈ Metric.ball (0 : E) delta}
  have hA : A ∈ 𝓝 (0 : F) := by
    filter_upwards [e.open_target.mem_nhds hTarget0, hNear, hSmall] with y hy hn hd
    exact ⟨hy, hn.1, hn.2, hd⟩
  obtain ⟨s, hs, hy⟩ := exists_inverse_weighted_in_neighborhood N T (A := A) hA
  change inverseTarget N s T ∈ e.target ∧
    AnalyticAt ℝ (e.symm : F → E) (inverseTarget N s T) ∧
    e.symm (inverseTarget N s T) ∈ Metric.ball (0 : E) r ∧
    e.symm (inverseTarget N s T) ∈ Metric.ball (0 : E) delta at hy
  obtain ⟨hyTarget, hyAn, hyBall, hySmall⟩ := hy
  have hG := hRight (inverseTarget N s T) hyTarget
  have hRestore := restore_weights N s (lt_trans zero_lt_one hs) T
  refine ⟨s, hs, hyTarget, e.symm.map_source hyTarget, hyBall, hySmall, hyAn, hG, ?_, ?_⟩
  · intro k
    rw [hG]
    exact congrFun hRestore.1 k
  · rw [hG]
    exact hRestore.2

end ProjectiveTwistorEinsteinGerms.FiniteRecordDilationWeights

namespace ProjectiveTwistorEinsteinGerms.ActualGaussianComplexFiniteSupport

open FixedTangent PlaneWaves CoordinateFields CoordinateCovariantJets OrderZeroCurvature
open GaussianCoordinateResidual ActualConstraintJets ActualGaussianFiniteCKAdapter
open ActualGaussianFirstOrderSystem ActualGaussianHolonomicity ActualGaussianSymmetricRHS
open ActualGaussianSelectedNativeJetVariation ActualGaussianSelectedMovingFrameVariation
open ActualGaussianSelectedOriginSpinMark ActualGaussianSelectedJointLambdaJacobian
open CoordinateMetricNegation CoordinateMetricDilationFirstBridge CoordinateMetricDilationCurvature
open MetricFrameOperations IndefiniteMetricFrame ActualTTGaussianFrameEquiv HighestSpinor
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private theorem matrix_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : E → Matrix Index Index ℂ} {x : E} (hM : AnalyticAt ℂ M x) (a b : Index) :
    AnalyticAt ℂ (fun y => M y a b) x := by
  let L : Matrix Index Index ℂ →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj b : (Index → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj a : Matrix Index Index ℂ →L[ℂ] (Index → ℂ))
  have h : AnalyticAt ℂ (fun y => L (M y)) x := by
    simpa only [Function.comp_apply] using! (L.analyticAt (M x)).comp (f := M) hM
  exact h

private theorem det_of_right_inverse (A B : Matrix Index Index ℂ) (h : A * B = 1) :
    A.det ≠ 0 := by
  have hd : A.det * B.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det h
  intro hz
  rw [hz, zero_mul] at hd
  exact zero_ne_one hd

private theorem coord_congr {f F : Point → ℂ} {x : Point}
    (h : f =ᶠ[𝓝 x] F) (a : Index) : coordPartial a f x = coordPartial a F x := by
  have ht : Tendsto (shift x a) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [CoordinateFields.shift_zero] using
      ((CoordinateFields.continuous_shift x a).continuousAt (x := (0 : ℂ))).tendsto
  exact (h.comp_tendsto ht).deriv_eq

/-- Inverse VALUE equality is insufficient:actual Gamma derivatives are
transported from a Point neighborhood before raised R and Ricci. -/
private theorem ricci_inverse_germ (g i1 i2 : MetricField) (x : Point)
    (hi : i1 =ᶠ[𝓝 x] i2) (a b : Index) :
    WaveMetricGeometry.ricci g i1 x a b = WaveMetricGeometry.ricci g i2 x a b := by
  have hC (c d m : Index) : (fun y => connection g i1 y c d m) =ᶠ[𝓝 x]
      (fun y => connection g i2 y c d m) :=
    hi.mono (fun y hy => by simp only [connection, hy])
  have hCV (c d m : Index) : connection g i1 x c d m = connection g i2 x c d m :=
    (hC c d m).self_of_nhds
  have hR (c d e m : Index) : raisedCurvature g i1 x c d e m = raisedCurvature g i2 x c d e m := by
    unfold raisedCurvature
    rw [coord_congr (hC d e m) c, coord_congr (hC c e m) d]
    simp only [hCV]
  have hLC (c d e f : Index) : curvature g i1 x c d e f = curvature g i2 x c d e f := by
    unfold curvature
    simp only [hR]
  unfold WaveMetricGeometry.ricci
  simp only [hLC, hi.self_of_nhds]

private theorem gaussian_metric_symmetric (gamma : SpatialField) (x : Point)
    (hgamma : ∀ i j, gamma x i j = gamma x j i) (a b : Index) :
    GaussianCoordinateResidual.metric gamma x a b = GaussianCoordinateResidual.metric gamma x b a := by
  obtain ⟨i, rfl⟩ := chartIndex.surjective a
  obtain ⟨j, rfl⟩ := chartIndex.surjective b
  simp only [GaussianCoordinateResidual.metric, Equiv.symm_apply_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  · refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · exact hgamma i j

/-- Original real/complex product norm equality,not an identification of
the real amplitude space with the larger complex parameter space. -/
private theorem parameter_embedding_norm (N : Nat) (u : SelectedLorentzPrefix.Parameters N × ℝ) :
    ‖((ActualFiniteWaveConstraintData.realCoordinates N u.1, (u.2 : ℂ)) :
      Parameter (ActualFiniteWaveConstraintData.parameterCount N))‖ = ‖u‖ := by
  simp only [Prod.norm_def, ActualFiniteWaveConstraintData.realCoordinates_norm, Complex.norm_real]

/-- One selected complex family supports EVERY finite plus target and
requested real Einstein constant after negation and positive real dilation.
All source conditions are supplied internally. Minus=conj(target),reality,
signature,given marking/normal chart and A.1 are NOT conclusions here. -/
theorem exists_complex_finite_support (N : Nat) :
    ∃ rB : ℝ, 0 < rB ∧
    ∃ VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
        (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
    ∃ r : ℝ, 0 < r ∧ r ≤ rB ∧
    ∃ VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
      ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG ∧
      ∃ rho : ℝ, 0 < rho ∧ rho ≤ r ∧
      ∀ (delta : ℝ), 0 < delta → ∀ (U : SelectedWaveReadouts.Records N) (Lambda : ℝ),
      ∃ s : ℝ, 1 < s ∧ ∃ u : SelectedLorentzPrefix.Parameters N × ℝ,
      let p : Parameter (ActualFiniteWaveConstraintData.parameterCount N) :=
        (ActualFiniteWaveConstraintData.realCoordinates N u.1, (u.2 : ℂ))
      let g := metricDilation (s : ℂ) (-(metricFamily N VG p))
      ∃ epsilon : ℝ, 0 < epsilon ∧ u ∈ Metric.ball 0 rho ∧ p ∈ Metric.ball 0 rho ∧
      u ∈ Metric.ball 0 delta ∧ p ∈ Metric.ball 0 delta ∧
      (∀ x ∈ Metric.ball (0 : Point) epsilon,
        (∀ a b, AnalyticAt ℂ (fun y => g y a b) x) ∧ (g x).det ≠ 0 ∧
        (∀ a b, g x a b = g x b a) ∧
        ∀ a b, WaveMetricGeometry.ricci g (ordinaryInverse g) x a b = (Lambda : ℂ) * g x a b) ∧
      g 0 = -(metricFamily N VG p 0) ∧
      let MG : Matrix Index Index ℂ := Matrix.of (fun a b =>
        pair (g 0) (S (Pi.single a (1 : ℂ))) (S (Pi.single b (1 : ℂ))))
      MG = originGram N VG p ∧
      (∀ v : Point, S (MetricSolder.solder MG v) = movingSolder N VG p v) ∧
      ∃ hD : Admissible (originGram N VG p),
      ∃ hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a,
      (∀ label : FullSpinGroup.Spin,
        (markedFrame N VG p hD hSym label).1 = label ∧
        (∀ t : FullSpinSolder.TensorSpace, (markedFrame N VG p hD hSym label).2 t =
          S (MetricSolder.solder MG (FullSpinGroup.vectorAction label (FullSpinSolder.tensorEquiv t)))) ∧
        ∀ t v : FullSpinSolder.TensorSpace,
          pair (g 0) ((markedFrame N VG p hD hSym label).2 t)
            ((markedFrame N VG p hD hSym label).2 v) =
          pair FixedTangent.metric (FullSpinSolder.tensorEquiv t) (FullSpinSolder.tensorEquiv v)) ∧
      ∀ k : Fin (N + 1),
      let AP : HighestSpinor.Array k.val := fun v w =>
        readPlus (ActualGaussianSelectedDilationReadouts.tensor N VG (s : ℂ) p k.val
          (fun i => (v (.inl i), w i))) (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
      record (average AP) = U k := by
  obtain ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, _hZero, _hInitial, hRest, _hWhole, _hTT⟩ :=
    ActualGaussianSelectedTTExistence.exists_same_selected_einstein_with_tt_variations N
  let q := ActualFiniteWaveConstraintData.parameterCount N
  let P := Parameter q
  let UG := actualFamily q 0 VG
  let gamma := recoveredGamma UG
  obtain ⟨hInput, _⟩ := ActualGaussianSelectedMetricVariation.same_selected_metric_inverse_variation
    N rB VC r VG hr hContract (0 : ActualFiniteWaveConstraintData.FiniteParameters N)
  have hData (p : P) (y : Point) (hy : (p,y) ∈ Metric.ball (0 : CoefficientBase P) r) :
      (∀ a b, AnalyticAt ℂ (fun x => (-(metricFamily N VG p)) x a b) y) ∧
      ((-(metricFamily N VG p)) y).det ≠ 0 ∧
      (∀ a b, (-(metricFamily N VG p)) y a b = (-(metricFamily N VG p)) y b a) ∧
      ∀ a b, WaveMetricGeometry.ricci (-(metricFamily N VG p))
        (ordinaryInverse (-(metricFamily N VG p))) y a b = (-p.2) * (-(metricFamily N VG p)) y a b := by
    have hb := hInput (p,y) hy
    have hJoint : AnalyticAt ℂ
        (fun z : CoefficientBase P => metricFamily N VG z.1 z.2) (p,y) := by
      simpa only [metricFamily] using! hb.2.2.1
    have hFixed : AnalyticAt ℂ (metricFamily N VG p) y := by
      simpa only [Function.comp_apply] using!
        hJoint.comp (f := fun x : Point => (p,x)) (analyticAt_const.prod analyticAt_id)
    have hProd : metricFamily N VG p y * GaussianCoordinateResidual.inverse (gamma p) y = 1 := by
      simpa only [metricFamily, gamma, UG] using! hb.2.2.2.2.1
    have hNegProd : (-(metricFamily N VG p y)) * (-GaussianCoordinateResidual.inverse (gamma p) y) = 1 := by
      simpa only [neg_mul_neg] using hProd
    have hEmbed : AnalyticAt ℂ (fun x : Point => (p,x)) y := analyticAt_const.prod analyticAt_id
    have hBall : ∀ᶠ x in 𝓝 y, (p,x) ∈ Metric.ball (0 : CoefficientBase P) r :=
      hEmbed.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hy)
    have hi : ordinaryInverse (metricFamily N VG p) =ᶠ[𝓝 y] GaussianCoordinateResidual.inverse (gamma p) := by
      filter_upwards [hBall] with x hx
      have hProdX : metricFamily N VG p x * GaussianCoordinateResidual.inverse (gamma p) x = 1 := by
        simpa only [metricFamily, gamma, UG] using! (hInput (p,x) hx).2.2.2.2.1
      exact Matrix.inv_eq_right_inv hProdX
    have hAux : ∀ a b, WaveMetricGeometry.ricci (metricFamily N VG p)
        (ordinaryInverse (metricFamily N VG p)) y a b = p.2 * metricFamily N VG p y a b := by
      intro a b
      calc
        _ = WaveMetricGeometry.ricci (metricFamily N VG p)
            (GaussianCoordinateResidual.inverse (gamma p)) y a b := ricci_inverse_germ _ _ _ y hi a b
        _ = _ := by
          simpa only [metricFamily, gamma, UG] using! hRest.2.2.2 (p,y) hy a b
    have hRows : SymmetricRows (UG (p,y)) := hContract.2.2.2.2.2.1 (p,y) hy
    have hGammaSym : ∀ i j, gamma p y i j = gamma p y j i := fun i j => hRows (.inl (0 : Fin 2)) i j
    refine ⟨?_, det_of_right_inverse _ _ hNegProd, ?_, (einstein_sign_iff _ p.2 y).mpr hAux⟩
    · intro a b
      simpa only [Pi.neg_apply, Matrix.neg_apply] using! (matrix_entry hFixed a b).neg
    · intro a b
      change -(metricFamily N VG p y a b) = -(metricFamily N VG p y b a)
      simpa only [metricFamily, gamma, UG] using!
        congrArg (fun z : ℂ => -z) (gaussian_metric_symmetric (gamma p) y hGammaSym a b)
  obtain ⟨rho, hrho, hrhor, hScale⟩ :=
    ActualGaussianSelectedDilationReadouts.same_selected_dilation_readouts N rB VC r VG hr hContract
  obtain ⟨e, _hForward, _hSource0, _hTarget0, _hInv0, hChoose⟩ :=
    FiniteRecordDilationWeights.exists_same_selected_inverse_weighted_target N rB VC r VG hr hContract
  refine ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, rho, hrho, hrhor, ?_⟩
  intro delta hdelta U Lambda
  obtain ⟨s, hs, _hyTarget, _huSource, _huR, huSmall, _hInvAn, _hG, hPlus, hLambda⟩ :=
    hChoose (U,-Lambda) (min rho delta) (lt_min hrho hdelta)
  let u := e.symm (FiniteRecordDilationWeights.inverseTarget N s (U,-Lambda))
  let p : P := (ActualFiniteWaveConstraintData.realCoordinates N u.1, (u.2 : ℂ))
  let g := metricDilation (s : ℂ) (-(metricFamily N VG p))
  have huBoth : u ∈ Metric.ball 0 (min rho delta) := huSmall
  have huRho : u ∈ Metric.ball 0 rho := Metric.ball_subset_ball (min_le_left rho delta) huBoth
  have huDelta : u ∈ Metric.ball 0 delta := Metric.ball_subset_ball (min_le_right rho delta) huBoth
  have huNorm : ‖u‖ < rho := by simpa only [Metric.mem_ball, dist_zero_right] using huRho
  have hpNorm : ‖p‖ < rho := by
    rw [show ‖p‖ = ‖u‖ from parameter_embedding_norm N u]
    exact huNorm
  have hpRho : p ∈ Metric.ball (0 : P) rho := by
    simpa only [Metric.mem_ball, dist_zero_right] using hpNorm
  have hpDeltaNorm : ‖p‖ < delta := by
    rw [show ‖p‖ = ‖u‖ from parameter_embedding_norm N u]
    simpa only [Metric.mem_ball, dist_zero_right] using huDelta
  have hpDelta : p ∈ Metric.ball (0 : P) delta := by
    simpa only [Metric.mem_ball, dist_zero_right] using hpDeltaNorm
  have hpR : ‖p‖ < r := hpNorm.trans_le hrhor
  have hLambdaAux : s ^ 2 * u.2 = -Lambda := by
    simpa only [jointReadoutWithLambda] using! hLambda
  have hLambdaC : (s : ℂ) ^ 2 * (-p.2) = (Lambda : ℂ) := by
    have hc : (s : ℂ) ^ 2 * (u.2 : ℂ) = -(Lambda : ℂ) := by exact_mod_cast hLambdaAux
    change (s : ℂ) ^ 2 * (-(u.2 : ℂ)) = (Lambda : ℂ)
    linear_combination -hc
  have hPlusWeights (k : Fin (N + 1)) : (s : ℂ) ^ (k.val + 2) •
      ActualGaussianSelectedMovingReadouts.plusRecords N VG p k = U k := by
    simpa only [jointReadoutWithLambda, jointRealPlusRecords] using! hPlus k
  let epsilon : ℝ := r / (s + 1)
  have hsPos : 0 < s := lt_trans zero_lt_one hs
  have hDen : 0 < s + 1 := by linarith
  have hepsilon : 0 < epsilon := div_pos hr hDen
  have hSource (x : Point) (hx : x ∈ Metric.ball (0 : Point) epsilon) :
      (p,(s : ℂ) • x) ∈ Metric.ball (0 : CoefficientBase P) r := by
    have hxN : ‖x‖ < r / (s + 1) := by
      simpa only [Metric.mem_ball, dist_zero_right, epsilon] using hx
    have hmul : ‖x‖ * (s + 1) < r := (lt_div_iff₀ hDen).mp hxN
    have hScaled : ‖(s : ℂ) • x‖ < r := by
      rw [norm_smul, Complex.norm_of_nonneg hsPos.le]
      nlinarith [norm_nonneg x]
    rw [Metric.mem_ball, dist_zero_right]
    change max ‖p‖ ‖(s : ℂ) • x‖ < r
    exact max_lt hpR hScaled
  obtain ⟨hD, hSym, hScaleS⟩ := hScale p hpRho
  obtain ⟨hOrigin, hGram, hSolder, hMark, _hNative, hReadout⟩ := hScaleS (s : ℂ)
  refine ⟨s, hs, u, epsilon, hepsilon, huRho, hpRho, huDelta, hpDelta,
    ?_, hOrigin, hGram, hSolder, hD, hSym, hMark, ?_⟩
  · intro x hx
    obtain ⟨hg, hd, hSymPoint, hEinstein⟩ := hData p ((s : ℂ) • x) (hSource x hx)
    refine ⟨?_, hd, hSymPoint, ?_⟩
    · intro a b
      exact analyticAt_metricDilation (s : ℂ) (-(metricFamily N VG p)) x hg a b
    · intro a b
      have h := einstein_constant_dilation (s : ℂ) (-(metricFamily N VG p)) x hg hd (-p.2) hEinstein a b
      simpa only [hLambdaC] using! h
  · intro k
    exact ((hReadout k.val).2.2.2.1).trans (hPlusWeights k)

end ProjectiveTwistorEinsteinGerms.ActualGaussianComplexFiniteSupport

namespace ProjectiveTwistorEinsteinGerms.ActualGaussianRealFiniteSupport

open Module FixedTangent PlaneWaves LorentzWavePair ComplexConjugate CoordinateFields OrderZeroCurvature HighestSpinor
open GaussianCoordinateResidual ActualConstraintJets ActualGaussianFiniteCKAdapter
open ActualGaussianSelectedNativeJetVariation ActualGaussianSelectedMovingFrameVariation
open ActualGaussianSelectedOriginSpinMark ActualSelectedGaussianRealSlice
open CoordinateMetricNegation CoordinateMetricDilationFirstBridge MetricSolderLorentzReality
open MetricFrameOperations IndefiniteMetricFrame ActualTTGaussianFrameEquiv
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- Complexification of the SAME actual REAL lowered native tensor,
contracted in the SAME computed origin moving solder. -/
def realTensor (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (s : ℝ) (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (k : ℕ) (D : Fin k → Index) : OrderZeroCurvature.Tensor := fun a b c d =>
  FrameContraction.transform (fun i => movingSolder N VG p (Pi.single i (1 : ℂ)))
    (fun v : CoordinateCovariantJets.Slots k → Index =>
      (RealCoordinateCurvatureRestriction.nativeJet
        (RealCoordinateMetricRestriction.metric
          (metricDilation (s : ℂ) (-(metricFamily N VG p)))) k 0 v : ℂ))
    (Sum.elim D ![a,b,c,d])

private theorem real_dilation_kappa (s : ℝ) (x : Point) :
    kappa ((s : ℂ) • x) = (s : ℂ) • kappa x := by
  funext a
  simp only [kappa, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]

private theorem reflection_dilation (s : ℝ) (f : MetricField)
    (hF : ∀ᶠ x : Point in 𝓝 0, ∀ a b, conj (f (kappa x) a b) = f x a b) :
    ∀ᶠ x : Point in 𝓝 0, ∀ a b,
      conj (metricDilation (s : ℂ) f (kappa x) a b) = metricDilation (s : ℂ) f x a b := by
  have hT : Tendsto (dilation (s : ℂ)) (𝓝 (0 : Point)) (𝓝 0) := by
    simpa only [map_zero] using (dilation (s : ℂ)).continuous.tendsto 0
  filter_upwards [hT.eventually hF] with x hx
  intro a b
  change conj (f ((s : ℂ) • kappa x) a b) = f ((s : ℂ) • x) a b
  rw [← real_dilation_kappa]
  exact hx a b

private theorem real_geometry (g : MetricField) (Lambda : ℝ)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (0 : Point)) (hd : (g 0).det ≠ 0)
    (hG : ∀ᶠ x : Point in 𝓝 0, ∀ a b, conj (g (kappa x) a b) = g x a b)
    (hS : ∀ᶠ x : Point in 𝓝 0, ∀ a b, g x a b = g x b a)
    (hD : Admissible (physicalGram (g 0)))
    (hE : ∀ᶠ x : Point in 𝓝 0, ∀ a b,
      WaveMetricGeometry.ricci g (ordinaryInverse g) x a b = (Lambda : ℂ) * g x a b) :
    (∃ epsilon : ℝ, 0 < epsilon ∧ ∀ x ∈ Metric.ball (0 : Index → ℝ) epsilon,
        (∀ a b, AnalyticAt ℝ (fun y => RealCoordinateMetricRestriction.metric g y a b) x) ∧
        (∀ a b, RealCoordinateMetricRestriction.metric g x a b =
          RealCoordinateMetricRestriction.metric g x b a) ∧
        (RealCoordinateMetricRestriction.metric g x).det ≠ 0 ∧
        (∀ a b, AnalyticAt ℝ (fun y => RealCoordinateCurvatureRestriction.ricci
          (RealCoordinateMetricRestriction.metric g) y a b) x) ∧
        (∀ a b, RealCoordinateCurvatureRestriction.ricci (RealCoordinateMetricRestriction.metric g) x a b =
          Lambda * RealCoordinateMetricRestriction.metric g x a b) ∧
        ∃ B : Basis (Fin 4) ℝ (Index → ℝ),
          (∀ j, RealCoordinateMetricRestriction.embed (B j) =
            S (MetricSolder.solder (physicalGram (g (RealCoordinateMetricRestriction.embed x)))
              (PhysicalFrame.frame j))) ∧
          (∀ j l : Fin 4, RealGaussianLorentzBasis.realPair
            (RealCoordinateMetricRestriction.metric g x) (B j) (B l) =
            if j = l then (if j = 0 then 1 else -1) else 0) ∧
          (∀ a : Index → ℝ, (∀ b, RealGaussianLorentzBasis.realPair
            (RealCoordinateMetricRestriction.metric g x) a b = 0) → a = 0) ∧
          (∀ b : Index → ℝ, (∀ a, RealGaussianLorentzBasis.realPair
            (RealCoordinateMetricRestriction.metric g x) a b = 0) → b = 0) ∧
          (∀ k (v : CoordinateCovariantJets.Slots k → Index),
            (RealCoordinateCurvatureRestriction.nativeJet (RealCoordinateMetricRestriction.metric g) k x v : ℂ) =
              CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k (RealCoordinateMetricRestriction.embed x) v) ∧
          ∀ k (v : CoordinateCovariantJets.Slots k → Index), AnalyticAt ℝ (fun y =>
            RealCoordinateCurvatureRestriction.nativeJet (RealCoordinateMetricRestriction.metric g) k y v) x) ∧
    ∀ k (v : CoordinateCovariantJets.Slots k → Index),
      (RealCoordinateCurvatureRestriction.nativeJet (RealCoordinateMetricRestriction.metric g) k 0 v : ℂ) =
        CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k 0 v := by
  obtain ⟨rE, hRE, hRealEinstein⟩ := RealLorentzEinsteinRestriction.exists_real_lorentz_einstein_ball
    g hg hG hS hD Lambda hE
  obtain ⟨rJ, hRJ, hRealJets⟩ :=
    RealCoordinateCurvatureRestriction.actual_curvature_ricci_native_restriction g hg hd hG
  have hJ0 := hRealJets 0 (Metric.mem_ball_self hRJ)
  obtain ⟨_hAnJ0, _hValueJ0, _hDetJ0, _hRaisedJ0, _hLowerJ0, _hRicJ0, _hRicAnJ0,
    _hScalarJ0, _hWeylJ0, hNative0, _hNativeAn0⟩ := hJ0
  refine ⟨?_, ?_⟩
  · refine ⟨min rE rJ, lt_min hRE hRJ, ?_⟩
    intro x hx
    obtain ⟨hAn, hSymR, hDet, hRicAn, hRicE, B, hBCast, hBGram, hLeft, hRight⟩ :=
      hRealEinstein x (Metric.ball_subset_ball (min_le_left rE rJ) hx)
    obtain ⟨_hAnJ, _hValueJ, _hDetJ, _hRaisedJ, _hLowerJ, _hRicJ, _hRicAnJ,
      _hScalarJ, _hWeylJ, hNativeJ, hNativeAnJ⟩ :=
      hRealJets x (Metric.ball_subset_ball (min_le_right rE rJ) hx)
    exact ⟨hAn, hSymR, hDet, hRicAn, hRicE, B, hBCast, hBGram, hLeft, hRight, hNativeJ, hNativeAnJ⟩
  · intro k v
    simpa only [map_zero] using! hNative0 k v

private theorem real_tensor_eq (N : Nat)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (s : ℝ) (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hCast : ∀ k (v : CoordinateCovariantJets.Slots k → Index),
      (RealCoordinateCurvatureRestriction.nativeJet (RealCoordinateMetricRestriction.metric
        (metricDilation (s : ℂ) (-(metricFamily N VG p)))) k 0 v : ℂ) =
      CoordinateCovariantJets.nativeJet (metricDilation (s : ℂ) (-(metricFamily N VG p)))
        (ordinaryInverse (metricDilation (s : ℂ) (-(metricFamily N VG p)))) k 0 v)
    (k : ℕ) (D : Fin k → Index) : realTensor N VG s p k D =
      ActualGaussianSelectedDilationReadouts.tensor N VG (s : ℂ) p k D := by
  let g : MetricField := metricDilation (s : ℂ) (-(metricFamily N VG p))
  have hN : (fun v => (RealCoordinateCurvatureRestriction.nativeJet
      (RealCoordinateMetricRestriction.metric g) k 0 v : ℂ)) =
      CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k 0 := funext (hCast k)
  funext a b c d
  unfold realTensor ActualGaussianSelectedDilationReadouts.tensor
  change FrameContraction.transform (fun i => movingSolder N VG p (Pi.single i (1 : ℂ)))
      (fun v => (RealCoordinateCurvatureRestriction.nativeJet
        (RealCoordinateMetricRestriction.metric g) k 0 v : ℂ)) (Sum.elim D ![a,b,c,d]) =
    FrameContraction.transform (fun i => movingSolder N VG p (Pi.single i (1 : ℂ)))
      (CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k 0) (Sum.elim D ![a,b,c,d])
  exact congrArg (fun F : (CoordinateCovariantJets.Slots k → Index) → ℂ =>
    FrameContraction.transform (fun i => movingSolder N VG p (Pi.single i (1 : ℂ)))
      F (Sum.elim D ![a,b,c,d])) hN

private def plusArray (k : ℕ) (T : (Fin k → Index) → OrderZeroCurvature.Tensor) : HighestSpinor.Array k :=
  fun v w => readPlus (T (fun i => (v (.inl i), w i)))
    (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))

private def minusArray (k : ℕ) (T : (Fin k → Index) → OrderZeroCurvature.Tensor) : HighestSpinor.Array k :=
  fun v w => readMinus (T (fun i => (w i, v (.inl i))))
    (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))

private theorem records_transport (N : Nat)
    (R C Q : ∀ k : ℕ, (Fin k → Index) → OrderZeroCurvature.Tensor)
    (U : SelectedWaveReadouts.Records N)
    (hRC : ∀ k D, R k D = C k D) (hQC : ∀ k D, Q k D = C k D)
    (hPlus : ∀ k : Fin (N + 1), record (average (plusArray k.val (C k.val))) = U k)
    (hGraph : ∀ k : ℕ, record (average (minusArray k (Q k))) =
      fun a => conj (record (average (plusArray k (Q k))) a)) :
    ∀ k : Fin (N + 1), record (average (plusArray k.val (R k.val))) = U k ∧
      record (average (minusArray k.val (R k.val))) = fun a => conj (U k a) := by
  intro k
  let RP : ((Fin k.val → Index) → OrderZeroCurvature.Tensor) →
      ((Fin (k.val + 5) × Fin (k.val + 1)) → ℂ) := fun T => record (average (plusArray k.val T))
  let RM : ((Fin k.val → Index) → OrderZeroCurvature.Tensor) →
      ((Fin (k.val + 5) × Fin (k.val + 1)) → ℂ) := fun T => record (average (minusArray k.val T))
  let K : ((Fin (k.val + 5) × Fin (k.val + 1)) → ℂ) →
      ((Fin (k.val + 5) × Fin (k.val + 1)) → ℂ) := fun z a => conj (z a)
  have hRP : RP (R k.val) = RP (C k.val) := congrArg RP (funext (hRC k.val))
  have hRM : RM (R k.val) = RM (C k.val) := congrArg RM (funext (hRC k.val))
  have hQP : RP (Q k.val) = RP (C k.val) := congrArg RP (funext (hQC k.val))
  have hQM : RM (Q k.val) = RM (C k.val) := congrArg RM (funext (hQC k.val))
  have hG : RM (Q k.val) = K (RP (Q k.val)) := hGraph k.val
  have hTarget : RP (C k.val) = U k := hPlus k
  have hMinus : RM (R k.val) = K (U k) :=
    hRM.trans (hQM.symm.trans (hG.trans ((congrArg K hQP).trans (congrArg K hTarget))))
  exact ⟨hRP.trans hTarget, hMinus⟩

/-- One N-only family supports arbitrary finite plus targets and physical
real Einstein constants. Both signed records are actual REAL native jets
in the default moving mark. No given metric/full-spin-mark normalization,
normal-radial frame,or paper A.1 predicate is silently substituted. -/
theorem exists_real_finite_support (N : Nat) :
    ∃ rB : ℝ, 0 < rB ∧
    ∃ VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
        (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
    ∃ r : ℝ, 0 < r ∧ r ≤ rB ∧
    ∃ VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
      ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG ∧
      ∃ rho : ℝ, 0 < rho ∧ rho ≤ r ∧
      ∀ delta : ℝ, 0 < delta → ∀ (U : SelectedWaveReadouts.Records N) (Lambda : ℝ),
      ∃ s : ℝ, 1 < s ∧ ∃ u : SelectedLorentzPrefix.Parameters N × ℝ,
      let p := realParameter N u
      let g := metricDilation (s : ℂ) (-(metricFamily N VG p))
      u ∈ Metric.ball 0 rho ∧ p ∈ Metric.ball 0 rho ∧
      u ∈ Metric.ball 0 delta ∧ p ∈ Metric.ball 0 delta ∧
      g 0 = -(metricFamily N VG p 0) ∧
      ∃ hD : Admissible (originGram N VG p),
      ∃ hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a,
      sigmaMatrix (originGram N VG p) = originGram N VG p ∧
      (∀ x : Point, kappa (movingSolder N VG p x) = movingSolder N VG p (sigma x)) ∧
      (∀ label : FullSpinGroup.Spin, (markedFrame N VG p hD hSym label).1 = label ∧
        (∀ t : FullSpinSolder.TensorSpace,
          (markedFrame N VG p hD hSym label).2 t = spinSolder N VG p label t) ∧
        ∀ t v : FullSpinSolder.TensorSpace,
          pair (g 0) ((markedFrame N VG p hD hSym label).2 t)
            ((markedFrame N VG p hD hSym label).2 v) =
          pair FixedTangent.metric (FullSpinSolder.tensorEquiv t) (FullSpinSolder.tensorEquiv v)) ∧
      (markedFrame N VG p hD hSym FullSpinGroup.central).2 =
        (markedFrame N VG p hD hSym 1).2 ∧
      markedFrame N VG p hD hSym FullSpinGroup.central ≠ markedFrame N VG p hD hSym 1 ∧
      (∃ epsilon : ℝ, 0 < epsilon ∧ ∀ x ∈ Metric.ball (0 : Index → ℝ) epsilon,
        (∀ a b, AnalyticAt ℝ (fun y => RealCoordinateMetricRestriction.metric g y a b) x) ∧
        (∀ a b, RealCoordinateMetricRestriction.metric g x a b =
          RealCoordinateMetricRestriction.metric g x b a) ∧
        (RealCoordinateMetricRestriction.metric g x).det ≠ 0 ∧
        (∀ a b, AnalyticAt ℝ (fun y => RealCoordinateCurvatureRestriction.ricci
          (RealCoordinateMetricRestriction.metric g) y a b) x) ∧
        (∀ a b, RealCoordinateCurvatureRestriction.ricci (RealCoordinateMetricRestriction.metric g) x a b =
          Lambda * RealCoordinateMetricRestriction.metric g x a b) ∧
        ∃ B : Basis (Fin 4) ℝ (Index → ℝ),
          (∀ j, RealCoordinateMetricRestriction.embed (B j) =
            S (MetricSolder.solder (physicalGram (g (RealCoordinateMetricRestriction.embed x)))
              (PhysicalFrame.frame j))) ∧
          (∀ j l : Fin 4, RealGaussianLorentzBasis.realPair
            (RealCoordinateMetricRestriction.metric g x) (B j) (B l) =
            if j = l then (if j = 0 then 1 else -1) else 0) ∧
          (∀ a : Index → ℝ, (∀ b, RealGaussianLorentzBasis.realPair
            (RealCoordinateMetricRestriction.metric g x) a b = 0) → a = 0) ∧
          (∀ b : Index → ℝ, (∀ a, RealGaussianLorentzBasis.realPair
            (RealCoordinateMetricRestriction.metric g x) a b = 0) → b = 0) ∧
          (∀ k (v : CoordinateCovariantJets.Slots k → Index),
            (RealCoordinateCurvatureRestriction.nativeJet (RealCoordinateMetricRestriction.metric g) k x v : ℂ) =
              CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k (RealCoordinateMetricRestriction.embed x) v) ∧
          ∀ k (v : CoordinateCovariantJets.Slots k → Index), AnalyticAt ℝ (fun y =>
            RealCoordinateCurvatureRestriction.nativeJet (RealCoordinateMetricRestriction.metric g) k y v) x) ∧
      ∀ k : Fin (N + 1),
      let AP : HighestSpinor.Array k.val := fun v w =>
        readPlus (realTensor N VG s p k.val (fun i => (v (.inl i), w i)))
          (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
      let AM : HighestSpinor.Array k.val := fun v w =>
        readMinus (realTensor N VG s p k.val (fun i => (w i, v (.inl i))))
          (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
      record (average AP) = U k ∧ record (average AM) = fun a => conj (U k a) := by
  obtain ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, rhoC, hRhoC, hRhoCr, hChoose⟩ :=
    ActualGaussianComplexFiniteSupport.exists_complex_finite_support N
  obtain ⟨rhoR, hRhoR, _hRhoRr, hReal⟩ :=
    same_selected_real_metric_and_readouts N rB VC r VG hr hContract
  let rho := min rhoC rhoR
  have hRho : 0 < rho := lt_min hRhoC hRhoR
  refine ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, rho, hRho,
    (min_le_left rhoC rhoR).trans hRhoCr, ?_⟩
  intro delta hDelta U Lambda
  obtain ⟨s, hs, u, epsilonC, hEpsilonC, huC, hpC, huSmall, hpSmall, hGeometry,
    hOrigin, hGram, _hSolder, _hDComplex, _hSymComplex, _hMarkComplex, hPlus⟩ :=
    hChoose (min rhoR delta) (lt_min hRhoR hDelta) U Lambda
  let p := realParameter N u
  let f : MetricField := -(metricFamily N VG p)
  let g := metricDilation (s : ℂ) f
  have huR : u ∈ Metric.ball 0 rhoR := Metric.ball_subset_ball (min_le_left rhoR delta) huSmall
  have hpR : p ∈ Metric.ball 0 rhoR := Metric.ball_subset_ball (min_le_left rhoR delta) hpSmall
  have huDelta : u ∈ Metric.ball 0 delta := Metric.ball_subset_ball (min_le_right rhoR delta) huSmall
  have hpDelta : p ∈ Metric.ball 0 delta := Metric.ball_subset_ball (min_le_right rhoR delta) hpSmall
  have huRho : u ∈ Metric.ball 0 rho := by
    rw [Metric.mem_ball]
    exact lt_min (Metric.mem_ball.mp huC) (Metric.mem_ball.mp huR)
  have hpRho : p ∈ Metric.ball 0 rho := by
    rw [Metric.mem_ball]
    exact lt_min (Metric.mem_ball.mp hpC) (Metric.mem_ball.mp hpR)
  obtain ⟨_hf, _hfd, _hfsym, hReflectionF, hD, hSym, hRealGram, hIntertwine,
    _hRealGramBasis, hLabel, hSolder, hPair, hCenterEq, hCenterNe, _hGraphF⟩ := hReal u huR
  have hReflectionG : ∀ᶠ x : Point in 𝓝 0, ∀ a b, conj (g (kappa x) a b) = g x a b :=
    reflection_dilation s f hReflectionF
  have hAt0 := hGeometry 0 (Metric.mem_ball_self hEpsilonC)
  have hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (0 : Point) := hAt0.1
  have hd : (g 0).det ≠ 0 := hAt0.2.1
  have hSymGerm : ∀ᶠ x : Point in 𝓝 0, ∀ a b, g x a b = g x b a := by
    have hLocal : ∀ᶠ x : Point in 𝓝 0, x ∈ Metric.ball (0 : Point) epsilonC :=
      Metric.ball_mem_nhds (0 : Point) hEpsilonC
    filter_upwards [hLocal] with x hx
    exact (hGeometry x hx).2.2.1
  have hEinstein : ∀ᶠ x : Point in 𝓝 0, ∀ a b,
      WaveMetricGeometry.ricci g (ordinaryInverse g) x a b = (Lambda : ℂ) * g x a b := by
    have hLocal : ∀ᶠ x : Point in 𝓝 0, x ∈ Metric.ball (0 : Point) epsilonC :=
      Metric.ball_mem_nhds (0 : Point) hEpsilonC
    filter_upwards [hLocal] with x hx
    exact (hGeometry x hx).2.2.2
  have hGramG : physicalGram (g 0) = originGram N VG p := hGram
  have hDG : Admissible (physicalGram (g 0)) := by
    rw [hGramG]
    exact hD
  obtain ⟨hRealBall, hCastNative⟩ :=
    real_geometry g Lambda hg hd hReflectionG hSymGerm hDG hEinstein
  have hTensor : ∀ k D, realTensor N VG s p k D =
      ActualGaussianSelectedDilationReadouts.tensor N VG (s : ℂ) p k D :=
    real_tensor_eq N VG s p hCastNative
  have hTensorConj (k : ℕ) (D : Fin k → Index) :
      ActualNativeConjugateReadouts.tensor g k D =
        ActualGaussianSelectedDilationReadouts.tensor N VG (s : ℂ) p k D := by
    funext a b c d
    unfold ActualNativeConjugateReadouts.tensor
    rw [hGramG]
    rfl
  have hGraphG := ActualNativeConjugateReadouts.minus_records_conj g hg hd hReflectionG hDG
  have hOrigin' : g 0 = -(metricFamily N VG p 0) := by
    simpa only [g, f, p, realParameter] using! hOrigin
  have hMarks : ∀ label : FullSpinGroup.Spin, (markedFrame N VG p hD hSym label).1 = label ∧
      (∀ t : FullSpinSolder.TensorSpace,
        (markedFrame N VG p hD hSym label).2 t = spinSolder N VG p label t) ∧
      ∀ t v : FullSpinSolder.TensorSpace,
        pair (g 0) ((markedFrame N VG p hD hSym label).2 t)
          ((markedFrame N VG p hD hSym label).2 v) =
        pair FixedTangent.metric (FullSpinSolder.tensorEquiv t) (FullSpinSolder.tensorEquiv v) := by
    intro label
    refine ⟨hLabel label, hSolder label, ?_⟩
    intro t v
    have hPairOrigin := congrArg (fun A : Matrix Index Index ℂ =>
      pair A ((markedFrame N VG p hD hSym label).2 t)
        ((markedFrame N VG p hD hSym label).2 v)) hOrigin'
    have hPairBase : pair (-(metricFamily N VG p 0))
        ((markedFrame N VG p hD hSym label).2 t) ((markedFrame N VG p hD hSym label).2 v) =
        pair FixedTangent.metric (FullSpinSolder.tensorEquiv t) (FullSpinSolder.tensorEquiv v) := hPair label t v
    exact hPairOrigin.trans hPairBase
  have hComplexPlus : ∀ k : Fin (N + 1),
      record (average (plusArray k.val (ActualGaussianSelectedDilationReadouts.tensor N VG (s : ℂ) p k.val))) = U k := by
    intro k
    exact hPlus k
  have hComplexGraph : ∀ k : ℕ,
      record (average (minusArray k (ActualNativeConjugateReadouts.tensor g k))) =
        fun a => conj (record (average (plusArray k (ActualNativeConjugateReadouts.tensor g k))) a) := by
    intro k
    exact hGraphG k
  have hRecords : ∀ k : Fin (N + 1),
      record (average (plusArray k.val (realTensor N VG s p k.val))) = U k ∧
      record (average (minusArray k.val (realTensor N VG s p k.val))) = fun a => conj (U k a) :=
    records_transport N (fun k => realTensor N VG s p k)
      (fun k => ActualGaussianSelectedDilationReadouts.tensor N VG (s : ℂ) p k)
      (fun k => ActualNativeConjugateReadouts.tensor g k) U hTensor hTensorConj hComplexPlus hComplexGraph
  exact ⟨s, hs, u, huRho, hpRho, huDelta, hpDelta, hOrigin',
    hD, hSym, hRealGram, hIntertwine, hMarks, hCenterEq, hCenterNe, hRealBall, hRecords⟩

end ProjectiveTwistorEinsteinGerms.ActualGaussianRealFiniteSupport

namespace ProjectiveTwistorEinsteinGerms.OriginalFreeListsFiniteAdapter

open Module FixedTangent Spinor HighestSpinor ComplexConjugate OrderZeroCurvature
open ActualGaussianFiniteCKAdapter ActualSelectedGaussianRealSlice
open ActualGaussianSelectedNativeJetVariation ActualGaussianSelectedMovingFrameVariation
open CoordinateMetricDilationFirstBridge
open scoped Topology Matrix.Norms.Elementwise

private theorem plus_of_record {r : ℕ} (T : HighestSpinor.Array r)
    (U : FreePlus ℂ r)
    (h : record (average T) = mixedRecordLinearEquiv ℂ (r + 4) r U) :
    plusProjection T = U := by
  let E := mixedRecordLinearEquiv ℂ (r + 4) r
  have h0 : plusProjection T = E.symm (record (average T)) := rfl
  have h1 : E.symm (record (average T)) = E.symm (E U) := congrArg E.symm h
  have h2 : E.symm (E U) = U := E.symm_apply_apply U
  exact h0.trans (h1.trans h2)

private theorem negative_record {r : ℕ}
    (Uplus : FreePlus ℂ r) (Uminus : FreeMinus ℂ r)
    (hReal : ∀ (a : Fin (r + 5)) (j : Fin (r + 1)),
      mixedComponent ℂ r (r + 4) j a Uminus =
        conj (mixedComponent ℂ (r + 4) r a j Uplus)) :
    mixedRecordLinearEquiv ℂ (r + 4) r
      ((TensorProduct.comm ℂ (symmetricForms ℂ r) (symmetricForms ℂ (r + 4))) Uminus) =
      fun k => conj (mixedRecordLinearEquiv ℂ (r + 4) r Uplus k) := by
  funext k
  rcases k with ⟨a, j⟩
  let E := TensorProduct.comm ℂ (symmetricForms ℂ r) (symmetricForms ℂ (r + 4))
  have h0 : mixedRecordLinearEquiv ℂ (r + 4) r (E Uminus) (a, j) =
      mixedComponent ℂ (r + 4) r a j (E Uminus) :=
    mixedRecordLinearEquiv_apply ℂ (r + 4) r (E Uminus) a j
  have h1 : mixedComponent ℂ (r + 4) r a j (E Uminus) =
      mixedComponent ℂ r (r + 4) j a Uminus :=
    mixedComponent_comm ℂ r (r + 4) Uminus j a
  have h2 : conj (mixedComponent ℂ (r + 4) r a j Uplus) =
      conj (mixedRecordLinearEquiv ℂ (r + 4) r Uplus (a, j)) :=
    congrArg conj (mixedRecordLinearEquiv_apply ℂ (r + 4) r Uplus a j).symm
  exact h0.trans (h1.trans ((hReal a j).trans h2))

/-- Signed actual records and the original Lorentz-real component relation
recover both original tensor inputs. No compatibility witness is needed. -/
theorem signed_records_inputs_eq {r : ℕ}
    (AP AM : HighestSpinor.Array r) (Uplus : FreePlus ℂ r) (Uminus : FreeMinus ℂ r)
    (hP : record (average AP) = mixedRecordLinearEquiv ℂ (r + 4) r Uplus)
    (hM : record (average AM) =
      fun k => conj (mixedRecordLinearEquiv ℂ (r + 4) r Uplus k))
    (hReal : ∀ (a : Fin (r + 5)) (j : Fin (r + 1)),
      mixedComponent ℂ r (r + 4) j a Uminus =
        conj (mixedComponent ℂ (r + 4) r a j Uplus)) :
    plusProjection AP = Uplus ∧ minusProjection AM = Uminus := by
  have hPlus : plusProjection AP = Uplus := plus_of_record AP Uplus hP
  let E : FreeMinus ℂ r ≃ₗ[ℂ] FreePlus ℂ r :=
    TensorProduct.comm ℂ (symmetricForms ℂ r) (symmetricForms ℂ (r + 4))
  have hNegative : mixedRecordLinearEquiv ℂ (r + 4) r (E Uminus) =
      fun k => conj (mixedRecordLinearEquiv ℂ (r + 4) r Uplus k) :=
    negative_record Uplus Uminus hReal
  have hAM : record (average AM) = mixedRecordLinearEquiv ℂ (r + 4) r (E Uminus) :=
    hM.trans hNegative.symm
  have hPlusM : plusProjection AM = E Uminus := plus_of_record AM (E Uminus) hAM
  have hMinus0 : minusProjection AM = E.symm (plusProjection AM) := rfl
  have hMinus1 : E.symm (plusProjection AM) = E.symm (E Uminus) := congrArg E.symm hPlusM
  have hMinus2 : E.symm (E Uminus) = Uminus := E.symm_apply_apply Uminus
  exact ⟨hPlus, hMinus0.trans (hMinus1.trans hMinus2)⟩

/-- The finite-prefix adapter takes the source's actual `FreeLists` and its
source Lorentz-real condition, with no new record normalization. -/
theorem signed_prefix_inputs_eq (N : ℕ) (U : FreeLists ℂ)
    (hU : FiniteCurvature.LorentzRealPrefix N U)
    (AP AM : (r : Fin (N + 1)) → HighestSpinor.Array r.val)
    (hP : ∀ r, record (average (AP r)) =
      mixedRecordLinearEquiv ℂ (r.val + 4) r.val (U r.val).1)
    (hM : ∀ r, record (average (AM r)) =
      fun k => conj (mixedRecordLinearEquiv ℂ (r.val + 4) r.val (U r.val).1 k)) :
    ∀ r : Fin (N + 1), plusProjection (AP r) = (U r.val).1 ∧
      minusProjection (AM r) = (U r.val).2 := by
  intro r
  have hReal : ∀ (a : Fin (r.val + 5)) (j : Fin (r.val + 1)),
      mixedComponent ℂ r.val (r.val + 4) j a (U r.val).2 =
        conj (mixedComponent ℂ (r.val + 4) r.val a j (U r.val).1) :=
    hU r.val (Nat.le_of_lt_succ r.isLt)
  have hPlusRecord : record (average (AP r)) =
      mixedRecordLinearEquiv ℂ (r.val + 4) r.val (U r.val).1 := hP r
  have hMinusRecord : record (average (AM r)) =
      fun k => conj (mixedRecordLinearEquiv ℂ (r.val + 4) r.val (U r.val).1 k) := hM r
  exact signed_records_inputs_eq (AP r) (AM r) (U r.val).1 (U r.val).2
    hPlusRecord hMinusRecord hReal

universe u v

/-- Pure logical projection: no actual metric/native expression is unfolded. -/
private theorem compact_support
    {A B C D Origin Geometry Records : Prop} {I : Sort u} {J : I → Sort v}
    {P Q R S T : (i : I) → J i → Prop}
    (h : A ∧ B ∧ C ∧ D ∧ Origin ∧
      ∃ i : I, ∃ j : J i, P i j ∧ Q i j ∧ R i j ∧ S i j ∧ T i j ∧ Geometry ∧ Records) :
    A ∧ B ∧ C ∧ D ∧ Geometry ∧ Records := by
  obtain ⟨hA, hB, hC, hD, _hOrigin, i, j, _hP, _hQ, _hR, _hS, _hT, hG, hRecords⟩ := h
  exact ⟨hA, hB, hC, hD, hG, hRecords⟩

/-- Pointwise/ball conjunction pruning is independent of the real geometry. -/
private theorem compact_ball_geometry
    {X : Type u} {Y : X → Type v} {Domain : ℝ → X → Prop}
    {A B C D E : X → Prop} {P Q R S T V : (x : X) → Y x → Prop}
    (h : ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ x, Domain epsilon x →
      A x ∧ B x ∧ C x ∧ D x ∧ E x ∧
      ∃ y : Y x, P x y ∧ Q x y ∧ R x y ∧ S x y ∧ T x y ∧ V x y) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ x, Domain epsilon x →
      A x ∧ B x ∧ C x ∧ E x ∧ ∃ y : Y x, Q x y := by
  obtain ⟨epsilon, hEpsilon, hBall⟩ := h
  refine ⟨epsilon, hEpsilon, ?_⟩
  intro x hx
  obtain ⟨hA, hB, hC, _hD, hE, y, _hP, hQ, _hR, _hS, _hT, _hV⟩ := hBall x hx
  exact ⟨hA, hB, hC, hE, y, hQ⟩

/-- The original list is converted only by the literal finite record lookup. -/
private theorem choose_original_records {N : ℕ} {P : SelectedWaveReadouts.Records N → Prop}
    (hChoose : ∀ R, P R) (U : FreeLists ℂ) :
    P (fun k => mixedRecordLinearEquiv ℂ (k.val + 4) k.val (U k.val).1) :=
  hChoose (fun k => mixedRecordLinearEquiv ℂ (k.val + 4) k.val (U k.val).1)

private theorem original_inputs_of_records (N : ℕ) (U : FreeLists ℂ)
    (hU : FiniteCurvature.LorentzRealPrefix N U)
    (AP AM : (k : Fin (N + 1)) → HighestSpinor.Array k.val)
    (h : ∀ k, record (average (AP k)) =
        mixedRecordLinearEquiv ℂ (k.val + 4) k.val (U k.val).1 ∧
      record (average (AM k)) =
        fun a => conj (mixedRecordLinearEquiv ℂ (k.val + 4) k.val (U k.val).1 a)) :
    ∀ k, plusProjection (AP k) = (U k.val).1 ∧ minusProjection (AM k) = (U k.val).2 := by
  exact signed_prefix_inputs_eq N U hU AP AM (fun k => (h k).1) (fun k => (h k).2)

/-- A supporting original-input caller. The N-only family is selected before
all target lists and all real Lambda. Its actual real Einstein metric and
actual real native jets are retained in the SAME default moving mark.
This intentionally does not repeat the upstream all-spin-label tuple or
claim arbitrary prescribed marking/paper A.1. -/
theorem exists_same_family_default_free_prefix (N : ℕ) :
    ∃ rB : ℝ, 0 < rB ∧
    ∃ VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
        (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
    ∃ r : ℝ, 0 < r ∧ r ≤ rB ∧
    ∃ VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
      ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG ∧
      ∃ rho : ℝ, 0 < rho ∧ rho ≤ r ∧
      ∀ delta : ℝ, 0 < delta →
      ∀ U : FreeLists ℂ, FiniteCurvature.LorentzRealPrefix N U → ∀ Lambda : ℝ,
      ∃ s : ℝ, 1 < s ∧ ∃ u : SelectedLorentzPrefix.Parameters N × ℝ,
      let p := realParameter N u
      let g := metricDilation (s : ℂ) (-(metricFamily N VG p))
      u ∈ Metric.ball 0 rho ∧ p ∈ Metric.ball 0 rho ∧
      u ∈ Metric.ball 0 delta ∧ p ∈ Metric.ball 0 delta ∧
      (∃ epsilon : ℝ, 0 < epsilon ∧ ∀ x ∈ Metric.ball (0 : Index → ℝ) epsilon,
        (∀ a b, AnalyticAt ℝ (fun y => RealCoordinateMetricRestriction.metric g y a b) x) ∧
        (∀ a b, RealCoordinateMetricRestriction.metric g x a b =
          RealCoordinateMetricRestriction.metric g x b a) ∧
        (RealCoordinateMetricRestriction.metric g x).det ≠ 0 ∧
        (∀ a b, RealCoordinateCurvatureRestriction.ricci
          (RealCoordinateMetricRestriction.metric g) x a b =
            Lambda * RealCoordinateMetricRestriction.metric g x a b) ∧
        ∃ B : Basis (Fin 4) ℝ (Index → ℝ),
          ∀ j l : Fin 4, RealGaussianLorentzBasis.realPair
            (RealCoordinateMetricRestriction.metric g x) (B j) (B l) =
              if j = l then (if j = 0 then 1 else -1) else 0) ∧
      ∀ k : Fin (N + 1),
      let AP : HighestSpinor.Array k.val := fun v w =>
        readPlus (ActualGaussianRealFiniteSupport.realTensor N VG s p k.val
          (fun i => (v (.inl i), w i)))
          (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
      let AM : HighestSpinor.Array k.val := fun v w =>
        readMinus (ActualGaussianRealFiniteSupport.realTensor N VG s p k.val
          (fun i => (w i, v (.inl i))))
          (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
      plusProjection AP = (U k.val).1 ∧ minusProjection AM = (U k.val).2 := by
  obtain ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, rho, hRho, hRhor, hChoose⟩ :=
    ActualGaussianRealFiniteSupport.exists_real_finite_support N
  refine ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, rho, hRho, hRhor, ?_⟩
  intro delta hDelta U hU Lambda
  have hOriginal := choose_original_records (hChoose delta hDelta) U
  obtain ⟨s, hs, u, hTail⟩ := hOriginal Lambda
  have hCompact := compact_support hTail
  have hGeometry := compact_ball_geometry hCompact.2.2.2.2.1
  let p := realParameter N u
  let AP : (k : Fin (N + 1)) → HighestSpinor.Array k.val := fun k v w =>
    readPlus (ActualGaussianRealFiniteSupport.realTensor N VG s p k.val
      (fun i => (v (.inl i), w i)))
      (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  let AM : (k : Fin (N + 1)) → HighestSpinor.Array k.val := fun k v w =>
    readMinus (ActualGaussianRealFiniteSupport.realTensor N VG s p k.val
      (fun i => (w i, v (.inl i))))
      (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  have hSigned : ∀ k, record (average (AP k)) =
        mixedRecordLinearEquiv ℂ (k.val + 4) k.val (U k.val).1 ∧
      record (average (AM k)) =
        fun a => conj (mixedRecordLinearEquiv ℂ (k.val + 4) k.val (U k.val).1 a) := by
    intro k
    exact hCompact.2.2.2.2.2 k
  have hInputs : ∀ k, plusProjection (AP k) = (U k.val).1 ∧
      minusProjection (AM k) = (U k.val).2 :=
    original_inputs_of_records N U hU AP AM hSigned
  refine ⟨s, hs, u, hCompact.1, hCompact.2.1, hCompact.2.2.1,
    hCompact.2.2.2.1, ?_, ?_⟩
  · exact hGeometry
  · exact hInputs

end ProjectiveTwistorEinsteinGerms.OriginalFreeListsFiniteAdapter


namespace ProjectiveTwistorEinsteinGerms.ActualConstantLinearMetricPullback

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature
open ConstantLinearCoordinatePullback CoordinateMetricNegation
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- Column convention:matrix K (old,new)=K(e_new)(old). -/
def matrix (K : Point →L[ℂ] Point) : Matrix Index Index ℂ :=
  Matrix.of (fun i a => K (Pi.single a (1 : ℂ)) i)

private theorem matrix_inverse_identities (K : Point ≃L[ℂ] Point) :
    matrix K.toContinuousLinearMap * matrix K.symm.toContinuousLinearMap = 1 ∧
      matrix K.symm.toContinuousLinearMap * matrix K.toContinuousLinearMap = 1 := by
  let e := K.toLinearEquiv
  have hC : matrix K.toContinuousLinearMap = LinearMap.toMatrix' e.toLinearMap := by ext i j; rfl
  have hD : matrix K.symm.toContinuousLinearMap = LinearMap.toMatrix' e.symm.toLinearMap := by ext i j; rfl
  constructor
  · rw [hC, hD, ← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  · rw [hD, hC, ← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]

private theorem metric_matrix (K : Point →L[ℂ] Point) (g : MetricField) (x : Point) :
    metricPullback K g x = (matrix K).transpose * g (K x) * matrix K := by
  ext a b
  simp only [metricPullback, matrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem inverse_and_unit (K : Point ≃L[ℂ] Point) (g : MetricField) (x : Point)
    (hd : (g (K x)).det ≠ 0) :
    ordinaryInverse (metricPullback K.toContinuousLinearMap g) x =
      matrix K.symm.toContinuousLinearMap * ordinaryInverse g (K x) *
        (matrix K.symm.toContinuousLinearMap).transpose ∧
      (metricPullback K.toContinuousLinearMap g x).det ≠ 0 := by
  let C := matrix K.toContinuousLinearMap
  let D := matrix K.symm.toContinuousLinearMap
  obtain ⟨hCD, hDC⟩ := matrix_inverse_identities K
  have hProd : metricPullback K.toContinuousLinearMap g x *
      (D * (g (K x))⁻¹ * D.transpose) = 1 := by
    rw [metric_matrix]
    change (C.transpose * g (K x) * C) * (D * (g (K x))⁻¹ * D.transpose) = 1
    calc
      _ = C.transpose * (g (K x) * (C * D) * (g (K x))⁻¹) * D.transpose := by
        simp only [Matrix.mul_assoc]
      _ = C.transpose * D.transpose := by
        rw [hCD, Matrix.mul_one, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
        simp only [Matrix.mul_one]
      _ = 1 := by rw [← Matrix.transpose_mul, hDC, Matrix.transpose_one]
  have hDet : (metricPullback K.toContinuousLinearMap g x).det ≠ 0 := by
    have hp := congrArg Matrix.det hProd
    rw [Matrix.det_mul, Matrix.det_one] at hp
    intro hz
    rw [hz, zero_mul] at hp
    exact zero_ne_one hp
  exact ⟨Matrix.inv_eq_right_inv hProd, hDet⟩

private theorem sum_rotate (F : Index → Index → Index → ℂ) :
    (∑ i, ∑ j, ∑ k, F i j k) = ∑ k, ∑ i, ∑ j, F i j k := by
  calc
    _ = ∑ i, ∑ k, ∑ j, F i j k := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

private def pullFirst (C : Matrix Index Index ℂ) (F : First) : First := fun a b c =>
  ∑ i, C i a * (∑ j, C j b * (∑ k, C k c * F i j k))

private theorem pull_swap (C : Matrix Index Index ℂ) (F : First) (a b c : Index) :
    pullFirst C F b a c = pullFirst C (fun i j k => F j i k) a b c := by
  simp only [pullFirst, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem pull_rotate (C : Matrix Index Index ℂ) (F : First) (a b c : Index) :
    pullFirst C F c a b = pullFirst C (fun i j k => F k i j) a b c := by
  simp only [pullFirst, Finset.mul_sum]
  rw [sum_rotate, sum_rotate]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem pullFirst_div (C : Matrix Index Index ℂ) (F : First) (z : ℂ)
    (a b c : Index) :
    pullFirst C (fun i j k => F i j k / z) a b c = pullFirst C F a b c / z := by
  simp only [pullFirst, ← mul_div_assoc, ← Finset.sum_div]

private theorem lower_pullback (C : Matrix Index Index ℂ) (F : First) (a b c : Index) :
    lowerConnection (pullFirst C F) a b c =
      pullFirst C (fun i j k => lowerConnection F i j k) a b c := by
  change (pullFirst C F a b c + pullFirst C F b a c - pullFirst C F c a b) / 2 = _
  rw [pull_swap C F a b c, pull_rotate C F a b c]
  change (pullFirst C F a b c + pullFirst C (fun i j k => F j i k) a b c -
      pullFirst C (fun i j k => F k i j) a b c) / 2 =
    pullFirst C (fun i j k => (F i j k + F j i k - F k i j) / 2) a b c
  rw [pullFirst_div]
  congr 1
  simp only [pullFirst, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/- SAME-FILE proof reuse from accepted298. Not a private export from an
independent module. Only scalar differentiation is reused here. -/
private theorem weighted_partial {I : Type*} [Fintype I] (c : I → ℂ)
    {F : I → Point → ℂ} {x : Point} (hF : ∀ i, AnalyticAt ℂ (F i) x) (a : Index) :
    coordPartial a (fun y => ∑ i, c i * F i y) x = ∑ i, c i * coordPartial a (F i) x :=
  ConstantLinearCoordinatePullback.coord_weighted_sum c hF a

private theorem first_pullback (K : Point →L[ℂ] Point) (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (a b c : Index) :
    metricFirst (metricPullback K g) x a b c = pullFirst (matrix K) (metricFirst g (K x)) a b c := by
  have hInner (i : Index) : AnalyticAt ℂ
      (fun y => ∑ j, K (Pi.single c (1 : ℂ)) j * g (K y) i j) x :=
    Finset.analyticAt_fun_sum Finset.univ (fun j _ =>
      analyticAt_const.fun_mul ((hg i j).comp (f := K) (K.analyticAt x)))
  change coordPartial a (fun y => ∑ i, K (Pi.single b (1 : ℂ)) i *
    (∑ j, K (Pi.single c (1 : ℂ)) j * g (K y) i j)) x = _
  rw [weighted_partial _ hInner a]
  have hD (i : Index) : coordPartial a
      (fun y => ∑ j, K (Pi.single c (1 : ℂ)) j * g (K y) i j) x =
      ∑ j, K (Pi.single c (1 : ℂ)) j *
        (∑ k, K (Pi.single a (1 : ℂ)) k * metricFirst g (K x) k i j) := by
    have hSum : coordPartial a
        (fun y => ∑ j, K (Pi.single c (1 : ℂ)) j * g (K y) i j) x =
        ∑ j, K (Pi.single c (1 : ℂ)) j *
          coordPartial a (fun y => g (K y) i j) x :=
      weighted_partial (F := fun j y => g (K y) i j)
        (fun j => K (Pi.single c (1 : ℂ)) j)
        (fun j => (hg i j).comp (f := K) (K.analyticAt x)) a
    calc
      _ = ∑ j, K (Pi.single c (1 : ℂ)) j *
          coordPartial a (fun y => g (K y) i j) x := hSum
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        exact coordPartial_comp K (hg i j) a
  simp only [hD, pullFirst, matrix, Matrix.of_apply, Finset.mul_sum]
  rw [sum_rotate]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem pulled_analytic (K : Point →L[ℂ] Point) (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (a b : Index) :
    AnalyticAt ℂ (fun y => metricPullback K g y a b) x := by
  unfold metricPullback
  apply Finset.analyticAt_fun_sum Finset.univ
  intro i _
  apply analyticAt_const.fun_mul
  apply Finset.analyticAt_fun_sum Finset.univ
  intro j _
  exact analyticAt_const.fun_mul ((hg i j).comp (f := K) (K.analyticAt x))

private theorem connection_point (K : Point ≃L[ℂ] Point) (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0)
    (a b m : Index) :
    connection (metricPullback K.toContinuousLinearMap g)
      (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x a b m =
      ∑ i, matrix K.toContinuousLinearMap i a *
        (∑ j, matrix K.toContinuousLinearMap j b *
          (∑ d, matrix K.symm.toContinuousLinearMap m d * connection g (ordinaryInverse g) (K x) i j d)) := by
  let C := matrix K.toContinuousLinearMap
  let D := matrix K.symm.toContinuousLinearMap
  let G : Matrix Index Index ℂ := g (K x)
  let F := metricFirst g (K x)
  let L : Point := ∑ i, ∑ j, (C i a * C j b) • (fun n => lowerConnection F i j n)
  obtain ⟨hCD, _hDC⟩ := matrix_inverse_identities K
  have hTrans : D.transpose * C.transpose = 1 := by
    rw [← Matrix.transpose_mul, hCD, Matrix.transpose_one]
  have hFirst : metricFirst (metricPullback K.toContinuousLinearMap g) x = pullFirst C F := by
    funext i j k
    exact first_pullback K.toContinuousLinearMap g x hg i j k
  have hLower : (fun n => lowerConnection (metricFirst (metricPullback K.toContinuousLinearMap g) x) a b n) =
      C.transpose.mulVec L := by
    funext n
    rw [hFirst, lower_pullback]
    simp only [pullFirst, Matrix.mulVec, Matrix.transpose_apply, dotProduct, L,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [sum_rotate]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hInv := (inverse_and_unit K g x hd).1
  have hCG (i j : Index) : ((D * G⁻¹).mulVec (fun n => lowerConnection F i j n)) m =
      ∑ d, D m d * connection g (ordinaryInverse g) (K x) i j d := by
    rw [← Matrix.mulVec_mulVec]
    rfl
  calc
    _ = ((D * G⁻¹ * D.transpose).mulVec (C.transpose.mulVec L)) m := by
      change (ordinaryInverse (metricPullback K.toContinuousLinearMap g) x).mulVec _ m = _
      rw [hInv, hLower]
      rfl
    _ = ((D * G⁻¹).mulVec L) m := by
      rw [Matrix.mulVec_mulVec]
      simp only [Matrix.mul_assoc, hTrans, Matrix.mul_one]
    _ = (∑ i, ∑ j, (C i a * C j b) •
        ((D * G⁻¹).mulVec (fun n => lowerConnection F i j n))) m := by
      change (((D * G⁻¹).mulVecLin) (∑ i, ∑ j, (C i a * C j b) • (fun n => lowerConnection F i j n))) m = _
      simp only [map_sum, map_smul]
      rfl
    _ = _ := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hCG, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro d _
      ring

/-- FIRST actual nonlinear coordinate-naturality layer. All three LC
slots use the SAME K and computed K inverse. Neighborhood unit/LC data
are derived before any later curvature differentiation. -/
theorem actual_metric_inverse_connection_pullback (K : Point ≃L[ℂ] Point)
    (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0) :
    metricPullback K.toContinuousLinearMap g x =
      (matrix K.toContinuousLinearMap).transpose * g (K x) * matrix K.toContinuousLinearMap ∧
    ordinaryInverse (metricPullback K.toContinuousLinearMap g) x =
      matrix K.symm.toContinuousLinearMap * ordinaryInverse g (K x) *
        (matrix K.symm.toContinuousLinearMap).transpose ∧
    (metricPullback K.toContinuousLinearMap g x).det ≠ 0 ∧
    (∀ a b, AnalyticAt ℂ (fun y => metricPullback K.toContinuousLinearMap g y a b) x) ∧
    (∀ a b m, connection (metricPullback K.toContinuousLinearMap g)
      (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x a b m =
      ∑ i, matrix K.toContinuousLinearMap i a * (∑ j, matrix K.toContinuousLinearMap j b *
        (∑ d, matrix K.symm.toContinuousLinearMap m d * connection g (ordinaryInverse g) (K x) i j d))) ∧
    ∀ᶠ y in 𝓝 x,
      (metricPullback K.toContinuousLinearMap g y).det ≠ 0 ∧
      (∀ a b, AnalyticAt ℂ (fun z => metricPullback K.toContinuousLinearMap g z a b) y) ∧
      ∀ a b m, connection (metricPullback K.toContinuousLinearMap g)
        (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) y a b m =
        ∑ i, matrix K.toContinuousLinearMap i a * (∑ j, matrix K.toContinuousLinearMap j b *
          (∑ d, matrix K.symm.toContinuousLinearMap m d * connection g (ordinaryInverse g) (K y) i j d)) := by
  obtain ⟨hInv, hUnit⟩ := inverse_and_unit K g x hd
  refine ⟨metric_matrix K.toContinuousLinearMap g x, hInv, hUnit,
    pulled_analytic K.toContinuousLinearMap g x hg, connection_point K g x hg hd, ?_⟩
  have hAnNear : ∀ᶠ z in 𝓝 (K x), ∀ a b, AnalyticAt ℂ (fun w => g w a b) z :=
    Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (fun b => (hg a b).eventually_analyticAt))
  have hUnitNear : ∀ᶠ z in 𝓝 (K x), (g z).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hd
  have ht : Tendsto (K : Point → Point) (𝓝 x) (𝓝 (K x)) := K.continuous.continuousAt.tendsto
  filter_upwards [ht.eventually hAnNear, ht.eventually hUnitNear] with y ha hu
  exact ⟨(inverse_and_unit K g y hu).2, pulled_analytic K.toContinuousLinearMap g y ha,
    connection_point K g y ha hu⟩

end ProjectiveTwistorEinsteinGerms.ActualConstantLinearMetricPullback


namespace ProjectiveTwistorEinsteinGerms.ActualConstantLinearCurvaturePullback

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature
open ConstantLinearCoordinatePullback CoordinateMetricNegation
open ActualConstantLinearMetricPullback
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

private def conn (g : MetricField) (a : Index) (x : Point) : Matrix Index Index ℂ :=
  Matrix.of (fun m c => connection g (ordinaryInverse g) x a c m)

private def raised (g : MetricField) (a b : Index) (x : Point) : Matrix Index Index ℂ :=
  Matrix.of (fun m c => raisedCurvature g (ordinaryInverse g) x a b c m)

private def «partial» (a : Index) (F : Point → Matrix Index Index ℂ) (x : Point) : Matrix Index Index ℂ :=
  Matrix.of (fun m c => coordPartial a (fun y => F y m c) x)

private def conjugate (D C A : Matrix Index Index ℂ) : Matrix Index Index ℂ := D * A * C

private def weighted (C : Matrix Index Index ℂ) (F : Index → Point → Matrix Index Index ℂ)
    (a : Index) (x : Point) : Matrix Index Index ℂ := ∑ i : Index, C i a • F i x

private theorem inverse_ids (K : Point ≃L[ℂ] Point) :
    matrix K.toContinuousLinearMap * matrix K.symm.toContinuousLinearMap = 1 ∧
      matrix K.symm.toContinuousLinearMap * matrix K.toContinuousLinearMap = 1 :=
  ActualConstantLinearMetricPullback.matrix_inverse_identities K

private theorem coord_congr {f F : Point → ℂ} {x : Point}
    (h : f =ᶠ[𝓝 x] F) (a : Index) : coordPartial a f x = coordPartial a F x :=
  ConstantLinearCoordinatePullback.coord_congr h a

private theorem weighted_partial {I : Type*} [Fintype I] (c : I → ℂ)
    {F : I → Point → ℂ} {x : Point} (hF : ∀ i, AnalyticAt ℂ (F i) x) (a : Index) :
    coordPartial a (fun y => ∑ i, c i * F i y) x =
      ∑ i, c i * coordPartial a (F i) x :=
  ActualConstantLinearMetricPullback.weighted_partial c hF a

private theorem sum_rotate (F : Index → Index → Index → ℂ) :
    (∑ i, ∑ j, ∑ k, F i j k) = ∑ k, ∑ i, ∑ j, F i j k :=
  ActualConstantLinearMetricPullback.sum_rotate F

private theorem metric_near (g : MetricField) {x : Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) x) (hd : (g x).det ≠ 0) :
    ∀ᶠ y in 𝓝 x, (∀ a b, AnalyticAt ℂ (fun z => g z a b) y) ∧ (g y).det ≠ 0 :=
  CoordinateMetricDilationCurvature.metric_near g hg hd

private theorem conn_analytic (g : MetricField) {x : Point}
    (hg : ∀ a b, AnalyticAt ℂ (fun y => g y a b) x) (hd : (g x).det ≠ 0)
    (a c m : Index) :
    AnalyticAt ℂ (fun y => conn g a y m c) x :=
  (CoordinateMetricDilationCurvature.analyticAt_ordinary_geometry g x hg hd).2.1 a c m

private theorem conjugate_sum (D C : Matrix Index Index ℂ) {I : Type*} [Fintype I] (A : I → Matrix Index Index ℂ) :
    conjugate D C (∑ i, A i) = ∑ i, conjugate D C (A i) := by
  simp only [conjugate, Finset.mul_sum, Finset.sum_mul]

private theorem conjugate_smul (D C A : Matrix Index Index ℂ) (z : ℂ) :
    conjugate D C (z • A) = z • conjugate D C A := by
  simp only [conjugate, Matrix.mul_smul, Matrix.smul_mul]

private theorem conjugate_add (D C A B : Matrix Index Index ℂ) :
    conjugate D C (A + B) = conjugate D C A + conjugate D C B := by
  simp only [conjugate, Matrix.mul_add, Matrix.add_mul]

private theorem conjugate_sub (D C A B : Matrix Index Index ℂ) :
    conjugate D C (A - B) = conjugate D C A - conjugate D C B := by
  simp only [conjugate, Matrix.mul_sub, Matrix.sub_mul]

private theorem conjugate_mul (D C A B : Matrix Index Index ℂ) (hCD : C * D = 1) :
    conjugate D C A * conjugate D C B = conjugate D C (A * B) := by
  change (D * A * C) * (D * B * C) = D * (A * B) * C
  calc
    _ = D * A * (C * D) * B * C := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hCD, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private theorem partial_conjugate (D C : Matrix Index Index ℂ) (F : Point → Matrix Index Index ℂ) (x : Point)
    (hF : ∀ m c, AnalyticAt ℂ (fun y => F y m c) x) (a : Index) :
    «partial» a (fun y => conjugate D C (F y)) x = conjugate D C («partial» a F x) := by
  ext m c
  have he : (fun y => conjugate D C (F y) m c) =
      (fun y => ∑ p : Index, D m p * (∑ q : Index, C q c * F y p q)) := by
    funext y
    simp only [conjugate, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  change coordPartial a (fun y => conjugate D C (F y) m c) x = _
  rw [he, weighted_partial]
  · simp_rw [weighted_partial (fun q => C q c) (fun q => hF _ q) a]
    simp only [conjugate, «partial», Matrix.of_apply, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  · intro p
    exact Finset.analyticAt_fun_sum Finset.univ
      (fun q _ => analyticAt_const.fun_mul (hF p q))

private theorem weighted_analytic (C : Matrix Index Index ℂ) (F : Index → Point → Matrix Index Index ℂ) (x : Point)
    (hF : ∀ i m c, AnalyticAt ℂ (fun y => F i y m c) x) (b m c : Index) :
    AnalyticAt ℂ (fun y => weighted C F b y m c) x := by
  change AnalyticAt ℂ (fun y => ∑ i : Index, C i b * F i y m c) x
  exact Finset.analyticAt_fun_sum Finset.univ
    (fun i _ => analyticAt_const.fun_mul (hF i m c))

private theorem partial_weighted_comp (K : Point →L[ℂ] Point)
    (F : Index → Point → Matrix Index Index ℂ) (x : Point)
    (hF : ∀ i m c, AnalyticAt ℂ (fun y => F i y m c) (K x)) (a b : Index) :
    «partial» a (fun y => weighted (matrix K) F b (K y)) x =
      ∑ i : Index, ∑ j : Index,
        (matrix K i a * matrix K j b) • «partial» i (F j) (K x) := by
  ext m c
  change coordPartial a (fun y => weighted (matrix K) F b (K y) m c) x = _
  rw [coordPartial_comp K (weighted_analytic (matrix K) F (K x) hF b m c) a]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, «partial», Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  change matrix K i a * coordPartial i
    (fun y => ∑ j : Index, matrix K j b * F j y m c) (K x) = _
  rw [weighted_partial (fun j => matrix K j b) (fun j => hF j m c) i]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem connection_matrix (K : Point ≃L[ℂ] Point) (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0)
    (a : Index) :
    conn (metricPullback K.toContinuousLinearMap g) a x =
      conjugate (matrix K.symm.toContinuousLinearMap) (matrix K.toContinuousLinearMap)
        (weighted (matrix K.toContinuousLinearMap) (conn g) a (K x)) := by
  let C : Matrix Index Index ℂ := matrix K.toContinuousLinearMap
  let D : Matrix Index Index ℂ := matrix K.symm.toContinuousLinearMap
  ext m c
  have h := (actual_metric_inverse_connection_pullback K g x hg hd).2.2.2.2.1 a c m
  change connection (metricPullback K.toContinuousLinearMap g)
    (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x a c m = _
  rw [h]
  have hR : conjugate D C (weighted C (conn g) a (K x)) m c =
      ∑ j : Index, ∑ d : Index, ∑ i : Index,
        D m d * (C i a * connection g (ordinaryInverse g) (K x) i j d) * C j c := by
    simp only [conjugate, weighted, conn, Matrix.of_apply, Matrix.mul_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_comm
  change (∑ i : Index, C i a * (∑ j : Index, C j c *
    (∑ d : Index, D m d * connection g (ordinaryInverse g) (K x) i j d))) =
      conjugate D C (weighted C (conn g) a (K x)) m c
  rw [hR]
  calc
    _ = ∑ i : Index, ∑ j : Index, ∑ d : Index,
        C i a * (C j c * (D m d * connection g (ordinaryInverse g) (K x) i j d)) := by
      simp only [Finset.mul_sum]
    _ = ∑ j : Index, ∑ d : Index, ∑ i : Index,
        C i a * (C j c * (D m d * connection g (ordinaryInverse g) (K x) i j d)) :=
      (sum_rotate (fun j d i =>
        C i a * (C j c * (D m d * connection g (ordinaryInverse g) (K x) i j d)))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro i _
      ring

private theorem raised_formula (g : MetricField) (a b : Index) (x : Point) :
    raised g a b x = «partial» a (conn g b) x - «partial» b (conn g a) x +
      conn g a x * conn g b x - conn g b x * conn g a x := by
  ext m c
  simp only [raised, raisedCurvature, conn, «partial», Matrix.of_apply,
    Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_sub_distrib]
  ring

private theorem weighted_product (C : Matrix Index Index ℂ) (F : Index → Point → Matrix Index Index ℂ) (x : Point)
    (a b : Index) :
    weighted C F a x * weighted C F b x =
      ∑ i : Index, ∑ j : Index, (C i a * C j b) • (F i x * F j x) := by
  unfold weighted
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

private theorem weighted_curvature (K : Point →L[ℂ] Point) (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0)
    (a b : Index) :
    «partial» a (fun y => weighted (matrix K) (conn g) b (K y)) x -
      «partial» b (fun y => weighted (matrix K) (conn g) a (K y)) x +
      weighted (matrix K) (conn g) a (K x) * weighted (matrix K) (conn g) b (K x) -
      weighted (matrix K) (conn g) b (K x) * weighted (matrix K) (conn g) a (K x) =
      ∑ i : Index, ∑ j : Index, (matrix K i a * matrix K j b) • raised g i j (K x) := by
  have hF := fun i m c => conn_analytic g hg hd i c m
  rw [partial_weighted_comp K (conn g) x hF a b,
    partial_weighted_comp K (conn g) x hF b a,
    weighted_product, weighted_product]
  have hs (A : Index → Index → Matrix Index Index ℂ) :
      (∑ i : Index, ∑ j : Index, (matrix K i b * matrix K j a) • A i j) =
        ∑ i : Index, ∑ j : Index, (matrix K i a * matrix K j b) • A j i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  rw [hs (fun i j => «partial» i (conn g j) (K x)), hs (fun i j => conn g i (K x) * conn g j (K x))]
  simp_rw [raised_formula]
  simp only [smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

private theorem raised_pullback (K : Point ≃L[ℂ] Point) (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0)
    (a b : Index) :
    raised (metricPullback K.toContinuousLinearMap g) a b x =
      conjugate (matrix K.symm.toContinuousLinearMap) (matrix K.toContinuousLinearMap)
        (∑ i : Index, ∑ j : Index,
          (matrix K.toContinuousLinearMap i a * matrix K.toContinuousLinearMap j b) •
            raised g i j (K x)) := by
  let C := matrix K.toContinuousLinearMap
  let D := matrix K.symm.toContinuousLinearMap
  have hCD : C * D = 1 := (inverse_ids K).1
  have hNear := K.continuous.continuousAt.tendsto.eventually (metric_near g hg hd)
  have hB (a : Index) := connection_matrix K g x hg hd a
  have hD (a b : Index) :
      «partial» a (conn (metricPullback K.toContinuousLinearMap g) b) x =
        conjugate D C («partial» a (fun y => weighted C (conn g) b (K y)) x) := by
    have he : conn (metricPullback K.toContinuousLinearMap g) b =ᶠ[𝓝 x]
        (fun y => conjugate D C (weighted C (conn g) b (K y))) := by
      filter_upwards [hNear] with y hy
      exact connection_matrix K g y hy.1 hy.2 b
    have hp : «partial» a (conn (metricPullback K.toContinuousLinearMap g) b) x =
        «partial» a (fun y => conjugate D C (weighted C (conn g) b (K y))) x := by
      ext m c
      exact coord_congr (he.mono (fun y hy => congrArg (fun A : Matrix Index Index ℂ => A m c) hy)) a
    rw [hp, partial_conjugate]
    intro m c
    exact (weighted_analytic C (conn g) (K x)
      (fun i m c => conn_analytic g hg hd i c m) b m c).comp
        (f := (K : Point → Point)) (K.toContinuousLinearMap.analyticAt x)
  rw [raised_formula, hD a b, hD b a]
  simp_rw [hB]
  rw [conjugate_mul D C _ _ hCD, conjugate_mul D C _ _ hCD,
    ← conjugate_sub, ← conjugate_add, ← conjugate_sub]
  congr 1
  exact weighted_curvature K.toContinuousLinearMap g x hg hd a b

private theorem raised_components (K : Point ≃L[ℂ] Point) (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0)
    (a b c m : Index) :
    raisedCurvature (metricPullback K.toContinuousLinearMap g)
      (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x a b c m =
      ∑ i : Index, matrix K.toContinuousLinearMap i a *
        (∑ j : Index, matrix K.toContinuousLinearMap j b *
          (∑ e : Index, matrix K.symm.toContinuousLinearMap m e *
            (∑ d : Index, matrix K.toContinuousLinearMap d c *
              raisedCurvature g (ordinaryInverse g) (K x) i j d e))) := by
  let C : Matrix Index Index ℂ := matrix K.toContinuousLinearMap
  let D : Matrix Index Index ℂ := matrix K.symm.toContinuousLinearMap
  have he := congrArg (fun A : Matrix Index Index ℂ => A m c) (raised_pullback K g x hg hd a b)
  change raisedCurvature (metricPullback K.toContinuousLinearMap g)
    (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x a b c m = _ at he
  rw [he]
  change conjugate D C (∑ i : Index, ∑ j : Index,
    (C i a * C j b) • raised g i j (K x)) m c = _
  calc
    _ = ∑ d : Index, ∑ e : Index, ∑ i : Index, ∑ j : Index,
        D m e * ((C i a * C j b) * raisedCurvature g (ordinaryInverse g) (K x) i j d e) * C d c := by
      simp only [conjugate, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, raised, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      exact sum_rotate (fun i j e =>
        D m e * ((C i a * C j b) * raisedCurvature g (ordinaryInverse g) (K x) i j d e) * C d c)
    _ = ∑ i : Index, ∑ j : Index, ∑ d : Index, ∑ e : Index,
        D m e * ((C i a * C j b) * raisedCurvature g (ordinaryInverse g) (K x) i j d e) * C d c :=
      ConstantLinearCurvaturePullback.swap_pairs (fun d e i j =>
        D m e * ((C i a * C j b) * raisedCurvature g (ordinaryInverse g) (K x) i j d e) * C d c)
    _ = ∑ i : Index, ∑ j : Index, ∑ e : Index, ∑ d : Index,
        D m e * ((C i a * C j b) * raisedCurvature g (ordinaryInverse g) (K x) i j d e) * C d c := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = _ := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro d _
      ring

/-- ACTUAL nonlinear raised-curvature naturality in every ordered slot,
with its whole-neighborhood germ. The derivative of the LC identity is
taken only AFTER that identity has been established as a germ. -/
theorem actual_raised_curvature_pullback (K : Point ≃L[ℂ] Point)
    (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0) :
    (∀ a b c m, raisedCurvature (metricPullback K.toContinuousLinearMap g)
      (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x a b c m =
      ∑ i : Index, matrix K.toContinuousLinearMap i a *
        (∑ j : Index, matrix K.toContinuousLinearMap j b *
          (∑ e : Index, matrix K.symm.toContinuousLinearMap m e *
            (∑ d : Index, matrix K.toContinuousLinearMap d c *
              raisedCurvature g (ordinaryInverse g) (K x) i j d e)))) ∧
    ∀ᶠ y in 𝓝 x, ∀ a b c m,
      raisedCurvature (metricPullback K.toContinuousLinearMap g)
        (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) y a b c m =
      ∑ i : Index, matrix K.toContinuousLinearMap i a *
        (∑ j : Index, matrix K.toContinuousLinearMap j b *
          (∑ e : Index, matrix K.symm.toContinuousLinearMap m e *
            (∑ d : Index, matrix K.toContinuousLinearMap d c *
              raisedCurvature g (ordinaryInverse g) (K y) i j d e))) := by
  refine ⟨raised_components K g x hg hd, ?_⟩
  have hn := K.continuous.continuousAt.tendsto.eventually (metric_near g hg hd)
  filter_upwards [hn] with y hy
  exact raised_components K g y hy.1 hy.2

private theorem ricci_trace (g : MetricField) (x : Point) (hd : (g x).det ≠ 0)
    (b c : Index) :
    WaveMetricGeometry.ricci g (ordinaryInverse g) x b c =
      ∑ a : Index, raised g a b x a c := by
  have hIG : ordinaryInverse g x * g x = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)
  unfold WaveMetricGeometry.ricci curvature
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ m : Index, (∑ d : Index, ordinaryInverse g x a d * g x d m) *
        raisedCurvature g (ordinaryInverse g) x a b c m := by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = _ := by
      simp only [← Matrix.mul_apply, hIG, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, raised, Matrix.of_apply]
      simp

private theorem trace_conjugated (C D : Matrix Index Index ℂ) (hCD : C * D = 1)
    (R : Index → Index → Matrix Index Index ℂ) (b c : Index) :
    (∑ a : Index, conjugate D C
      (∑ i : Index, ∑ j : Index, (C i a * C j b) • R i j) a c) =
      (C.transpose * Matrix.of (fun j d => ∑ i : Index, R i j i d) * C) b c := by
  have hc (i j : Index) :
      (∑ a : Index, C i a * conjugate D C (R i j) a c) = (R i j * C) i c := by
    have hm : C * (D * R i j * C) = R i j * C := by
      calc
        _ = (C * D) * (R i j * C) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hCD, Matrix.one_mul]
    exact congrArg (fun A : Matrix Index Index ℂ => A i c) hm
  simp_rw [conjugate_sum, conjugate_smul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    _ = ∑ i : Index, ∑ j : Index, C j b *
        (∑ a : Index, C i a * conjugate D C (R i j) a c) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ = ∑ i : Index, ∑ j : Index, ∑ d : Index, C j b * R i j i d * C d c := by
      simp_rw [hc]
      simp only [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = _ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [sum_rotate]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]

private theorem ricci_matrix (K : Point ≃L[ℂ] Point) (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0) :
    Matrix.of (fun b c => WaveMetricGeometry.ricci
      (metricPullback K.toContinuousLinearMap g)
      (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x b c) =
      (matrix K.toContinuousLinearMap).transpose *
        Matrix.of (fun b c => WaveMetricGeometry.ricci g (ordinaryInverse g) (K x) b c) *
          matrix K.toContinuousLinearMap := by
  ext b c
  have hu := (actual_metric_inverse_connection_pullback K g x hg hd).2.2.1
  rw [Matrix.of_apply, ricci_trace _ x hu]
  simp_rw [raised_pullback K g x hg hd]
  rw [trace_conjugated _ _ (inverse_ids K).1]
  have ht : Matrix.of (fun j d => ∑ i : Index, raised g i j (K x) i d) =
      Matrix.of (fun j d => WaveMetricGeometry.ricci g (ordinaryInverse g) (K x) j d) := by
    ext j d
    exact (ricci_trace g (K x) hd j d).symm
  rw [ht]

/-- The Ricci contraction uses the actual inverse-times-metric identity.
No curvature symmetry, pair-swap or independent Ricci witness is used. -/
theorem actual_ricci_pullback (K : Point ≃L[ℂ] Point)
    (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0) :
    (∀ b c, WaveMetricGeometry.ricci (metricPullback K.toContinuousLinearMap g)
      (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x b c =
        ((matrix K.toContinuousLinearMap).transpose *
          Matrix.of (fun i j => WaveMetricGeometry.ricci g (ordinaryInverse g) (K x) i j) *
            matrix K.toContinuousLinearMap) b c) ∧
    ∀ᶠ y in 𝓝 x, ∀ b c,
      WaveMetricGeometry.ricci (metricPullback K.toContinuousLinearMap g)
        (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) y b c =
          ((matrix K.toContinuousLinearMap).transpose *
            Matrix.of (fun i j => WaveMetricGeometry.ricci g (ordinaryInverse g) (K y) i j) *
              matrix K.toContinuousLinearMap) b c := by
  constructor
  · intro b c
    exact congrArg (fun A : Matrix Index Index ℂ => A b c) (ricci_matrix K g x hg hd)
  · have hn := K.continuous.continuousAt.tendsto.eventually (metric_near g hg hd)
    filter_upwards [hn] with y hy b c
    exact congrArg (fun A : Matrix Index Index ℂ => A b c) (ricci_matrix K g y hy.1 hy.2)

private def lowered (g : MetricField) (a b : Index) (x : Point) : Matrix Index Index ℂ :=
  Matrix.of (fun d c => curvature g (ordinaryInverse g) x a b c d)

private theorem lowered_formula (g : MetricField) (a b : Index) (x : Point) :
    lowered g a b x = g x * raised g a b x := by
  ext d c
  rfl

private theorem lowered_pullback (K : Point ≃L[ℂ] Point) (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0)
    (a b : Index) :
    lowered (metricPullback K.toContinuousLinearMap g) a b x =
      (matrix K.toContinuousLinearMap).transpose *
        (∑ i : Index, ∑ j : Index,
          (matrix K.toContinuousLinearMap i a * matrix K.toContinuousLinearMap j b) •
            lowered g i j (K x)) * matrix K.toContinuousLinearMap := by
  let C := matrix K.toContinuousLinearMap
  let D := matrix K.symm.toContinuousLinearMap
  rw [lowered_formula, (actual_metric_inverse_connection_pullback K g x hg hd).1,
    raised_pullback K g x hg hd]
  change (C.transpose * g (K x) * C) *
    (D * (∑ i : Index, ∑ j : Index, (C i a * C j b) • raised g i j (K x)) * C) = _
  calc
    _ = C.transpose * g (K x) * (C * D) *
        (∑ i : Index, ∑ j : Index, (C i a * C j b) • raised g i j (K x)) * C := by
      simp only [Matrix.mul_assoc]
    _ = C.transpose *
        (∑ i : Index, ∑ j : Index,
          (C i a * C j b) • (g (K x) * raised g i j (K x))) * C := by
      rw [(inverse_ids K).1, Matrix.mul_one]
      simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.mul_assoc]
    _ = _ := by
      change C.transpose * (∑ i : Index, ∑ j : Index,
        (C i a * C j b) • (g (K x) * raised g i j (K x))) * C =
          C.transpose * (∑ i : Index, ∑ j : Index,
            (C i a * C j b) • lowered g i j (K x)) * C
      simp only [lowered_formula]

/-- Lower the SAME raised output with the SAME actual pulled metric.
The displayed matrices have row d and column c; no pair/slot exchange.
Expanding the two outer products gives the four covariant K factors. -/
theorem actual_lowered_curvature_pullback (K : Point ≃L[ℂ] Point)
    (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0) :
    (∀ a b c d, curvature (metricPullback K.toContinuousLinearMap g)
      (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x a b c d =
      ((matrix K.toContinuousLinearMap).transpose *
        (∑ i : Index, ∑ j : Index,
          (matrix K.toContinuousLinearMap i a * matrix K.toContinuousLinearMap j b) •
            Matrix.of (fun l k => curvature g (ordinaryInverse g) (K x) i j k l)) *
        matrix K.toContinuousLinearMap) d c) ∧
    ∀ᶠ y in 𝓝 x, ∀ a b c d,
      curvature (metricPullback K.toContinuousLinearMap g)
        (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) y a b c d =
      ((matrix K.toContinuousLinearMap).transpose *
        (∑ i : Index, ∑ j : Index,
          (matrix K.toContinuousLinearMap i a * matrix K.toContinuousLinearMap j b) •
            Matrix.of (fun l k => curvature g (ordinaryInverse g) (K y) i j k l)) *
        matrix K.toContinuousLinearMap) d c := by
  constructor
  · intro a b c d
    exact congrArg (fun A : Matrix Index Index ℂ => A d c) (lowered_pullback K g x hg hd a b)
  · have hn := K.continuous.continuousAt.tendsto.eventually (metric_near g hg hd)
    filter_upwards [hn] with y hy a b c d
    exact congrArg (fun A : Matrix Index Index ℂ => A d c) (lowered_pullback K g y hy.1 hy.2 a b)

private def ricciMat (g : MetricField) (x : Point) : Matrix Index Index ℂ :=
  Matrix.of (fun b c => WaveMetricGeometry.ricci g (ordinaryInverse g) x b c)

private theorem scalar_trace (g : MetricField) (x : Point) :
    WaveMetricGeometry.scalarCurvature g (ordinaryInverse g) x =
      Matrix.trace (ordinaryInverse g x * (ricciMat g x).transpose) := by
  simp only [WaveMetricGeometry.scalarCurvature, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, ricciMat, Matrix.of_apply]

private theorem scalar_pullback (K : Point ≃L[ℂ] Point) (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0) :
    WaveMetricGeometry.scalarCurvature (metricPullback K.toContinuousLinearMap g)
      (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x =
        WaveMetricGeometry.scalarCurvature g (ordinaryInverse g) (K x) := by
  let C := matrix K.toContinuousLinearMap
  let D := matrix K.symm.toContinuousLinearMap
  have hI := (actual_metric_inverse_connection_pullback K g x hg hd).2.1
  have hR : ricciMat (metricPullback K.toContinuousLinearMap g) x =
      C.transpose * ricciMat g (K x) * C := by
    simpa only [ricciMat] using! ricci_matrix K g x hg hd
  rw [scalar_trace, scalar_trace, hI, hR]
  change Matrix.trace ((D * ordinaryInverse g (K x) * D.transpose) *
    (C.transpose * ricciMat g (K x) * C).transpose) =
      Matrix.trace (ordinaryInverse g (K x) * (ricciMat g (K x)).transpose)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have ht : D.transpose * C.transpose = 1 := by
    rw [← Matrix.transpose_mul, (inverse_ids K).1, Matrix.transpose_one]
  calc
    _ = Matrix.trace (D * ordinaryInverse g (K x) * (D.transpose * C.transpose) *
        (ricciMat g (K x)).transpose * C) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((D * (ordinaryInverse g (K x) * (ricciMat g (K x)).transpose)) * C) := by
      rw [ht, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace (C * (D * (ordinaryInverse g (K x) * (ricciMat g (K x)).transpose))) :=
      Matrix.trace_mul_comm _ _
    _ = _ := by rw [← Matrix.mul_assoc C D, (inverse_ids K).1, Matrix.one_mul]

private theorem schouten_pullback (K : Point ≃L[ℂ] Point) (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0) :
    Matrix.of (fun b c => WaveMetricGeometry.schouten
      (metricPullback K.toContinuousLinearMap g)
      (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x b c) =
      (matrix K.toContinuousLinearMap).transpose *
        Matrix.of (fun b c => WaveMetricGeometry.schouten g (ordinaryInverse g) (K x) b c) *
          matrix K.toContinuousLinearMap := by
  have hP (h : MetricField) (z : Point) :
      Matrix.of (fun b c => WaveMetricGeometry.schouten h (ordinaryInverse h) z b c) =
        (1 / 2 : ℂ) • (ricciMat h z -
          (WaveMetricGeometry.scalarCurvature h (ordinaryInverse h) z / 6) • h z) := by
    ext b c
    simp only [Matrix.of_apply, WaveMetricGeometry.schouten, ricciMat,
      Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hR : ricciMat (metricPullback K.toContinuousLinearMap g) x =
      (matrix K.toContinuousLinearMap).transpose * ricciMat g (K x) *
        matrix K.toContinuousLinearMap := ricci_matrix K g x hg hd
  rw [hP (metricPullback K.toContinuousLinearMap g) x, hP g (K x), hR,
    scalar_pullback K g x hg hd, (actual_metric_inverse_connection_pullback K g x hg hd).1]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]

/-- Coordinate pullback leaves scalar curvature unchanged and transports
the ACTUAL Schouten two-tensor. This is not component dilation: there is
no extra s² factor and an Einstein constant is not rescaled. -/
theorem actual_scalar_schouten_pullback (K : Point ≃L[ℂ] Point)
    (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0) :
    (WaveMetricGeometry.scalarCurvature (metricPullback K.toContinuousLinearMap g)
      (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x =
        WaveMetricGeometry.scalarCurvature g (ordinaryInverse g) (K x)) ∧
    (∀ b c, WaveMetricGeometry.schouten (metricPullback K.toContinuousLinearMap g)
      (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x b c =
        ((matrix K.toContinuousLinearMap).transpose *
          Matrix.of (fun i j => WaveMetricGeometry.schouten g (ordinaryInverse g) (K x) i j) *
            matrix K.toContinuousLinearMap) b c) ∧
    ∀ᶠ y in 𝓝 x,
      WaveMetricGeometry.scalarCurvature (metricPullback K.toContinuousLinearMap g)
        (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) y =
          WaveMetricGeometry.scalarCurvature g (ordinaryInverse g) (K y) ∧
      ∀ b c, WaveMetricGeometry.schouten (metricPullback K.toContinuousLinearMap g)
        (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) y b c =
          ((matrix K.toContinuousLinearMap).transpose *
            Matrix.of (fun i j => WaveMetricGeometry.schouten g (ordinaryInverse g) (K y) i j) *
              matrix K.toContinuousLinearMap) b c := by
  refine ⟨scalar_pullback K g x hg hd, ?_, ?_⟩
  · intro b c
    exact congrArg (fun A : Matrix Index Index ℂ => A b c) (schouten_pullback K g x hg hd)
  · have hn := K.continuous.continuousAt.tendsto.eventually (metric_near g hg hd)
    filter_upwards [hn] with y hy
    refine ⟨scalar_pullback K g y hy.1 hy.2, ?_⟩
    intro b c
    exact congrArg (fun A : Matrix Index Index ℂ => A b c) (schouten_pullback K g y hy.1 hy.2)

private abbrev Slots := CoordinateCovariantJets.Slots
private abbrev Field := CoordinateCovariantJets.Field

private def field4 (R : Second) : (Slots 0 → Index) → ℂ :=
  ConstantLinearCurvaturePullback.tensorField R

private def productField (G P : Matrix Index Index ℂ) : (Slots 0 → Index) → ℂ := fun v =>
  G (v (.inr 0)) (v (.inr 1)) * P (v (.inr 2)) (v (.inr 3))

private theorem bilinear_component (C A : Matrix Index Index ℂ) (a b : Index) :
    (C.transpose * A * C) a b =
      ∑ i : Index, ∑ j : Index, C i a * C j b * A i j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem transform_product (C G P : Matrix Index Index ℂ) (v : Slots 0 → Index) :
    FrameContraction.transform (fun a i => C i a) (productField G P) v =
      (C.transpose * G * C) (v (.inr 0)) (v (.inr 1)) *
        (C.transpose * P * C) (v (.inr 2)) (v (.inr 3)) := by
  have hv := ConstantLinearCurvaturePullback.tuple4_of v
  conv_lhs => rw [← hv]
  change FrameContraction.transform (fun a i => C i a)
    (ConstantLinearCurvaturePullback.tensorField (fun i j k l => G i j * P k l))
      (ConstantLinearCurvaturePullback.tuple4 _ _ _ _) = _
  rw [ConstantLinearCurvaturePullback.transform_four,
    bilinear_component C G, bilinear_component C P, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem lowered_four_component (C : Matrix Index Index ℂ) (R : Second)
    (a b c d : Index) :
    (C.transpose * (∑ i : Index, ∑ j : Index, (C i a * C j b) •
      Matrix.of (fun l k => R i j k l)) * C) d c =
        ∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          C i a * C j b * C k c * C l d * R i j k l := by
  calc
    _ = ∑ k : Index, ∑ l : Index, ∑ i : Index, ∑ j : Index,
        C l d * ((C i a * C j b) * R i j k l) * C k c := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      exact sum_rotate (fun i j l =>
        C l d * ((C i a * C j b) * R i j k l) * C k c)
    _ = ∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
        C l d * ((C i a * C j b) * R i j k l) * C k c :=
      ConstantLinearCurvaturePullback.swap_pairs (fun k l i j =>
        C l d * ((C i a * C j b) * R i j k l) * C k c)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      ring

private theorem curvature_field_pullback (K : Point ≃L[ℂ] Point)
    (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0)
    (v : Slots 0 → Index) :
    field4 (curvature (metricPullback K.toContinuousLinearMap g)
      (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x) v =
      FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
        (field4 (curvature g (ordinaryInverse g) (K x))) v := by
  let C : Matrix Index Index ℂ := matrix K.toContinuousLinearMap
  have hframe : (fun a => K (Pi.single a (1 : ℂ))) = (fun a i => C i a) := by
    funext a i
    rfl
  have h := (actual_lowered_curvature_pullback K g x hg hd).1
    (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  change field4 (curvature (metricPullback K.toContinuousLinearMap g)
    (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x) v = _ at h
  rw [h, hframe]
  change (C.transpose * (∑ i : Index, ∑ j : Index,
    (C i (v (.inr 0)) * C j (v (.inr 1))) •
      Matrix.of (fun l k => curvature g (ordinaryInverse g) (K x) i j k l)) * C)
        (v (.inr 3)) (v (.inr 2)) = _
  rw [lowered_four_component]
  have ht := ConstantLinearCurvaturePullback.transform_four (fun a i => C i a)
    (curvature g (ordinaryInverse g) (K x))
      (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
  have hv := ConstantLinearCurvaturePullback.tuple4_of v
  rw [hv] at ht
  simpa only [field4] using! ht.symm

private theorem weyl_field_pullback (K : Point ≃L[ℂ] Point)
    (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0)
    (v : Slots 0 → Index) :
    CoordinateCovariantJets.weylField (metricPullback K.toContinuousLinearMap g)
      (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x v =
      FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
        (CoordinateCovariantJets.weylField g (ordinaryInverse g) (K x)) v := by
  let C := matrix K.toContinuousLinearMap
  let P : Matrix Index Index ℂ := Matrix.of (fun b c => WaveMetricGeometry.schouten g (ordinaryInverse g) (K x) b c)
  let GP : MetricField := metricPullback K.toContinuousLinearMap g
  let PP : Matrix Index Index ℂ := Matrix.of (fun b c => WaveMetricGeometry.schouten GP (ordinaryInverse GP) x b c)
  have hG : GP x = C.transpose * g (K x) * C :=
    (actual_metric_inverse_connection_pullback K g x hg hd).1
  have hP : PP = C.transpose * P * C := schouten_pullback K g x hg hd
  have hProduct (p : Equiv.Perm (Fin 4)) :
      FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
        (fun w => productField (g (K x)) P
          (w ∘ ConstantLinearCurvaturePullback.slotsPerm p)) v =
      productField (GP x) PP (v ∘ ConstantLinearCurvaturePullback.slotsPerm p) := by
    have hframe : (fun a => K (Pi.single a (1 : ℂ))) = (fun a i => C i a) := by
      funext a i
      rfl
    rw [hframe, ConstantLinearCurvaturePullback.transform_perm,
      transform_product, ← hG, ← hP]
    rfl
  have hT : FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
      (CoordinateCovariantJets.weylField g (ordinaryInverse g) (K x)) v =
      FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
        (field4 (curvature g (ordinaryInverse g) (K x))) v -
      FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
        (fun w => productField (g (K x)) P
          (w ∘ ConstantLinearCurvaturePullback.slotsPerm ConstantLinearCurvaturePullback.p3)) v +
      FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
        (fun w => productField (g (K x)) P
          (w ∘ ConstantLinearCurvaturePullback.slotsPerm ConstantLinearCurvaturePullback.p2)) v +
      FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
        (fun w => productField (g (K x)) P
          (w ∘ ConstantLinearCurvaturePullback.slotsPerm ConstantLinearCurvaturePullback.p1)) v -
      FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
        (fun w => productField (g (K x)) P
          (w ∘ ConstantLinearCurvaturePullback.slotsPerm ConstantLinearCurvaturePullback.p4)) v := by
    unfold FrameContraction.transform
    have hTerm (w : Slots 0 → Index) :
        CoordinateCovariantJets.weylField g (ordinaryInverse g) (K x) w =
        field4 (curvature g (ordinaryInverse g) (K x)) w -
          productField (g (K x)) P (w ∘ ConstantLinearCurvaturePullback.slotsPerm ConstantLinearCurvaturePullback.p3) +
          productField (g (K x)) P (w ∘ ConstantLinearCurvaturePullback.slotsPerm ConstantLinearCurvaturePullback.p2) +
          productField (g (K x)) P (w ∘ ConstantLinearCurvaturePullback.slotsPerm ConstantLinearCurvaturePullback.p1) -
          productField (g (K x)) P (w ∘ ConstantLinearCurvaturePullback.slotsPerm ConstantLinearCurvaturePullback.p4) := rfl
    simp_rw [hTerm]
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← curvature_field_pullback K g x hg hd v, hProduct, hProduct, hProduct, hProduct] at hT
  exact hT.symm

/-- SAME actual Weyl, ALL four ordered curvature slots. The four
Schouten products are transported by their actual slot permutations. -/
theorem actual_weyl_pullback (K : Point ≃L[ℂ] Point)
    (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0) :
    (∀ v : CoordinateCovariantJets.Slots 0 → Index,
      CoordinateCovariantJets.weylField (metricPullback K.toContinuousLinearMap g)
        (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x v =
        FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
          (CoordinateCovariantJets.weylField g (ordinaryInverse g) (K x)) v) ∧
    ∀ᶠ y in 𝓝 x, ∀ v : CoordinateCovariantJets.Slots 0 → Index,
      CoordinateCovariantJets.weylField (metricPullback K.toContinuousLinearMap g)
        (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) y v =
        FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
          (CoordinateCovariantJets.weylField g (ordinaryInverse g) (K y)) v := by
  refine ⟨weyl_field_pullback K g x hg hd, ?_⟩
  have hn := K.continuous.continuousAt.tendsto.eventually (metric_near g hg hd)
  filter_upwards [hn] with y hy
  exact weyl_field_pullback K g y hy.1 hy.2

private def insertAt {S : Type*} [DecidableEq S] (s : S) (j : Index)
    (w : {t : S // t ≠ s} → Index) (t : S) : Index :=
  if h : t = s then j else w ⟨t, h⟩

private def splitAt {S : Type*} [DecidableEq S] (s : S) :
    (S → Index) ≃ Index × ({t : S // t ≠ s} → Index) where
  toFun w := (w s, fun t => w t)
  invFun p := insertAt s p.1 p.2
  left_inv w := by
    funext t
    by_cases h : t = s
    · subst t; simp [insertAt]
    · simp [insertAt, h]
  right_inv p := by
    apply Prod.ext
    · simp [insertAt]
    · funext t
      simp [insertAt, t.property]

private theorem update_insert {S : Type*} [DecidableEq S] (s : S) (i j : Index)
    (w : {t : S // t ≠ s} → Index) :
    Function.update (insertAt s i w) s j = insertAt s j w := by
  funext t
  by_cases h : t = s
  · subst t
    rw [Function.update_self]
    simp [insertAt]
  · rw [Function.update_of_ne h]
    simp only [insertAt, dite_eq_right h]

private theorem insert_same {S : Type*} [DecidableEq S] (s : S) (j : Index)
    (w : {t : S // t ≠ s} → Index) : insertAt s j w s = j := by
  simp [insertAt]

private theorem transform_split {r : ℕ} (C : Matrix Index Index ℂ) (F : (Slots r → Index) → ℂ)
    (v : Slots r → Index) (s : Slots r) :
    FrameContraction.transform (fun a i => C i a) F v =
      ∑ w : {t : Slots r // t ≠ s} → Index,
        (∏ t : {t : Slots r // t ≠ s}, C (w t) (v t)) *
          (∑ j : Index, C j (v s) * F (insertAt s j w)) := by
  have he := ((splitAt s).symm.sum_comp (fun w : Slots r → Index =>
    (∏ t : Slots r, C (w t) (v t)) * F w)).symm
  change FrameContraction.transform (fun a i => C i a) F v = _
  unfold FrameContraction.transform
  rw [he, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (∏ t : Slots r, C (insertAt s j w t) (v t)) * F (insertAt s j w) = _
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ s]
  have hrest :
      (∏ t : {t : Slots r // t ≠ s}, C (insertAt s j w t) (v t)) =
        ∏ t : {t : Slots r // t ≠ s}, C (w t) (v t) := by
    apply Finset.prod_congr rfl
    intro t _
    simp [insertAt, t.property]
  rw [insert_same, hrest]
  ring

/-- Pure finite-dimensional intertwining,not a geometric witness. -/
private theorem vector_intertwining (C : Matrix Index Index ℂ) (q Q : Index → Index → ℂ)
    (hq : ∀ c j, (∑ m : Index, C j m * q c m) = ∑ d : Index, C d c * Q d j)
    (c : Index) (F : Index → ℂ) :
    (∑ m : Index, q c m * (∑ j : Index, C j m * F j)) =
      ∑ d : Index, C d c * (∑ j : Index, Q d j * F j) := by
  calc
    _ = ∑ j : Index, (∑ m : Index, C j m * q c m) * F j := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro m _
      ring
    _ = ∑ j : Index, ∑ d : Index, C d c * Q d j * F j := by
      simp_rw [hq, Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro j _
      ring

private theorem transform_slot_intertwining {r : ℕ} (C : Matrix Index Index ℂ)
    (q Q : Index → Index → ℂ)
    (hq : ∀ c j, (∑ m : Index, C j m * q c m) = ∑ d : Index, C d c * Q d j)
    (F : (Slots r → Index) → ℂ) (v : Slots r → Index) (s : Slots r) :
    (∑ m : Index, q (v s) m * FrameContraction.transform (fun a i => C i a)
      F (Function.update v s m)) =
    FrameContraction.transform (fun a i => C i a)
      (fun w => ∑ j : Index, Q (w s) j * F (Function.update w s j)) v := by
  simp_rw [transform_split C F _ s]
  rw [transform_split C _ v s]
  simp only [Function.update_self]
  have hr (m : Index) (w : {t : Slots r // t ≠ s} → Index) :
      (∏ t : {t : Slots r // t ≠ s}, C (w t) (Function.update v s m t)) =
        ∏ t : {t : Slots r // t ≠ s}, C (w t) (v t) := by
    apply Finset.prod_congr rfl
    intro t _
    rw [Function.update_of_ne t.property]
  simp_rw [hr, insert_same, update_insert]
  calc
    _ = ∑ w : {t : Slots r // t ≠ s} → Index,
        (∏ t : {t : Slots r // t ≠ s}, C (w t) (v t)) *
          (∑ m : Index, q (v s) m * (∑ j : Index, C j m * F (insertAt s j w))) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      exact congrArg (fun z : ℂ =>
        (∏ t : {t : Slots r // t ≠ s}, C (w t) (v t)) * z)
        (vector_intertwining C q Q hq (v s) (fun j => F (insertAt s j w)))

private theorem transform_sum {r : ℕ} {I : Type*} [Fintype I]
    (C : Matrix Index Index ℂ) (F : I → (Slots r → Index) → ℂ) (v : Slots r → Index) :
    FrameContraction.transform (fun a i => C i a) (fun w => ∑ i : I, F i w) v =
      ∑ i : I, FrameContraction.transform (fun a i => C i a) (F i) v := by
  simp only [FrameContraction.transform, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem transform_smul {r : ℕ} (C : Matrix Index Index ℂ) (z : ℂ)
    (F : (Slots r → Index) → ℂ) (v : Slots r → Index) :
    FrameContraction.transform (fun a i => C i a) (fun w => z * F w) v =
      z * FrameContraction.transform (fun a i => C i a) F v := by
  unfold FrameContraction.transform
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

private theorem fresh_transform {r : ℕ} (C : Matrix Index Index ℂ)
    (F : Index → (Slots r → Index) → ℂ) (v : Slots (r + 1) → Index) :
    FrameContraction.transform (fun a i => C i a)
      (fun w => F (w (.inl 0)) (CoordinateCovariantJets.tail w)) v =
      ∑ i : Index, C i (v (.inl 0)) * FrameContraction.transform (fun a i => C i a)
        (F i) (CoordinateCovariantJets.tail v) := by
  let A : Index → Point := fun a i => C i a
  change FrameContraction.transform A
    (fun w => F (w (.inl 0)) (CoordinateCovariantJets.tail w)) v =
      ∑ i : Index, A (v (.inl 0)) i *
        FrameContraction.transform A (F i) (CoordinateCovariantJets.tail v)
  unfold FrameContraction.transform
  calc
    _ = ∑ p : Index × (Slots r → Index),
        (∏ s : Slots (r + 1), A (v s)
          (ConstantLinearCoordinatePullback.slotCons p.1 p.2 s)) * F p.1 p.2 := by
      have he := (ConstantLinearCoordinatePullback.splitEquiv r).symm.sum_comp
        (fun w : Slots (r + 1) → Index =>
          (∏ s : Slots (r + 1), A (v s) (w s)) *
            F (w (.inl 0)) (CoordinateCovariantJets.tail w))
      change (∑ p : Index × (Slots r → Index),
        (∏ s : Slots (r + 1), A (v s)
          (ConstantLinearCoordinatePullback.slotCons p.1 p.2 s)) *
            F (ConstantLinearCoordinatePullback.slotCons p.1 p.2 (.inl 0))
              (CoordinateCovariantJets.tail
                (ConstantLinearCoordinatePullback.slotCons p.1 p.2))) = _ at he
      simpa only [ConstantLinearCoordinatePullback.slotCons_head,
        ConstantLinearCoordinatePullback.slotCons_tail] using! he.symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      change (∏ s : Slots (r + 1), A (v s)
        (ConstantLinearCoordinatePullback.slotCons i w s)) * F i w = _
      rw [ConstantLinearCoordinatePullback.split_product A v i w]
      ring

private theorem connection_intertwining (K : Point ≃L[ℂ] Point)
    (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0)
    (a c j : Index) :
    (∑ m : Index, matrix K.toContinuousLinearMap j m *
      connection (metricPullback K.toContinuousLinearMap g)
        (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x a c m) =
      ∑ d : Index, matrix K.toContinuousLinearMap d c *
        (∑ i : Index, matrix K.toContinuousLinearMap i a *
          connection g (ordinaryInverse g) (K x) i d j) := by
  let C := matrix K.toContinuousLinearMap
  let D := matrix K.symm.toContinuousLinearMap
  calc
    _ = (C * conn (metricPullback K.toContinuousLinearMap g) a x) j c := rfl
    _ = (weighted C (conn g) a (K x) * C) j c := by
      rw [connection_matrix K g x hg hd a]
      have hm : C * (D * weighted C (conn g) a (K x) * C) =
          weighted C (conn g) a (K x) * C := by
        calc
          _ = (C * D) * (weighted C (conn g) a (K x) * C) := by
            simp only [Matrix.mul_assoc]
          _ = _ := by rw [(inverse_ids K).1, Matrix.one_mul]
      exact congrArg (fun A : Matrix Index Index ℂ => A j c) hm
    _ = _ := by
      simp only [Matrix.mul_apply, weighted, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, conn, Matrix.of_apply]
      apply Finset.sum_congr rfl
      intro d _
      ring

private def correction {r : ℕ} (g : MetricField) (F : (Slots r → Index) → ℂ)
    (a : Index) (x : Point) (v : Slots r → Index) : ℂ :=
  ∑ s : Slots r, ∑ m : Index,
    connection g (ordinaryInverse g) x a (v s) m * F (Function.update v s m)

private theorem correction_pullback {r : ℕ} (K : Point ≃L[ℂ] Point)
    (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0)
    (F : (Slots r → Index) → ℂ) (a : Index) (v : Slots r → Index) :
    correction (metricPullback K.toContinuousLinearMap g)
      (FrameContraction.transform (fun i => K (Pi.single i (1 : ℂ))) F) a x v =
      ∑ i : Index, matrix K.toContinuousLinearMap i a *
        FrameContraction.transform (fun i => K (Pi.single i (1 : ℂ)))
          (correction g F i (K x)) v := by
  let C := matrix K.toContinuousLinearMap
  have hs (s : Slots r) :
      (∑ m : Index, connection (metricPullback K.toContinuousLinearMap g)
        (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x a (v s) m *
          FrameContraction.transform (fun a i => C i a) F (Function.update v s m)) =
      ∑ i : Index, C i a * FrameContraction.transform (fun a i => C i a)
        (fun w => ∑ j : Index, connection g (ordinaryInverse g) (K x) i (w s) j *
          F (Function.update w s j)) v := by
    rw [transform_slot_intertwining C _ _ (connection_intertwining K g x hg hd a)]
    have he : (fun w : Slots r → Index => ∑ j : Index,
        (∑ i : Index, C i a * connection g (ordinaryInverse g) (K x) i (w s) j) *
          F (Function.update w s j)) =
      (fun w => ∑ i : Index, C i a * (∑ j : Index,
        connection g (ordinaryInverse g) (K x) i (w s) j * F (Function.update w s j))) := by
      funext w
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he, transform_sum]
    simp_rw [transform_smul]
  change (∑ s : Slots r, ∑ m : Index, connection (metricPullback K.toContinuousLinearMap g)
    (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) x a (v s) m *
      FrameContraction.transform (fun a i => C i a) F (Function.update v s m)) = _
  simp_rw [hs]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  congr 1
  rw [← transform_sum]
  rfl

private theorem step_pullback {r : ℕ} (K : Point ≃L[ℂ] Point)
    (g : MetricField) (F : Field r) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0)
    (hF : ∀ v, AnalyticAt ℂ (fun y => F y v) (K x)) (v : Slots (r + 1) → Index) :
    CoordinateCovariantJets.step (metricPullback K.toContinuousLinearMap g)
      (ordinaryInverse (metricPullback K.toContinuousLinearMap g))
      (fun y => FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ))) (F (K y))) x v =
    FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
      (CoordinateCovariantJets.step g (ordinaryInverse g) F (K x)) v := by
  change CoordinateCovariantJets.partialStep
    (fun y => FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ))) (F (K y))) x v -
      correction (metricPullback K.toContinuousLinearMap g)
        (FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ))) (F (K x)))
          (v (.inl 0)) x (CoordinateCovariantJets.tail v) = _
  have hp : CoordinateCovariantJets.partialStep
      (fun y => FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ))) (F (K y))) x v =
        FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
          (CoordinateCovariantJets.partialStep F (K x)) v := by
    simpa only using! (partialStep_pullback K.toContinuousLinearMap F x hF v)
  rw [hp, correction_pullback K g x hg hd]
  have hc : FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
      (fun w => correction g (F (K x)) (w (.inl 0)) (K x)
        (CoordinateCovariantJets.tail w)) v =
        ∑ i : Index, matrix K.toContinuousLinearMap i (v (.inl 0)) *
          FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
            (correction g (F (K x)) i (K x)) (CoordinateCovariantJets.tail v) := by
    simpa only [matrix, Matrix.of_apply] using!
      fresh_transform (matrix K.toContinuousLinearMap)
        (fun i => correction g (F (K x)) i (K x)) v
  rw [← hc]
  simp only [CoordinateCovariantJets.step, CoordinateCovariantJets.partialStep,
    correction, FrameContraction.transform, mul_sub, Finset.sum_sub_distrib]

private theorem native_pullback (K : Point ≃L[ℂ] Point) (g : MetricField) :
    ∀ (k : ℕ) (x : Point)
      (_hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x))
      (_hd : (g (K x)).det ≠ 0) (v : Slots k → Index),
      CoordinateCovariantJets.nativeJet (metricPullback K.toContinuousLinearMap g)
        (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) k x v =
      FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
        (CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k (K x)) v := by
  intro k
  induction k with
  | zero => intro x hg hd v; exact weyl_field_pullback K g x hg hd v
  | succ k ih =>
      intro x hg hd v
      have hn := K.continuous.continuousAt.tendsto.eventually (metric_near g hg hd)
      have he : CoordinateCovariantJets.nativeJet (metricPullback K.toContinuousLinearMap g)
          (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) k =ᶠ[𝓝 x]
          (fun y => FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
            (CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k (K y))) := by
        filter_upwards [hn] with y hy
        exact funext (fun w => ih y hy.1 hy.2 w)
      have hdF := coord_congr
        (he.mono (fun y hy => congrFun hy (CoordinateCovariantJets.tail v))) (v (.inl 0))
      have hvF := ih x hg hd
      rw [CoordinateCovariantJets.nativeJet_succ, CoordinateCovariantJets.nativeJet_succ]
      change coordPartial (v (.inl 0)) (fun y =>
          CoordinateCovariantJets.nativeJet (metricPullback K.toContinuousLinearMap g)
            (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) k y
              (CoordinateCovariantJets.tail v)) x - _ = _
      rw [hdF]
      simp_rw [show ∀ w, CoordinateCovariantJets.nativeJet (metricPullback K.toContinuousLinearMap g)
          (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) k x w =
          FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
            (CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k (K x)) w from
        hvF]
      exact step_pullback K g (CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k)
        x hg hd ((CoordinateMetricDilationCurvature.analyticAt_ordinary_geometry g (K x) hg hd).2.2.2 k) v

/-- ALL ordered native slots and every k,for the SAME metric and K.
The induction hypothesis is first made into a whole-neighborhood germ;
only then is the actual coordinate derivative taken. No common radius
in all k and no supplied native/connection/naturality witness. -/
theorem actual_nativeJet_pullback (K : Point ≃L[ℂ] Point)
    (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0) :
    (∀ (k : ℕ) (v : CoordinateCovariantJets.Slots k → Index),
      CoordinateCovariantJets.nativeJet (metricPullback K.toContinuousLinearMap g)
        (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) k x v =
      FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
        (CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k (K x)) v) ∧
    ∀ k : ℕ, ∀ᶠ y in 𝓝 x, ∀ v : CoordinateCovariantJets.Slots k → Index,
      CoordinateCovariantJets.nativeJet (metricPullback K.toContinuousLinearMap g)
        (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) k y v =
      FrameContraction.transform (fun a => K (Pi.single a (1 : ℂ)))
        (CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k (K y)) v := by
  refine ⟨fun k => native_pullback K g k x hg hd, ?_⟩
  intro k
  have hn := K.continuous.continuousAt.tendsto.eventually (metric_near g hg hd)
  filter_upwards [hn] with y hy
  exact native_pullback K g k y hy.1 hy.2

end ProjectiveTwistorEinsteinGerms.ActualConstantLinearCurvaturePullback


namespace ProjectiveTwistorEinsteinGerms.ActualConstantLinearFramedReadouts

open FixedTangent PlaneWaves CoordinateFields CoordinateMetricNegation
open ConstantLinearCoordinatePullback ActualConstantLinearMetricPullback
open ActualConstantLinearCurvaturePullback OrderZeroCurvature
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- Actual finite Cauchy product for ALL slots. This is not a supplied
tensor-composition law;its product-of-sums expansion is proved below. -/
theorem transform_composition {k : ℕ} (A B : Index → Point)
    (F : (CoordinateCovariantJets.Slots k → Index) → ℂ)
    (v : CoordinateCovariantJets.Slots k → Index) :
    FrameContraction.transform B (FrameContraction.transform A F) v =
      FrameContraction.transform (fun i j => ∑ b : Index, B i b * A b j) F v := by
  unfold FrameContraction.transform
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  have hProd :
      (∑ w : CoordinateCovariantJets.Slots k → Index,
        ∏ s : CoordinateCovariantJets.Slots k, B (v s) (w s) * A (w s) (z s)) =
      ∏ s : CoordinateCovariantJets.Slots k,
        ∑ b : Index, B (v s) b * A b (z s) :=
    (Fintype.prod_sum (fun s : CoordinateCovariantJets.Slots k =>
      fun b : Index => B (v s) b * A b (z s))).symm
  calc
    _ = (∑ w : CoordinateCovariantJets.Slots k → Index,
        ∏ s : CoordinateCovariantJets.Slots k, B (v s) (w s) * A (w s) (z s)) * F z := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by rw [hProd]

/-- The actual ordinary-inverse Ricci equation is transported as a
whole-neighborhood germ. Coordinate pullback leaves lambda UNCHANGED. -/
theorem einstein_pullback_germ (K : Point ≃L[ℂ] Point)
    (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0)
    (lambda : ℂ)
    (hEinstein : ∀ᶠ y in 𝓝 (K x), ∀ a b,
      WaveMetricGeometry.ricci g (ordinaryInverse g) y a b = lambda * g y a b) :
    ∀ᶠ y in 𝓝 x, ∀ a b,
      WaveMetricGeometry.ricci (metricPullback K.toContinuousLinearMap g)
        (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) y a b =
          lambda * metricPullback K.toContinuousLinearMap g y a b := by
  have hRicci := (actual_ricci_pullback K g x hg hd).2
  have hE := K.continuous.continuousAt.tendsto.eventually hEinstein
  filter_upwards [hRicci, hE] with y hyR hyE a b
  have hM : Matrix.of (fun i j => WaveMetricGeometry.ricci g (ordinaryInverse g) (K y) i j) =
      lambda • g (K y) := by
    ext i j
    simpa only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] using hyE i j
  rw [hyR a b, hM, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  have hMetric : metricPullback K.toContinuousLinearMap g y a b =
      ((matrix K.toContinuousLinearMap).transpose * g (K y) * matrix K.toContinuousLinearMap) a b :=
    congrArg (fun M : Matrix Index Index ℂ => M a b)
      (ActualConstantLinearMetricPullback.metric_matrix K.toContinuousLinearMap g y)
  exact congrArg (fun z : ℂ => lambda * z) hMetric.symm

/-- Actual native tensor after contraction with the supplied labelled
vector frame;both derivative and curvature slots use this SAME frame. -/
def tensor (g : MetricField) (frame : Index → Point) (x : Point)
    (k : ℕ) (D : Fin k → Index) : Tensor := fun a b c d =>
  FrameContraction.transform frame
    (CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k x)
    (Sum.elim D ![a, b, c, d])

/-- The original -1/4 epsilon contraction,without a new normalization. -/
def plusArray (g : MetricField) (frame : Index → Point) (x : Point)
    (k : ℕ) : HighestSpinor.Array k := fun u p =>
  readPlus (tensor g frame x k (fun i => (u (.inl i), p i)))
    (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))

/-- Original minus derivative factors:(p_i,u_i),not the plus pairing. -/
def minusArray (g : MetricField) (frame : Index → Point) (x : Point)
    (k : ℕ) : HighestSpinor.Array k := fun u p =>
  readMinus (tensor g frame x k (fun i => (p i, u (.inl i))))
    (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))

def plusRecords (N : ℕ) (g : MetricField) (frame : Index → Point)
    (x : Point) : SelectedWaveReadouts.Records N :=
  fun k => HighestSpinor.record (HighestSpinor.average (plusArray g frame x k.val))

/-- Computational records keep the common (k+4,k) index order.
The original FreeMinus factor order is returned separately below. -/
def minusRecords (N : ℕ) (g : MetricField) (frame : Index → Point)
    (x : Point) : SelectedWaveReadouts.Records N :=
  fun k => HighestSpinor.record (HighestSpinor.average (minusArray g frame x k.val))

private theorem basis_expand (x : Point) :
    x = ∑ j : Index, x j • (Pi.single j (1 : ℂ) : Point) := by
  funext i
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]

private theorem linear_frame_matrix (K : Point →L[ℂ] Point) (frame : Index → Point) :
    (fun i j => ∑ b : Index, frame i b * K (Pi.single b (1 : ℂ)) j) =
      fun i => K (frame i) := by
  funext i j
  have hb := congrArg (fun x : Point => K x j) (basis_expand (frame i))
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using! hb.symm

private theorem framed_native (K : Point ≃L[ℂ] Point) (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0)
    (Ft Fs : Index → Point) (hframes : ∀ i, K (Ft i) = Fs i)
    (k : ℕ) (v : CoordinateCovariantJets.Slots k → Index) :
    FrameContraction.transform Ft
      (CoordinateCovariantJets.nativeJet (metricPullback K.toContinuousLinearMap g)
        (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) k x) v =
      FrameContraction.transform Fs
        (CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k (K x)) v := by
  have hN := funext ((actual_nativeJet_pullback K g x hg hd).1 k)
  have hF : (fun i => K (Ft i)) = Fs := funext hframes
  rw [hN, transform_composition]
  have hLinear : (fun i j => ∑ b : Index, Ft i b * K (Pi.single b (1 : ℂ)) j) =
      (fun i => K (Ft i)) := linear_frame_matrix K.toContinuousLinearMap Ft
  have hCombined : (fun i j => ∑ b : Index, Ft i b * K (Pi.single b (1 : ℂ)) j) = Fs :=
    hLinear.trans hF
  exact congrArg (fun F : Index → Point => FrameContraction.transform F
    (CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k (K x)) v) hCombined

/-- Generic given-vector-frame transport. The frame relation is an
EXPLICIT generic hypothesis,not an inferred full-spin lift or a finished
N-only/given-full-mark endpoint. No projection/order/factorial is changed. -/
theorem framed_native_and_readouts_pullback (K : Point ≃L[ℂ] Point)
    (g : MetricField) (x : Point)
    (hg : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (K x)) (hd : (g (K x)).det ≠ 0)
    (Ft Fs : Index → Point) (hframes : ∀ i, K (Ft i) = Fs i) :
    (∀ (k : ℕ) (v : CoordinateCovariantJets.Slots k → Index),
      FrameContraction.transform Ft
        (CoordinateCovariantJets.nativeJet (metricPullback K.toContinuousLinearMap g)
          (ordinaryInverse (metricPullback K.toContinuousLinearMap g)) k x) v =
        FrameContraction.transform Fs
          (CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k (K x)) v) ∧
    (∀ k : ℕ,
      plusArray (metricPullback K.toContinuousLinearMap g) Ft x k = plusArray g Fs (K x) k ∧
      minusArray (metricPullback K.toContinuousLinearMap g) Ft x k = minusArray g Fs (K x) k) ∧
    (∀ k : ℕ,
      HighestSpinor.average (plusArray (metricPullback K.toContinuousLinearMap g) Ft x k) =
        HighestSpinor.average (plusArray g Fs (K x) k) ∧
      HighestSpinor.average (minusArray (metricPullback K.toContinuousLinearMap g) Ft x k) =
        HighestSpinor.average (minusArray g Fs (K x) k)) ∧
    (∀ k : ℕ,
      HighestSpinor.plusProjection (plusArray (metricPullback K.toContinuousLinearMap g) Ft x k) =
        HighestSpinor.plusProjection (plusArray g Fs (K x) k) ∧
      HighestSpinor.minusProjection (minusArray (metricPullback K.toContinuousLinearMap g) Ft x k) =
        HighestSpinor.minusProjection (minusArray g Fs (K x) k)) ∧
    ∀ N : ℕ,
      plusRecords N (metricPullback K.toContinuousLinearMap g) Ft x = plusRecords N g Fs (K x) ∧
      minusRecords N (metricPullback K.toContinuousLinearMap g) Ft x = minusRecords N g Fs (K x) := by
  have hN := framed_native K g x hg hd Ft Fs hframes
  have hT (k : ℕ) (D : Fin k → Index) :
      tensor (metricPullback K.toContinuousLinearMap g) Ft x k D = tensor g Fs (K x) k D := by
    funext a b c d
    exact hN k (Sum.elim D ![a, b, c, d])
  have hP (k : ℕ) : plusArray (metricPullback K.toContinuousLinearMap g) Ft x k =
      plusArray g Fs (K x) k := by
    funext u p
    exact congrArg (fun T : Tensor => readPlus T
      (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3)))
      (hT k (fun i => (u (.inl i), p i)))
  have hM (k : ℕ) : minusArray (metricPullback K.toContinuousLinearMap g) Ft x k =
      minusArray g Fs (K x) k := by
    funext u p
    exact congrArg (fun T : Tensor => readMinus T
      (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3)))
      (hT k (fun i => (p i, u (.inl i))))
  refine ⟨hN, fun k => ⟨hP k, hM k⟩, ?_, ?_, ?_⟩
  · intro k
    exact ⟨congrArg HighestSpinor.average (hP k), congrArg HighestSpinor.average (hM k)⟩
  · intro k
    exact ⟨congrArg HighestSpinor.plusProjection (hP k),
      congrArg HighestSpinor.minusProjection (hM k)⟩
  · intro N
    constructor
    · funext k
      change HighestSpinor.record (HighestSpinor.average
        (plusArray (metricPullback K.toContinuousLinearMap g) Ft x k.val)) =
          HighestSpinor.record (HighestSpinor.average (plusArray g Fs (K x) k.val))
      exact congrArg (fun T : HighestSpinor.Array k.val =>
        HighestSpinor.record (HighestSpinor.average T)) (hP k.val)
    · funext k
      change HighestSpinor.record (HighestSpinor.average
        (minusArray (metricPullback K.toContinuousLinearMap g) Ft x k.val)) =
          HighestSpinor.record (HighestSpinor.average (minusArray g Fs (K x) k.val))
      exact congrArg (fun T : HighestSpinor.Array k.val =>
        HighestSpinor.record (HighestSpinor.average T)) (hM k.val)

end ProjectiveTwistorEinsteinGerms.ActualConstantLinearFramedReadouts


namespace ProjectiveTwistorEinsteinGerms.GivenOrderedSpinFrames

open Module FixedTangent PlaneWaves FullSpinGroup FullSpinSolder
open MetricFrameOperations IndefiniteMetricFrame LorentzWavePair
open scoped BigOperators TensorProduct ComplexConjugate

/-- The source ordered LOWER epsilon,with no transpose or upper-dual
identification. The primed source convention has the same order. -/
theorem epsilonPair_source (u v : Spinor) :
    epsilonPair u v = ∑ a : SpinIndex, ∑ b : SpinIndex, epsilonLower a b * u a * v b := by
  norm_num [epsilonPair, epsilonLower, Fin.sum_univ_two]
  ring

/-- Columns are A(e_b),with output row a. The actual ordered epsilon
condition proves determinant one;no isometry-to-spin surjectivity input. -/
def factor (A : Spinor ≃ₗ[ℂ] Spinor)
    (hA : ∀ u v, epsilonPair (A u) (A v) = epsilonPair u v) : Factor :=
  ⟨LinearMap.toMatrix' A.toLinearMap, by
    calc
      _ = epsilonPair (A (Pi.single 0 (1 : ℂ))) (A (Pi.single 1 (1 : ℂ))) := by
        have h :
            A (Pi.single 0 (1 : ℂ)) 0 * A (Pi.single 1 (1 : ℂ)) 1 -
                A (Pi.single 1 (1 : ℂ)) 0 * A (Pi.single 0 (1 : ℂ)) 1 =
              A (Pi.single 0 (1 : ℂ)) 0 * A (Pi.single 1 (1 : ℂ)) 1 -
                A (Pi.single 0 (1 : ℂ)) 1 * A (Pi.single 1 (1 : ℂ)) 0 := by
          ring
        simpa only [Matrix.det_fin_two, LinearMap.toMatrix'_apply, epsilonPair] using! h
      _ = epsilonPair (Pi.single 0 (1 : ℂ)) (Pi.single 1 (1 : ℂ)) := hA _ _
      _ = 1 := by norm_num [epsilonPair, Pi.single_apply]⟩

theorem factor_action (A : Spinor ≃ₗ[ℂ] Spinor)
    (hA : ∀ u v, epsilonPair (A u) (A v) = epsilonPair u v) :
    spinorAction (factor A hA) = A := by
  apply LinearEquiv.toLinearMap_injective
  change Matrix.toLin' (LinearMap.toMatrix' A.toLinearMap) = A.toLinearMap
  exact Matrix.toLin'_toMatrix' A.toLinearMap

/-- The TWO given ordered maps determine the full label,including signs. -/
def fullLift (A B : Spinor ≃ₗ[ℂ] Spinor)
    (hA : ∀ u v, epsilonPair (A u) (A v) = epsilonPair u v)
    (hB : ∀ u v, epsilonPair (B u) (B v) = epsilonPair u v) : Spin :=
  (factor A hA, factor B hB)

theorem fullLift_actions (A B : Spinor ≃ₗ[ℂ] Spinor)
    (hA : ∀ u v, epsilonPair (A u) (A v) = epsilonPair u v)
    (hB : ∀ u v, epsilonPair (B u) (B v) = epsilonPair u v) :
    spinorAction (fullLift A B hA hB).1 = A ∧
    spinorAction (fullLift A B hA hB).2 = B ∧
    ∀ g : Spin, spinorAction g.1 = A → spinorAction g.2 = B → g = fullLift A B hA hB := by
  refine ⟨factor_action A hA, factor_action B hB, ?_⟩
  intro g hgA hgB
  apply Prod.ext
  · exact Matrix.SpecialLinearGroup.toLin'_injective (hgA.trans (factor_action A hA).symm)
  · exact Matrix.SpecialLinearGroup.toLin'_injective (hgB.trans (factor_action B hB).symm)

private theorem tensor_intertwines (A B : Spinor ≃ₗ[ℂ] Spinor)
    (hA : ∀ u v, epsilonPair (A u) (A v) = epsilonPair u v)
    (hB : ∀ u v, epsilonPair (B u) (B v) = epsilonPair u v) (t : TensorSpace) :
    tensorEquiv (TensorProduct.congr A B t) = vectorAction (fullLift A B hA hB) (tensorEquiv t) := by
  simpa only [fullLift, factor_action] using!
    tensorEquiv_intertwines (fullLift A B hA hB) t

/-- Same actual reference solder,precomposed by the two GIVEN maps.
The order is S first,S' second;these are natural maps,not dual pullbacks. -/
def givenSolder (reference : TensorSpace ≃ₗ[ℂ] Point) (A B : Spinor ≃ₗ[ℂ] Spinor) :
    TensorSpace ≃ₗ[ℂ] Point := (TensorProduct.congr A B).trans reference

/-- Keep the actual FULL label together with its computed tensor endpoint. -/
def retainedMark (reference : TensorSpace ≃ₗ[ℂ] Point) (A B : Spinor ≃ₗ[ℂ] Spinor)
    (hA : ∀ u v, epsilonPair (A u) (A v) = epsilonPair u v)
    (hB : ∀ u v, epsilonPair (B u) (B v) = epsilonPair u v) :
    Spin × (TensorSpace ≃ₗ[ℂ] Point) := (fullLift A B hA hB, givenSolder reference A B)

theorem reference_solder (reference : TensorSpace ≃ₗ[ℂ] Point) (A B : Spinor ≃ₗ[ℂ] Spinor)
    (hA : ∀ u v, epsilonPair (A u) (A v) = epsilonPair u v)
    (hB : ∀ u v, epsilonPair (B u) (B v) = epsilonPair u v) (t : TensorSpace) :
    givenSolder reference A B t =
      reference (tensorEquiv.symm (vectorAction (fullLift A B hA hB) (tensorEquiv t))) := by
  have h := congrArg tensorEquiv.symm (tensor_intertwines A B hA hB t)
  rw [tensorEquiv.symm_apply_apply] at h
  exact congrArg reference h

/-- Actual existing metric solder,not a newly postulated frame. The
Admissible Gram domain is explicit;arbitrary given tangent normalization
is NOT inferred from this specialized reference theorem. -/
theorem actual_solder (M : Matrix Index Index ℂ) (hD : Admissible M)
    (hM : ∀ a b, M a b = M b a) (A B : Spinor ≃ₗ[ℂ] Spinor)
    (hA : ∀ u v, epsilonPair (A u) (A v) = epsilonPair u v)
    (hB : ∀ u v, epsilonPair (B u) (B v) = epsilonPair u v) :
    let mark := retainedMark (FullSpinSolder.frameEquiv M hD hM 1) A B hA hB
    mark.1 = fullLift A B hA hB ∧
    mark.2 = FullSpinSolder.frameEquiv M hD hM (fullLift A B hA hB) ∧
    (∀ u v : Spinor, mark.2 (u ⊗ₜ[ℂ] v) = MetricSolder.solder M (spinCovector (A u) (B v))) ∧
    ∀ t s : TensorSpace, pair M (mark.2 t) (mark.2 s) =
      pair FixedTangent.metric (tensorEquiv t) (tensorEquiv s) := by
  have hFrame : givenSolder (FullSpinSolder.frameEquiv M hD hM 1) A B =
      FullSpinSolder.frameEquiv M hD hM (fullLift A B hA hB) := by
    apply LinearEquiv.ext
    intro t
    change FullSpinSolder.frameEquiv M hD hM 1 (TensorProduct.congr A B t) = _
    unfold FullSpinSolder.frameEquiv
    rw [map_one]
    change MetricFrameBasis.frameEquiv M hD hM (tensorEquiv (TensorProduct.congr A B t)) =
      MetricFrameBasis.frameEquiv M hD hM (vectorAction (fullLift A B hA hB) (tensorEquiv t))
    rw [tensor_intertwines]
  refine ⟨rfl, hFrame, ?_, ?_⟩
  · intro u v
    change givenSolder (FullSpinSolder.frameEquiv M hD hM 1) A B (u ⊗ₜ[ℂ] v) = _
    rw [hFrame, FullSpinSolder.frameEquiv_tmul]
    simp only [fullLift, factor_action]
  · intro t s
    change pair M (givenSolder (FullSpinSolder.frameEquiv M hD hM 1) A B t)
      (givenSolder (FullSpinSolder.frameEquiv M hD hM 1) A B s) = _
    simpa only [hFrame] using!
      FullSpinSolder.frameEquiv_pair M hD hM (fullLift A B hA hB) t s

theorem central_retained (M : Matrix Index Index ℂ) (hD : Admissible M)
    (hM : ∀ a b, M a b = M b a) (g : Spin) :
    FullSpinSolder.frameEquiv M hD hM (central * g) = FullSpinSolder.frameEquiv M hD hM g ∧
    ((central * g, FullSpinSolder.frameEquiv M hD hM (central * g)) :
      Spin × (TensorSpace ≃ₗ[ℂ] Point)) ≠ (g, FullSpinSolder.frameEquiv M hD hM g) := by
  constructor
  · simp only [FullSpinSolder.frameEquiv, map_mul, vectorAction_central, one_mul]
  · intro h
    have hLabel : central * g = g := congrArg Prod.fst h
    have hCancel : central * g = 1 * g := hLabel.trans (one_mul g).symm
    exact central_ne_one (mul_right_cancel hCancel)

private theorem conjugate_factor_action (C : Factor) (u : Spinor) :
    spinorAction (FullSpinLorentz.conjugateFactor C) (fun a => conj (u a)) =
      fun a => conj (spinorAction C u a) := by
  funext a
  simp only [spinorAction_apply, FullSpinLorentz.conjugateFactor_apply, map_sum, map_mul]

/-- FULL real compatibility of the two spinor frames. The converse is
NOT replaced by sigma-commutation of the vector action. -/
theorem full_lift_lorentz_iff (A B : Spinor ≃ₗ[ℂ] Spinor)
    (hA : ∀ u v, epsilonPair (A u) (A v) = epsilonPair u v)
    (hB : ∀ u v, epsilonPair (B u) (B v) = epsilonPair u v) :
    fullLift A B hA hB = FullSpinLorentz.lorentz (factor A hA) ↔
      ∀ u : Spinor, B (fun a => conj (u a)) = fun a => conj (A u a) := by
  constructor
  · intro h u
    have hFactor : factor B hB = FullSpinLorentz.conjugateFactor (factor A hA) := congrArg Prod.snd h
    calc
      _ = spinorAction (factor B hB) (fun a => conj (u a)) :=
        congrArg (fun L : Spinor ≃ₗ[ℂ] Spinor => L (fun a => conj (u a))) (factor_action B hB).symm
      _ = _ := by
        rw [hFactor]
        simpa only [factor_action] using! conjugate_factor_action (factor A hA) u
  · intro h
    have hFactor : factor B hB = FullSpinLorentz.conjugateFactor (factor A hA) := by
      apply Matrix.SpecialLinearGroup.ext
      intro a b
      have hb : (fun i => conj ((Pi.single b (1 : ℂ) : Spinor) i)) = Pi.single b (1 : ℂ) := by
        funext i
        by_cases hi : i = b <;> simp [hi]
      have he := congrFun (h (Pi.single b (1 : ℂ))) a
      rw [hb] at he
      change (LinearMap.toMatrix' B.toLinearMap) a b = conj ((LinearMap.toMatrix' A.toLinearMap) a b)
      exact he
    exact Prod.ext rfl hFactor

/-- Abstract S or S':the reference is the source's FIXED ordered spin
basis,while given is the arbitrary prescribed ordered spin frame. -/
def relativeFrame {S : Type*} [AddCommGroup S] [Module ℂ S]
    (reference «given» : Spinor ≃ₗ[ℂ] S) : Spinor ≃ₗ[ℂ] Spinor := «given».trans reference.symm

/-- The original abstract given tensor solder is transported EXACTLY,
before using its epsilon/real conditions. No new vector frame is selected. -/
theorem abstract_given_solder {S S' : Type*}
    [AddCommGroup S] [Module ℂ S] [AddCommGroup S'] [Module ℂ S']
    (reference «given» : Spinor ≃ₗ[ℂ] S) (reference' «given'» : Spinor ≃ₗ[ℂ] S')
    (solder : (S ⊗[ℂ] S') ≃ₗ[ℂ] Point) :
    givenSolder ((TensorProduct.congr reference reference').trans solder)
      (relativeFrame reference «given») (relativeFrame reference' «given'») =
    (TensorProduct.congr «given» «given'»).trans solder := by
  apply LinearEquiv.ext
  intro t
  refine TensorProduct.inductionOn t ?_ ?_
  · intro u v
    simp only [givenSolder, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
    have hu : reference (relativeFrame reference «given» u) = «given» u := reference.apply_symm_apply _
    have hv : reference' (relativeFrame reference' «given'» v) = «given'» v := reference'.apply_symm_apply _
    rw [hu, hv]
  · intro x y hx hy
    simpa only [map_add] using congrArg₂ (· + ·) hx hy

theorem relativeFrame_epsilon {S : Type*} [AddCommGroup S] [Module ℂ S]
    (eps : S → S → ℂ) (reference «given» : Spinor ≃ₗ[ℂ] S)
    (hReference : ∀ u v, eps (reference u) (reference v) = epsilonPair u v)
    (hGiven : ∀ u v, eps («given» u) («given» v) = epsilonPair u v) :
    ∀ u v, epsilonPair (relativeFrame reference «given» u) (relativeFrame reference «given» v) = epsilonPair u v := by
  intro u v
  have hu : reference (relativeFrame reference «given» u) = «given» u := reference.apply_symm_apply _
  have hv : reference (relativeFrame reference «given» v) = «given» v := reference.apply_symm_apply _
  calc
    _ = eps (reference (relativeFrame reference «given» u)) (reference (relativeFrame reference «given» v)) :=
      (hReference _ _).symm
    _ = eps («given» u) («given» v) := congrArg₂ eps hu hv
    _ = epsilonPair u v := hGiven u v

/-- j is the underlying function of the source's FIXED antilinear
spin identification S -> S'. The two commutation laws are on spinors,
not on their tensor/vector quotient. No lift is inferred from sigma. -/
theorem relative_frames_conjugate {S S' : Type*}
    [AddCommGroup S] [Module ℂ S] [AddCommGroup S'] [Module ℂ S']
    (j : S → S') (reference «given» : Spinor ≃ₗ[ℂ] S)
    (reference' «given'» : Spinor ≃ₗ[ℂ] S')
    (hReference : ∀ u : Spinor, j (reference u) = reference' (fun a => conj (u a)))
    (hGiven : ∀ u : Spinor, j («given» u) = «given'» (fun a => conj (u a))) :
    ∀ u : Spinor, relativeFrame reference' «given'» (fun a => conj (u a)) =
      fun a => conj (relativeFrame reference «given» u a) := by
  intro u
  apply reference'.injective
  calc
    _ = «given'» (fun a => conj (u a)) := reference'.apply_symm_apply _
    _ = j («given» u) := (hGiven u).symm
    _ = j (reference (relativeFrame reference «given» u)) :=
      congrArg j (reference.apply_symm_apply («given» u)).symm
    _ = _ := hReference (relativeFrame reference «given» u)

theorem relative_factor_recovers_given {S : Type*} [AddCommGroup S] [Module ℂ S]
    (eps : S → S → ℂ) (reference «given» : Spinor ≃ₗ[ℂ] S)
    (hReference : ∀ u v, eps (reference u) (reference v) = epsilonPair u v)
    (hGiven : ∀ u v, eps («given» u) («given» v) = epsilonPair u v) (u : Spinor) :
    reference (spinorAction (factor (relativeFrame reference «given»)
      (relativeFrame_epsilon eps reference «given» hReference hGiven)) u) = «given» u := by
  rw [factor_action]
  exact reference.apply_symm_apply _

end ProjectiveTwistorEinsteinGerms.GivenOrderedSpinFrames


namespace ProjectiveTwistorEinsteinGerms.ActualGivenSpinMarkedMetricPullback

open Module FixedTangent PlaneWaves FullSpinGroup FullSpinSolder GivenOrderedSpinFrames
open CoordinateFields ConstantLinearCoordinatePullback ActualConstantLinearMetricPullback
open CoordinateMetricDilationFirstBridge
open ActualConstantLinearFramedReadouts ActualGaussianFiniteCKAdapter
open ActualGaussianSelectedNativeJetVariation ActualGaussianSelectedMovingFrameVariation
open ActualGaussianSelectedOriginSpinMark ActualTTGaussianFrameEquiv
open MetricFrameOperations IndefiniteMetricFrame ComplexConjugate LorentzWavePair
open scoped BigOperators Topology TensorProduct Matrix.Norms.Elementwise

/-- Computed old-coordinate/new-coordinate map. Its source endpoint is
the SAME VG's origin solder at label one; its target is the GIVEN maps. -/
def coordinate (N : ℕ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a)
    (reference : TensorSpace ≃ₗ[ℂ] Point) (A B : Spinor ≃ₗ[ℂ] Spinor) : Point ≃L[ℂ] Point :=
  ((givenSolder reference A B).symm.trans (originSpinEquiv N VG p hD hSym 1)).toContinuousLinearEquiv

/-- Original ordered tensor-basis vectors in the prescribed solder. -/
def frame (reference : TensorSpace ≃ₗ[ℂ] Point) (A B : Spinor ≃ₗ[ℂ] Spinor)
    (i : Index) : Point := givenSolder reference A B (tensorEquiv.symm (Pi.single i (1 : ℂ)))

/-- ALL complex spin labels, including the central sign, remain explicit. -/
def labelledSolder (reference : TensorSpace ≃ₗ[ℂ] Point) (label : Spin) :
    TensorSpace ≃ₗ[ℂ] Point :=
  tensorEquiv.trans ((vectorAction label).trans (tensorEquiv.symm.trans reference))

theorem coordinate_apply (N : ℕ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a)
    (reference : TensorSpace ≃ₗ[ℂ] Point) (A B : Spinor ≃ₗ[ℂ] Spinor) (t : TensorSpace) :
    coordinate N VG p hD hSym reference A B (givenSolder reference A B t) =
      originSpinEquiv N VG p hD hSym 1 t := by
  change originSpinEquiv N VG p hD hSym 1
    ((givenSolder reference A B).symm (givenSolder reference A B t)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The target endpoint is the source's ORIGINAL abstract given solder.
It is not a newly postulated standard Gram or an Admissible target frame. -/
theorem coordinate_abstract_given {V V' : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (reference «given» : Spinor ≃ₗ[ℂ] V) (reference' «given'» : Spinor ≃ₗ[ℂ] V')
    (solder : (V ⊗[ℂ] V') ≃ₗ[ℂ] Point) (N : ℕ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a) (t : TensorSpace) :
    coordinate N VG p hD hSym ((TensorProduct.congr reference reference').trans solder)
      (relativeFrame reference «given») (relativeFrame reference' «given'»)
      (((TensorProduct.congr «given» «given'»).trans solder) t) =
        originSpinEquiv N VG p hD hSym 1 t := by
  have hGiven := abstract_given_solder reference «given» reference' «given'» solder
  rw [← hGiven]
  exact coordinate_apply N VG p hD hSym
    ((TensorProduct.congr reference reference').trans solder)
    (relativeFrame reference «given») (relativeFrame reference' «given'») t

private theorem source_solder (N : ℕ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a) (t : TensorSpace) :
    originSpinEquiv N VG p hD hSym 1 t = movingSolder N VG p (tensorEquiv t) := by
  change S (FullSpinSolder.frameEquiv (originGram N VG p) hD hSym 1 t) = _
  change S (MetricFrameBasis.frameEquiv (originGram N VG p) hD hSym
    (vectorAction 1 (tensorEquiv t))) = _
  rw [map_one]
  change S (MetricFrameBasis.frameEquiv (originGram N VG p) hD hSym (tensorEquiv t)) = _
  exact congrArg S (MetricSolder.frameEquiv_apply (originGram N VG p) hD hSym (tensorEquiv t))

private theorem actual_frames (N : ℕ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a)
    (reference : TensorSpace ≃ₗ[ℂ] Point) (A B : Spinor ≃ₗ[ℂ] Spinor) (i : Index) :
    coordinate N VG p hD hSym reference A B (frame reference A B i) =
      movingSolder N VG p (Pi.single i (1 : ℂ)) := by
  rw [frame, coordinate_apply, source_solder, LinearEquiv.apply_symm_apply]

theorem labelled_solder_given (reference : TensorSpace ≃ₗ[ℂ] Point)
    (A B : Spinor ≃ₗ[ℂ] Spinor)
    (hA : ∀ u v, epsilonPair (A u) (A v) = epsilonPair u v)
    (hB : ∀ u v, epsilonPair (B u) (B v) = epsilonPair u v) :
    labelledSolder reference (fullLift A B hA hB) = givenSolder reference A B := by
  apply LinearEquiv.ext
  intro t
  exact (reference_solder reference A B hA hB t).symm

theorem labelled_central_retained (reference : TensorSpace ≃ₗ[ℂ] Point) (label : Spin) :
    labelledSolder reference (central * label) = labelledSolder reference label ∧
      ((central * label, labelledSolder reference (central * label)) :
        Spin × (TensorSpace ≃ₗ[ℂ] Point)) ≠
      (label, labelledSolder reference label) := by
  constructor
  · apply LinearEquiv.ext
    intro t
    change reference (tensorEquiv.symm (vectorAction (central * label) (tensorEquiv t))) =
      reference (tensorEquiv.symm (vectorAction label (tensorEquiv t)))
    rw [map_mul, vectorAction_central, one_mul]
  · intro h
    have hLabel : central * label = label := congrArg Prod.fst h
    exact central_ne_one (mul_right_cancel (hLabel.trans (one_mul label).symm))

/-- The exact relative complex label is g0^-1*g, with no central quotient. -/
theorem coordinate_all_labels (N : ℕ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a)
    (reference : TensorSpace ≃ₗ[ℂ] Point) (A B : Spinor ≃ₗ[ℂ] Spinor)
    (hA : ∀ u v, epsilonPair (A u) (A v) = epsilonPair u v)
    (hB : ∀ u v, epsilonPair (B u) (B v) = epsilonPair u v)
    (label : Spin) (t : TensorSpace) :
    coordinate N VG p hD hSym reference A B (labelledSolder reference label t) =
      originSpinEquiv N VG p hD hSym 1
        (tensorEquiv.symm (vectorAction ((fullLift A B hA hB)⁻¹ * label) (tensorEquiv t))) := by
  let g0 := fullLift A B hA hB
  let t0 := tensorEquiv.symm (vectorAction (g0⁻¹ * label) (tensorEquiv t))
  have hT : givenSolder reference A B t0 = labelledSolder reference label t := by
    rw [reference_solder reference A B hA hB t0]
    have hEval : tensorEquiv t0 = vectorAction (g0⁻¹ * label) (tensorEquiv t) :=
      tensorEquiv.apply_symm_apply _
    rw [hEval]
    change reference (tensorEquiv.symm (vectorAction g0
      (vectorAction (g0⁻¹ * label) (tensorEquiv t)))) = _
    have hAct : vectorAction g0 (vectorAction (g0⁻¹ * label) (tensorEquiv t)) =
        vectorAction label (tensorEquiv t) := by
      change (vectorAction g0 * vectorAction (g0⁻¹ * label)) (tensorEquiv t) = _
      rw [← map_mul, mul_inv_cancel_left]
    rw [hAct]
    rfl
  rw [← hT, coordinate_apply]

private theorem given_real (reference : TensorSpace ≃ₗ[ℂ] Point)
    (A B : Spinor ≃ₗ[ℂ] Spinor)
    (hA : ∀ u v, epsilonPair (A u) (A v) = epsilonPair u v)
    (hB : ∀ u v, epsilonPair (B u) (B v) = epsilonPair u v)
    (hReference : ∀ t, reference (FullSpinLorentz.tensorConjugation t) =
      MetricSolderLorentzReality.kappa (reference t))
    (hAB : ∀ u : Spinor, B (fun a => conj (u a)) = fun a => conj (A u a)) (t : TensorSpace) :
    givenSolder reference A B (FullSpinLorentz.tensorConjugation t) =
      MetricSolderLorentzReality.kappa (givenSolder reference A B t) := by
  have hLift := (full_lift_lorentz_iff A B hA hB).mpr hAB
  rw [reference_solder reference A B hA hB, reference_solder reference A B hA hB,
    FullSpinLorentz.tensorEquiv_conjugation, hLift, ← FullSpinLorentz.lorentz_sigma]
  let z := tensorEquiv.symm
    (vectorAction (FullSpinLorentz.lorentz (factor A hA)) (tensorEquiv t))
  have hTensor : tensorEquiv.symm (sigma (tensorEquiv z)) = FullSpinLorentz.tensorConjugation z := by
    apply tensorEquiv.injective
    rw [LinearEquiv.apply_symm_apply, FullSpinLorentz.tensorEquiv_conjugation]
  have hZ : tensorEquiv z =
      vectorAction (FullSpinLorentz.lorentz (factor A hA)) (tensorEquiv t) :=
    tensorEquiv.apply_symm_apply _
  have hReal := hReference z
  rw [← hTensor] at hReal
  simpa only [hZ] using! hReal

/-- Real compatibility starts with the TWO given spinor maps. It is not
inferred from sigma-commutation of an unlifted vector isometry. -/
theorem coordinate_kappa_of_full_spin_real (N : ℕ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N))
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a)
    (reference : TensorSpace ≃ₗ[ℂ] Point) (A B : Spinor ≃ₗ[ℂ] Spinor)
    (hA : ∀ u v, epsilonPair (A u) (A v) = epsilonPair u v)
    (hB : ∀ u v, epsilonPair (B u) (B v) = epsilonPair u v)
    (hReference : ∀ t, reference (FullSpinLorentz.tensorConjugation t) =
      MetricSolderLorentzReality.kappa (reference t))
    (hAB : ∀ u : Spinor, B (fun a => conj (u a)) = fun a => conj (A u a))
    (hSource : ∀ x, MetricSolderLorentzReality.kappa (movingSolder N VG p x) =
      movingSolder N VG p (sigma x)) :
    fullLift A B hA hB = FullSpinLorentz.lorentz (factor A hA) ∧
      ∀ x, coordinate N VG p hD hSym reference A B (MetricSolderLorentzReality.kappa x) =
        MetricSolderLorentzReality.kappa (coordinate N VG p hD hSym reference A B x) := by
  refine ⟨(full_lift_lorentz_iff A B hA hB).mpr hAB, ?_⟩
  intro x
  obtain ⟨t, rfl⟩ := (givenSolder reference A B).surjective x
  rw [← given_real reference A B hA hB hReference hAB t, coordinate_apply,
    coordinate_apply, source_solder, source_solder, FullSpinLorentz.tensorEquiv_conjugation]
  exact (hSource (tensorEquiv t)).symm

private theorem pair_pullback (K : Point →L[ℂ] Point) (G : Matrix Index Index ℂ)
    (u v : Point) :
    pair (Matrix.of (fun a b => pair G (K (Pi.single a (1 : ℂ)))
      (K (Pi.single b (1 : ℂ))))) u v = pair G (K u) (K v) := by
  have expand (x : Point) : K x = ∑ a : Index, x a • K (Pi.single a (1 : ℂ)) := by
    have h : x = ∑ a : Index, x a • (Pi.single a (1 : ℂ) : Point) := by
      funext i
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    exact (congrArg K h).trans (by simp only [map_sum, map_smul])
  symm
  calc
    pair G (K u) (K v) = ∑ a : Index, u a * pair G (K (Pi.single a (1 : ℂ))) (K v) := by
      simpa only [map_sum, map_smul, smul_eq_mul] using!
        congrArg (MetricFrameBasis.pairLeftLinear G (K v)) (expand u)
    _ = ∑ a : Index, ∑ b : Index,
        pair G (K (Pi.single a (1 : ℂ))) (K (Pi.single b (1 : ℂ))) * u a * v b := by
      apply Finset.sum_congr rfl
      intro a _
      have hv : pair G (K (Pi.single a (1 : ℂ))) (K v) =
          ∑ b : Index, v b * pair G (K (Pi.single a (1 : ℂ))) (K (Pi.single b (1 : ℂ))) := by
        simpa only [map_sum, map_smul, smul_eq_mul] using!
          congrArg (MetricSolder.pairRightLinear G (K (Pi.single a (1 : ℂ)))) (expand v)
      rw [hv, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := rfl

private theorem source_pair (N : ℕ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) (s : ℂ)
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a) (t u : TensorSpace) :
    pair (metricDilation s (-(metricFamily N VG p)) 0)
      (originSpinEquiv N VG p hD hSym 1 t) (originSpinEquiv N VG p hD hSym 1 u) =
        pair FixedTangent.metric (tensorEquiv t) (tensorEquiv u) := by
  have hPair := pair_pullback S (-(metricFamily N VG p 0))
    (FullSpinSolder.frameEquiv (originGram N VG p) hD hSym 1 t)
    (FullSpinSolder.frameEquiv (originGram N VG p) hD hSym 1 u)
  have h0 : metricDilation s (-(metricFamily N VG p)) 0 = -(metricFamily N VG p 0) := by
    change (-(metricFamily N VG p)) (s • (0 : Point)) = -(metricFamily N VG p 0)
    rw [smul_zero]
    ext a b
    rfl
  rw [h0]
  change pair (-(metricFamily N VG p 0))
    (S (FullSpinSolder.frameEquiv (originGram N VG p) hD hSym 1 t))
    (S (FullSpinSolder.frameEquiv (originGram N VG p) hD hSym 1 u)) = _
  rw [← hPair]
  exact FullSpinSolder.frameEquiv_pair (originGram N VG p) hD hSym 1 t u

private theorem flat_pair (label : Spin) (u v : Point) :
    pair FixedTangent.metric (vectorAction label u) (vectorAction label v) =
      pair FixedTangent.metric u v := by
  have h := FullSpinSolder.frameEquiv_pair FixedTangent.metric admissible_metric
    FixedTangent.metric_symmetric label (tensorEquiv.symm u) (tensorEquiv.symm v)
  simpa only [FullSpinSolder.frameEquiv, MetricSolder.frameEquiv_metric,
    LinearEquiv.trans_apply, LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply] using h

private theorem target_pair (Q : Matrix Index Index ℂ) (reference : TensorSpace ≃ₗ[ℂ] Point)
    (hQ : ∀ t u, pair Q (reference t) (reference u) =
      pair FixedTangent.metric (tensorEquiv t) (tensorEquiv u))
    (A B : Spinor ≃ₗ[ℂ] Spinor)
    (hA : ∀ u v, epsilonPair (A u) (A v) = epsilonPair u v)
    (hB : ∀ u v, epsilonPair (B u) (B v) = epsilonPair u v) (t u : TensorSpace) :
    pair Q (givenSolder reference A B t) (givenSolder reference A B u) =
      pair FixedTangent.metric (tensorEquiv t) (tensorEquiv u) := by
  rw [reference_solder reference A B hA hB, reference_solder reference A B hA hB, hQ,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact flat_pair (fullLift A B hA hB) (tensorEquiv t) (tensorEquiv u)

/-- Bounded actual caller: the SAME selected metric, its ordinary inverse,
the COMPUTED coordinate map and the GIVEN tangent metric/spin frames.
Regularity/unit here are explicit upstream conditions, not N-only existence.
No vector-frame relation or native/curvature law is assumed. -/
theorem actual_given_tangent_native (N : ℕ)
    (VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ)
    (p : Parameter (ActualFiniteWaveConstraintData.parameterCount N)) (s : ℂ)
    (hD : Admissible (originGram N VG p))
    (hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a)
    (Q : Matrix Index Index ℂ) (reference : TensorSpace ≃ₗ[ℂ] Point)
    (hQ : ∀ t u, pair Q (reference t) (reference u) =
      pair FixedTangent.metric (tensorEquiv t) (tensorEquiv u))
    (A B : Spinor ≃ₗ[ℂ] Spinor)
    (hA : ∀ u v, epsilonPair (A u) (A v) = epsilonPair u v)
    (hB : ∀ u v, epsilonPair (B u) (B v) = epsilonPair u v)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => metricDilation s (-(metricFamily N VG p)) x a b) 0)
    (hd : (metricDilation s (-(metricFamily N VG p)) 0).det ≠ 0) :
    let K := coordinate N VG p hD hSym reference A B
    let g := metricDilation s (-(metricFamily N VG p))
    metricPullback K.toContinuousLinearMap g 0 = Q ∧
    (∀ a b, AnalyticAt ℂ (fun x => metricPullback K.toContinuousLinearMap g x a b) 0) ∧
    (metricPullback K.toContinuousLinearMap g 0).det ≠ 0 ∧
    (∀ (k : ℕ) (v : CoordinateCovariantJets.Slots k → Index),
      FrameContraction.transform (frame reference A B)
        (CoordinateCovariantJets.nativeJet (metricPullback K.toContinuousLinearMap g)
          (CoordinateMetricNegation.ordinaryInverse (metricPullback K.toContinuousLinearMap g)) k 0) v =
      FrameContraction.transform (fun i => movingSolder N VG p (Pi.single i (1 : ℂ)))
        (CoordinateCovariantJets.nativeJet g (CoordinateMetricNegation.ordinaryInverse g) k 0) v) ∧
    ∀ k : ℕ,
      HighestSpinor.plusProjection (plusArray (metricPullback K.toContinuousLinearMap g)
        (frame reference A B) 0 k) =
          HighestSpinor.plusProjection (plusArray g
            (fun i => movingSolder N VG p (Pi.single i (1 : ℂ))) 0 k) ∧
      HighestSpinor.minusProjection (minusArray (metricPullback K.toContinuousLinearMap g)
        (frame reference A B) 0 k) =
          HighestSpinor.minusProjection (minusArray g
            (fun i => movingSolder N VG p (Pi.single i (1 : ℂ))) 0 k) := by
  let K := coordinate N VG p hD hSym reference A B
  let g := metricDilation s (-(metricFamily N VG p))
  have hK0 : K (0 : Point) = 0 := map_zero K
  have hAn : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (K 0) := by
    rw [hK0]
    exact hg
  have hDet : (g (K 0)).det ≠ 0 := by
    rw [hK0]
    exact hd
  have hPull := actual_metric_inverse_connection_pullback K g 0 hAn hDet
  have hFramed := framed_native_and_readouts_pullback K g 0 hAn hDet
    (frame reference A B) (fun i => movingSolder N VG p (Pi.single i (1 : ℂ)))
    (actual_frames N VG p hD hSym reference A B)
  have hOrigin : metricPullback K.toContinuousLinearMap g 0 = Q := by
    ext a b
    let t := (givenSolder reference A B).symm (Pi.single a (1 : ℂ))
    let u := (givenSolder reference A B).symm (Pi.single b (1 : ℂ))
    have ht : givenSolder reference A B t = Pi.single a (1 : ℂ) :=
      (givenSolder reference A B).apply_symm_apply _
    have hu : givenSolder reference A B u = Pi.single b (1 : ℂ) :=
      (givenSolder reference A B).apply_symm_apply _
    have hKa : K (Pi.single a (1 : ℂ)) = originSpinEquiv N VG p hD hSym 1 t := by
      have h := coordinate_apply N VG p hD hSym reference A B t
      rw [ht] at h
      exact h
    have hKb : K (Pi.single b (1 : ℂ)) = originSpinEquiv N VG p hD hSym 1 u := by
      have h := coordinate_apply N VG p hD hSym reference A B u
      rw [hu] at h
      exact h
    have hEntry : metricPullback K.toContinuousLinearMap g 0 a b =
        pair (g 0) (K (Pi.single a (1 : ℂ))) (K (Pi.single b (1 : ℂ))) := by
      have hScalar :
          (∑ i : Index, K (Pi.single a (1 : ℂ)) i *
            (∑ j : Index, K (Pi.single b (1 : ℂ)) j * g (K 0) i j)) =
          ∑ i : Index, ∑ j : Index,
            g 0 i j * K (Pi.single a (1 : ℂ)) i * K (Pi.single b (1 : ℂ)) j := by
        rw [hK0]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      simpa only [metricPullback, pair] using! hScalar
    have hTarget := target_pair Q reference hQ A B hA hB t u
    rw [ht, hu] at hTarget
    calc
      _ = pair (g 0) (K (Pi.single a (1 : ℂ))) (K (Pi.single b (1 : ℂ))) := hEntry
      _ = pair FixedTangent.metric (tensorEquiv t) (tensorEquiv u) := by
        rw [hKa, hKb]
        exact source_pair N VG p s hD hSym t u
      _ = pair Q (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) := hTarget.symm
      _ = Q a b := by simp [pair, Pi.single_apply]
  refine ⟨hOrigin, hPull.2.2.2.1, hPull.2.2.1, ?_, ?_⟩
  · simpa only [hK0] using hFramed.1
  · simpa only [hK0] using hFramed.2.2.2.1

end ProjectiveTwistorEinsteinGerms.ActualGivenSpinMarkedMetricPullback


namespace ProjectiveTwistorEinsteinGerms.ActualConstantLinearRealRestriction

open FixedTangent PlaneWaves CoordinateFields ConstantLinearCoordinatePullback
open RealCoordinateMetricRestriction MetricSolderLorentzReality ComplexConjugate
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter

/-- Actual componentwise Re as an R-CLM,not a ring homomorphism. -/
def realPart : Point →L[ℝ] (Index → ℝ) :=
  ContinuousLinearMap.pi (fun a => Complex.reCLM.comp
    (ContinuousLinearMap.proj a : Point →L[ℝ] ℂ))

/-- Computed map with the original embedding and scalar restriction. -/
def realMap (K : Point →L[ℂ] Point) : (Index → ℝ) →L[ℝ] (Index → ℝ) :=
  realPart.comp ((K.restrictScalars ℝ).comp embed)

theorem embed_injective : Function.Injective embed := by
  intro x y h
  funext a
  have ha : (x a : ℂ) = (y a : ℂ) := congrFun h a
  exact Complex.ofReal_injective ha

private theorem kappa_embed (x : Index → ℝ) : kappa (embed x) = embed x := by
  funext a
  change conj (x a : ℂ) = (x a : ℂ)
  exact Complex.conj_ofReal (x a)

private theorem cast_of_conj {z : ℂ} (h : conj z = z) : (z.re : ℂ) = z := by
  have hi : z.im = 0 := by
    have he := congrArg Complex.im h
    simp only [Complex.conj_im] at he
    linarith
  apply Complex.ext
  · rfl
  · exact hi.symm

private theorem embed_realPart {x : Point} (h : kappa x = x) : embed (realPart x) = x := by
  funext a
  change ((x a).re : ℂ) = x a
  exact cast_of_conj (congrFun h a)

/-- The complexification identity is derived from kappa compatibility. -/
theorem embed_realMap (K : Point →L[ℂ] Point)
    (hK : ∀ x, K (kappa x) = kappa (K x)) (x : Index → ℝ) :
    embed (realMap K x) = K (embed x) := by
  have hFix : kappa (K (embed x)) = K (embed x) :=
    (hK (embed x)).symm.trans (congrArg K (kappa_embed x))
  change embed (realPart (K (embed x))) = K (embed x)
  exact embed_realPart hFix

/-- Inverse reality is proved from the SAME complex equivalence. -/
theorem symm_kappa (K : Point ≃L[ℂ] Point)
    (hK : ∀ x, K (kappa x) = kappa (K x)) :
    ∀ x, K.symm (kappa x) = kappa (K.symm x) := by
  intro x
  apply K.injective
  calc
    K (K.symm (kappa x)) = kappa x := K.apply_symm_apply _
    _ = kappa (K (K.symm x)) := congrArg kappa (K.apply_symm_apply x).symm
    _ = K (kappa (K.symm x)) := (hK (K.symm x)).symm

/-- Genuine continuous linear equivalence. The inverse is Re(K^-1(embed x)).
All computed helpers used in this public body are public. -/
def realEquiv (K : Point ≃L[ℂ] Point)
    (hK : ∀ x, K (kappa x) = kappa (K x)) : (Index → ℝ) ≃L[ℝ] (Index → ℝ) where
  toLinearEquiv :=
    { toFun := realMap K.toContinuousLinearMap
      invFun := realMap K.symm.toContinuousLinearMap
      map_add' := fun x y => (realMap K.toContinuousLinearMap).map_add x y
      map_smul' := fun c x => (realMap K.toContinuousLinearMap).map_smul c x
      left_inv := by
        intro x
        apply embed_injective
        calc
          embed (realMap K.symm.toContinuousLinearMap (realMap K.toContinuousLinearMap x)) =
              K.symm (embed (realMap K.toContinuousLinearMap x)) :=
            embed_realMap K.symm.toContinuousLinearMap (symm_kappa K hK) _
          _ = K.symm (K (embed x)) := congrArg K.symm (embed_realMap K.toContinuousLinearMap hK x)
          _ = embed x := K.symm_apply_apply _
      right_inv := by
        intro x
        apply embed_injective
        calc
          embed (realMap K.toContinuousLinearMap (realMap K.symm.toContinuousLinearMap x)) =
              K (embed (realMap K.symm.toContinuousLinearMap x)) :=
            embed_realMap K.toContinuousLinearMap hK _
          _ = K (K.symm (embed x)) :=
            congrArg K (embed_realMap K.symm.toContinuousLinearMap (symm_kappa K hK) x)
          _ = embed x := K.apply_symm_apply _ }
  continuous_toFun := (realMap K.toContinuousLinearMap).continuous
  continuous_invFun := (realMap K.symm.toContinuousLinearMap).continuous

theorem embed_realEquiv (K : Point ≃L[ℂ] Point)
    (hK : ∀ x, K (kappa x) = kappa (K x)) (x : Index → ℝ) :
    embed (realEquiv K hK x) = K (embed x) :=
  embed_realMap K.toContinuousLinearMap hK x

/-- Continuity supplies a positive ORIGINAL-Pi ball. Neither K nor K_R is
claimed to have norm one,and the source/target radii are not identified. -/
theorem exists_positive_preimage_ball (K : Point ≃L[ℂ] Point)
    (hK : ∀ x, K (kappa x) = kappa (K x)) (r : ℝ) (hr : 0 < r) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ x ∈ Metric.ball (0 : Index → ℝ) epsilon,
      realEquiv K hK x ∈ Metric.ball (0 : Index → ℝ) r ∧
      K (embed x) ∈ Metric.ball (0 : Point) r := by
  let E := realEquiv K hK
  have hT : Tendsto E (𝓝 (0 : Index → ℝ)) (𝓝 0) := by
    simpa only [map_zero] using (E.continuous.continuousAt (x := (0 : Index → ℝ))).tendsto
  have hNear : ∀ᶠ x : Index → ℝ in 𝓝 0, E x ∈ Metric.ball (0 : Index → ℝ) r :=
    hT.eventually (Metric.ball_mem_nhds (0 : Index → ℝ) hr)
  obtain ⟨epsilon, hEpsilon, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨epsilon, hEpsilon, ?_⟩
  intro x hx
  have hReal : E x ∈ Metric.ball (0 : Index → ℝ) r := hBall hx
  have hRN : ‖E x‖ < r := by
    simpa only [Metric.mem_ball, dist_zero_right] using hReal
  have hCN : ‖K (embed x)‖ < r := by
    rw [← embed_realEquiv K hK x, norm_embed]
    exact hRN
  exact ⟨hReal, by simpa only [Metric.mem_ball, dist_zero_right] using hCN⟩

/-- The actual real two-slot pullback in the SAME coordinate convention. -/
def realPullback (K : (Index → ℝ) →L[ℝ] (Index → ℝ))
    (g : (Index → ℝ) → Matrix Index Index ℝ) : (Index → ℝ) → Matrix Index Index ℝ :=
  fun x a b => ∑ i : Index, K (Pi.single a (1 : ℝ)) i *
    (∑ j : Index, K (Pi.single b (1 : ℝ)) j * g (K x) i j)

private theorem embed_single (a : Index) :
    embed (Pi.single a (1 : ℝ)) = (Pi.single a (1 : ℂ) : Point) := by
  funext b
  change (((Pi.single a (1 : ℝ) : Index → ℝ) b : ℝ) : ℂ) =
    (Pi.single a (1 : ℂ) : Point) b
  by_cases h : b = a
  · subst b
    simp
  · simp [h]

private theorem coefficient_cast (K : Point ≃L[ℂ] Point)
    (hK : ∀ x, K (kappa x) = kappa (K x)) (a i : Index) :
    K (Pi.single a (1 : ℂ)) i = ((realEquiv K hK (Pi.single a (1 : ℝ)) i : ℝ) : ℂ) := by
  have h := congrFun (embed_realEquiv K hK (Pi.single a (1 : ℝ))) i
  rw [embed_single] at h
  change ((realEquiv K hK (Pi.single a (1 : ℝ)) i : ℝ) : ℂ) =
    K (Pi.single a (1 : ℂ)) i at h
  exact h.symm

private theorem re_sum {I : Type*} [Fintype I] (f : I → ℂ) :
    (∑ i, f i).re = ∑ i, (f i).re := by
  have h : Complex.reCLM (∑ i, f i) = ∑ i, Complex.reCLM (f i) :=
    map_sum Complex.reCLM f Finset.univ
  exact h

/-- Pointwise equality of ACTUAL entrywise real restrictions and the real
pullback. It requires no g-reality,analyticity,det or Einstein witness:
the coefficients of K are real by the proved embed intertwining. -/
theorem metric_pullback_restriction (K : Point ≃L[ℂ] Point)
    (hK : ∀ x, K (kappa x) = kappa (K x)) (g : MetricField) (x : Index → ℝ) :
    RealCoordinateMetricRestriction.metric (metricPullback K.toContinuousLinearMap g) x =
      realPullback (realEquiv K hK).toContinuousLinearMap (RealCoordinateMetricRestriction.metric g) x := by
  let E := realEquiv K hK
  ext a b
  have hPoint : embed (E x) = K (embed x) := embed_realEquiv K hK x
  change (∑ i : Index, K (Pi.single a (1 : ℂ)) i *
      (∑ j : Index, K (Pi.single b (1 : ℂ)) j * g (K (embed x)) i j)).re =
    ∑ i : Index, E (Pi.single a (1 : ℝ)) i *
      (∑ j : Index, E (Pi.single b (1 : ℝ)) j * (g (embed (E x)) i j).re)
  rw [← hPoint, re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coefficient_cast K hK a i, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  apply congrArg (fun t : ℝ => E (Pi.single a (1 : ℝ)) i * t)
  rw [re_sum]
  apply Finset.sum_congr rfl
  intro j _
  let c : ℝ := E (Pi.single b (1 : ℝ)) j
  have hCoefficient : K (Pi.single b (1 : ℂ)) j = (c : ℂ) := coefficient_cast K hK b j
  calc
    (K (Pi.single b (1 : ℂ)) j * g (embed (E x)) i j).re =
        ((c : ℂ) * g (embed (E x)) i j).re :=
      congrArg (fun z : ℂ => (z * g (embed (E x)) i j).re) hCoefficient
    _ = c * (g (embed (E x)) i j).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    _ = E (Pi.single b (1 : ℝ)) j * (g (embed (E x)) i j).re := rfl

end ProjectiveTwistorEinsteinGerms.ActualConstantLinearRealRestriction


/- SAME-family real/complex finite primitive; original Leaf prefix preserved. -/
namespace ProjectiveTwistorEinsteinGerms.ActualGaussianRealFiniteSupport

open Module FixedTangent PlaneWaves LorentzWavePair ComplexConjugate CoordinateFields OrderZeroCurvature HighestSpinor
open GaussianCoordinateResidual ActualConstraintJets ActualGaussianFiniteCKAdapter
open ActualGaussianSelectedNativeJetVariation ActualGaussianSelectedMovingFrameVariation
open ActualGaussianSelectedOriginSpinMark ActualSelectedGaussianRealSlice
open CoordinateMetricNegation CoordinateMetricDilationFirstBridge MetricSolderLorentzReality
open MetricFrameOperations IndefiniteMetricFrame ActualTTGaussianFrameEquiv
open scoped BigOperators Topology Matrix.Norms.Elementwise
open Filter


/-- One complexSupport call and one hChoose call construct the SAME
VC/VG/s/u/p/g for all old REAL conclusions and this retained actual COMPLEX
ball geometry. No new analytic, Einstein, inverse, or frame witness input. -/
theorem exists_real_and_complex_finite_support (N : Nat) :
    ∃ rB : ℝ, 0 < rB ∧
    ∃ VC : Fin 16 → ActualConstraintAnalyticExistence.NativePoint
        (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
    ∃ r : ℝ, 0 < r ∧ r ≤ rB ∧
    ∃ VG : Fin 45 → NativePoint (ActualFiniteWaveConstraintData.parameterCount N) → ℂ,
      ActualGaussianSelectedZeroAmplitudeConstraint.SelectedContract N rB VC r VG ∧
      ∃ rho : ℝ, 0 < rho ∧ rho ≤ r ∧
      ∀ delta : ℝ, 0 < delta → ∀ (U : SelectedWaveReadouts.Records N) (Lambda : ℝ),
      ∃ s : ℝ, 1 < s ∧ ∃ u : SelectedLorentzPrefix.Parameters N × ℝ,
      let p := realParameter N u
      let g := metricDilation (s : ℂ) (-(metricFamily N VG p))
      u ∈ Metric.ball 0 rho ∧ p ∈ Metric.ball 0 rho ∧
      u ∈ Metric.ball 0 delta ∧ p ∈ Metric.ball 0 delta ∧
      g 0 = -(metricFamily N VG p 0) ∧
      ∃ hD : Admissible (originGram N VG p),
      ∃ hSym : ∀ a b, originGram N VG p a b = originGram N VG p b a,
      sigmaMatrix (originGram N VG p) = originGram N VG p ∧
      (∀ x : Point, kappa (movingSolder N VG p x) = movingSolder N VG p (sigma x)) ∧
      (∀ label : FullSpinGroup.Spin, (markedFrame N VG p hD hSym label).1 = label ∧
        (∀ t : FullSpinSolder.TensorSpace,
          (markedFrame N VG p hD hSym label).2 t = spinSolder N VG p label t) ∧
        ∀ t v : FullSpinSolder.TensorSpace,
          pair (g 0) ((markedFrame N VG p hD hSym label).2 t)
            ((markedFrame N VG p hD hSym label).2 v) =
          pair FixedTangent.metric (FullSpinSolder.tensorEquiv t) (FullSpinSolder.tensorEquiv v)) ∧
      (markedFrame N VG p hD hSym FullSpinGroup.central).2 =
        (markedFrame N VG p hD hSym 1).2 ∧
      markedFrame N VG p hD hSym FullSpinGroup.central ≠ markedFrame N VG p hD hSym 1 ∧
      (∃ epsilon : ℝ, 0 < epsilon ∧ ∀ x ∈ Metric.ball (0 : Index → ℝ) epsilon,
        (∀ a b, AnalyticAt ℝ (fun y => RealCoordinateMetricRestriction.metric g y a b) x) ∧
        (∀ a b, RealCoordinateMetricRestriction.metric g x a b =
          RealCoordinateMetricRestriction.metric g x b a) ∧
        (RealCoordinateMetricRestriction.metric g x).det ≠ 0 ∧
        (∀ a b, AnalyticAt ℝ (fun y => RealCoordinateCurvatureRestriction.ricci
          (RealCoordinateMetricRestriction.metric g) y a b) x) ∧
        (∀ a b, RealCoordinateCurvatureRestriction.ricci (RealCoordinateMetricRestriction.metric g) x a b =
          Lambda * RealCoordinateMetricRestriction.metric g x a b) ∧
        ∃ B : Basis (Fin 4) ℝ (Index → ℝ),
          (∀ j, RealCoordinateMetricRestriction.embed (B j) =
            S (MetricSolder.solder (physicalGram (g (RealCoordinateMetricRestriction.embed x)))
              (PhysicalFrame.frame j))) ∧
          (∀ j l : Fin 4, RealGaussianLorentzBasis.realPair
            (RealCoordinateMetricRestriction.metric g x) (B j) (B l) =
            if j = l then (if j = 0 then 1 else -1) else 0) ∧
          (∀ a : Index → ℝ, (∀ b, RealGaussianLorentzBasis.realPair
            (RealCoordinateMetricRestriction.metric g x) a b = 0) → a = 0) ∧
          (∀ b : Index → ℝ, (∀ a, RealGaussianLorentzBasis.realPair
            (RealCoordinateMetricRestriction.metric g x) a b = 0) → b = 0) ∧
          (∀ k (v : CoordinateCovariantJets.Slots k → Index),
            (RealCoordinateCurvatureRestriction.nativeJet (RealCoordinateMetricRestriction.metric g) k x v : ℂ) =
              CoordinateCovariantJets.nativeJet g (ordinaryInverse g) k (RealCoordinateMetricRestriction.embed x) v) ∧
          ∀ k (v : CoordinateCovariantJets.Slots k → Index), AnalyticAt ℝ (fun y =>
            RealCoordinateCurvatureRestriction.nativeJet (RealCoordinateMetricRestriction.metric g) k y v) x) ∧
      (∃ epsilonC : ℝ, 0 < epsilonC ∧
        ∀ x ∈ Metric.ball (0 : Point) epsilonC,
          (∀ a b, AnalyticAt ℂ (fun y => g y a b) x) ∧ (g x).det ≠ 0 ∧
          (∀ a b, g x a b = g x b a) ∧
          ∀ a b, WaveMetricGeometry.ricci g (ordinaryInverse g) x a b =
            (Lambda : ℂ) * g x a b) ∧
      ∀ k : Fin (N + 1),
      let AP : HighestSpinor.Array k.val := fun v w =>
        readPlus (realTensor N VG s p k.val (fun i => (v (.inl i), w i)))
          (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
      let AM : HighestSpinor.Array k.val := fun v w =>
        readMinus (realTensor N VG s p k.val (fun i => (w i, v (.inl i))))
          (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))
      record (average AP) = U k ∧ record (average AM) = fun a => conj (U k a) := by
  obtain ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, rhoC, hRhoC, hRhoCr, hChoose⟩ :=
    ActualGaussianComplexFiniteSupport.exists_complex_finite_support N
  obtain ⟨rhoR, hRhoR, _hRhoRr, hReal⟩ :=
    same_selected_real_metric_and_readouts N rB VC r VG hr hContract
  let rho := min rhoC rhoR
  have hRho : 0 < rho := lt_min hRhoC hRhoR
  refine ⟨rB, hrB, VC, r, hr, hrrB, VG, hContract, rho, hRho,
    (min_le_left rhoC rhoR).trans hRhoCr, ?_⟩
  intro delta hDelta U Lambda
  obtain ⟨s, hs, u, epsilonC, hEpsilonC, huC, hpC, huSmall, hpSmall, hGeometry,
    hOrigin, hGram, _hSolder, _hDComplex, _hSymComplex, _hMarkComplex, hPlus⟩ :=
    hChoose (min rhoR delta) (lt_min hRhoR hDelta) U Lambda
  let p := realParameter N u
  let f : MetricField := -(metricFamily N VG p)
  let g := metricDilation (s : ℂ) f
  have huR : u ∈ Metric.ball 0 rhoR := Metric.ball_subset_ball (min_le_left rhoR delta) huSmall
  have hpR : p ∈ Metric.ball 0 rhoR := Metric.ball_subset_ball (min_le_left rhoR delta) hpSmall
  have huDelta : u ∈ Metric.ball 0 delta := Metric.ball_subset_ball (min_le_right rhoR delta) huSmall
  have hpDelta : p ∈ Metric.ball 0 delta := Metric.ball_subset_ball (min_le_right rhoR delta) hpSmall
  have huRho : u ∈ Metric.ball 0 rho := by
    rw [Metric.mem_ball]
    exact lt_min (Metric.mem_ball.mp huC) (Metric.mem_ball.mp huR)
  have hpRho : p ∈ Metric.ball 0 rho := by
    rw [Metric.mem_ball]
    exact lt_min (Metric.mem_ball.mp hpC) (Metric.mem_ball.mp hpR)
  obtain ⟨_hf, _hfd, _hfsym, hReflectionF, hD, hSym, hRealGram, hIntertwine,
    _hRealGramBasis, hLabel, hSolder, hPair, hCenterEq, hCenterNe, _hGraphF⟩ := hReal u huR
  have hReflectionG : ∀ᶠ x : Point in 𝓝 0, ∀ a b, conj (g (kappa x) a b) = g x a b :=
    reflection_dilation s f hReflectionF
  have hAt0 := hGeometry 0 (Metric.mem_ball_self hEpsilonC)
  have hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) (0 : Point) := hAt0.1
  have hd : (g 0).det ≠ 0 := hAt0.2.1
  have hSymGerm : ∀ᶠ x : Point in 𝓝 0, ∀ a b, g x a b = g x b a := by
    have hLocal : ∀ᶠ x : Point in 𝓝 0, x ∈ Metric.ball (0 : Point) epsilonC :=
      Metric.ball_mem_nhds (0 : Point) hEpsilonC
    filter_upwards [hLocal] with x hx
    exact (hGeometry x hx).2.2.1
  have hEinstein : ∀ᶠ x : Point in 𝓝 0, ∀ a b,
      WaveMetricGeometry.ricci g (ordinaryInverse g) x a b = (Lambda : ℂ) * g x a b := by
    have hLocal : ∀ᶠ x : Point in 𝓝 0, x ∈ Metric.ball (0 : Point) epsilonC :=
      Metric.ball_mem_nhds (0 : Point) hEpsilonC
    filter_upwards [hLocal] with x hx
    exact (hGeometry x hx).2.2.2
  have hGramG : physicalGram (g 0) = originGram N VG p := hGram
  have hDG : Admissible (physicalGram (g 0)) := by
    rw [hGramG]
    exact hD
  obtain ⟨hRealBall, hCastNative⟩ :=
    real_geometry g Lambda hg hd hReflectionG hSymGerm hDG hEinstein
  have hTensor : ∀ k D, realTensor N VG s p k D =
      ActualGaussianSelectedDilationReadouts.tensor N VG (s : ℂ) p k D :=
    real_tensor_eq N VG s p hCastNative
  have hTensorConj (k : ℕ) (D : Fin k → Index) :
      ActualNativeConjugateReadouts.tensor g k D =
        ActualGaussianSelectedDilationReadouts.tensor N VG (s : ℂ) p k D := by
    funext a b c d
    unfold ActualNativeConjugateReadouts.tensor
    rw [hGramG]
    rfl
  have hGraphG := ActualNativeConjugateReadouts.minus_records_conj g hg hd hReflectionG hDG
  have hOrigin' : g 0 = -(metricFamily N VG p 0) := by
    simpa only [g, f, p, realParameter] using! hOrigin
  have hMarks : ∀ label : FullSpinGroup.Spin, (markedFrame N VG p hD hSym label).1 = label ∧
      (∀ t : FullSpinSolder.TensorSpace,
        (markedFrame N VG p hD hSym label).2 t = spinSolder N VG p label t) ∧
      ∀ t v : FullSpinSolder.TensorSpace,
        pair (g 0) ((markedFrame N VG p hD hSym label).2 t)
          ((markedFrame N VG p hD hSym label).2 v) =
        pair FixedTangent.metric (FullSpinSolder.tensorEquiv t) (FullSpinSolder.tensorEquiv v) := by
    intro label
    refine ⟨hLabel label, hSolder label, ?_⟩
    intro t v
    have hPairOrigin := congrArg (fun A : Matrix Index Index ℂ =>
      pair A ((markedFrame N VG p hD hSym label).2 t)
        ((markedFrame N VG p hD hSym label).2 v)) hOrigin'
    have hPairBase : pair (-(metricFamily N VG p 0))
        ((markedFrame N VG p hD hSym label).2 t) ((markedFrame N VG p hD hSym label).2 v) =
        pair FixedTangent.metric (FullSpinSolder.tensorEquiv t) (FullSpinSolder.tensorEquiv v) := hPair label t v
    exact hPairOrigin.trans hPairBase
  have hComplexPlus : ∀ k : Fin (N + 1),
      record (average (plusArray k.val (ActualGaussianSelectedDilationReadouts.tensor N VG (s : ℂ) p k.val))) = U k := by
    intro k
    exact hPlus k
  have hComplexGraph : ∀ k : ℕ,
      record (average (minusArray k (ActualNativeConjugateReadouts.tensor g k))) =
        fun a => conj (record (average (plusArray k (ActualNativeConjugateReadouts.tensor g k))) a) := by
    intro k
    exact hGraphG k
  have hRecords : ∀ k : Fin (N + 1),
      record (average (plusArray k.val (realTensor N VG s p k.val))) = U k ∧
      record (average (minusArray k.val (realTensor N VG s p k.val))) = fun a => conj (U k a) :=
    records_transport N (fun k => realTensor N VG s p k)
      (fun k => ActualGaussianSelectedDilationReadouts.tensor N VG (s : ℂ) p k)
      (fun k => ActualNativeConjugateReadouts.tensor g k) U hTensor hTensorConj hComplexPlus hComplexGraph
  exact ⟨s, hs, u, huRho, hpRho, huDelta, hpDelta, hOrigin',
    hD, hSym, hRealGram, hIntertwine, hMarks, hCenterEq, hCenterNe, hRealBall,
    ⟨epsilonC, hEpsilonC, hGeometry⟩, hRecords⟩

end ProjectiveTwistorEinsteinGerms.ActualGaussianRealFiniteSupport
