module

public import ProjectiveTwistorEinsteinGerms.Curvature.MixedWaveWeyl

/-! Actual spin-index conjugation and Lorentz wave pairing. -/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.LorentzWavePair

open FixedTangent PlaneWaves ComplexConjugate
open scoped BigOperators Topology

def sigma (v : Point) : Point := fun a => conj (v a.swap)

theorem sigma_sigma (v : Point) : sigma (sigma v) = v := by
  funext a
  simp [sigma]

theorem analyticAt_sigma (v : Point) : AnalyticAt ℝ sigma v := by
  apply AnalyticAt.pi
  intro a
  simpa only [sigma, Function.comp_apply, Complex.conjCLE_apply] using!
    (Complex.conjCLE.toContinuousLinearMap.analyticAt (v a.swap)).comp
      (f := fun w : Point => w a.swap)
      ((ContinuousLinearMap.proj a.swap : Point →L[ℝ] ℂ).analyticAt v)

theorem sigma_spinCovector (κ lam : SpinIndex → ℂ) :
    sigma (spinCovector κ lam) = spinCovector (fun a => conj (lam a)) (fun a => conj (κ a)) := by
  funext a
  simp [sigma, spinCovector, mul_comm]

theorem phase_sigma_sigma (k : Covector) (x : Point) :
    phase (sigma k) (sigma x) = conj (phase k x) := by
  simp only [phase, sigma, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [map_add, map_mul, Prod.swap]
  ring

theorem sigma_realNull_spinCovector (κ : SpinIndex → ℂ) :
    sigma (spinCovector κ (fun a => conj (κ a))) = spinCovector κ (fun a => conj (κ a)) := by
  funext a
  simp [sigma, spinCovector, mul_comm]

theorem phase_realNull_hermitian (κ : SpinIndex → ℂ) (x : Point) (hx : sigma x = x) :
    conj (phase (spinCovector κ (fun a => conj (κ a))) x) =
      phase (spinCovector κ (fun a => conj (κ a))) x := by
  have h := phase_sigma_sigma (spinCovector κ (fun a => conj (κ a))) x
  rw [sigma_realNull_spinCovector, hx] at h
  exact h.symm

theorem wave_sigma (amplitude : ℂ) (τ : ℝ) (k p : Covector) (x : Point) (a b : Index) :
    wave (conj amplitude) (-τ) (sigma k) (sigma p) (sigma x) a b =
      conj (wave amplitude τ k p x a.swap b.swap) := by
  have he : Complex.I * ((-τ : ℝ) : ℂ) * conj (phase k x) =
      conj (Complex.I * (τ : ℂ) * phase k x) := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  unfold wave
  rw [phase_sigma_sigma, he, Complex.exp_conj]
  simp only [sigma, map_mul]

theorem epsilonLower_conj (a b : SpinIndex) : conj (epsilonLower a b) = epsilonLower a b := by
  fin_cases a <;> fin_cases b <;> norm_num [epsilonLower]

def sigmaMatrix (M : Matrix Index Index ℂ) : Matrix Index Index ℂ :=
  fun a b => conj (M a.swap b.swap)

theorem sigmaMatrix_metric : sigmaMatrix FixedTangent.metric = FixedTangent.metric := by
  ext a b
  simp [sigmaMatrix, FixedTangent.metric, epsilonLower_conj, mul_comm]

theorem sigmaMatrix_sigmaMatrix (M : Matrix Index Index ℂ) : sigmaMatrix (sigmaMatrix M) = M := by
  ext a b
  simp [sigmaMatrix]

theorem sigmaMatrix_mul (M N : Matrix Index Index ℂ) :
    sigmaMatrix (M * N) = sigmaMatrix M * sigmaMatrix N := by
  ext a b
  simp only [sigmaMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [map_add, map_mul, Prod.swap]
  ring

theorem sigmaMatrix_one : sigmaMatrix (1 : Matrix Index Index ℂ) = 1 := by
  ext a b
  rcases a with ⟨a, a'⟩
  rcases b with ⟨b, b'⟩
  fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [sigmaMatrix, Matrix.one_apply]

theorem sigmaMatrix_inverse_of_real (M I : Matrix Index Index ℂ)
    (hM : sigmaMatrix M = M) (hMI : M * I = 1) (hIM : I * M = 1) : sigmaMatrix I = I := by
  have hr : M * sigmaMatrix I = 1 := by
    rw [← hM, ← sigmaMatrix_mul, hMI, sigmaMatrix_one]
  exact (left_inv_eq_right_inv hIM hr).symm

def sigmaCLM : Point →L[ℝ] Point := ContinuousLinearMap.pi (fun a =>
  Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj a.swap))

theorem sigmaCLM_apply (v : Point) : sigmaCLM v = sigma v := rfl

def hermitianSubspace : Submodule ℝ Point :=
  (sigmaCLM - ContinuousLinearMap.id ℝ Point).ker

theorem mem_hermitianSubspace (x : Point) : x ∈ hermitianSubspace ↔ sigma x = x := by
  change sigmaCLM x - x = 0 ↔ sigma x = x
  rw [sub_eq_zero, sigmaCLM_apply]

def pairedParameters {ι : Type*} (c : ι → ℂ) : ι ⊕ ι → ℂ :=
  Sum.elim c (fun j => conj (c j))

def pairedFrequency {ι : Type*} (τ : ι → ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim τ (fun j => -τ j)

def pairedCovectors {ι : Type*} (k : ι → Covector) : ι ⊕ ι → Covector :=
  Sum.elim k (fun j => sigma (k j))

theorem pairedParameters_zero {ι : Type*} : pairedParameters (0 : ι → ℂ) = 0 := by
  funext j
  cases j <;> simp [pairedParameters]

theorem pairedCovectors_spin {ι : Type*} (κ lam : ι → SpinIndex → ℂ) :
    pairedCovectors (fun j => spinCovector (κ j) (lam j)) =
      MixedWaveWeyl.mixedK κ lam (fun j a => conj (κ j a)) (fun j a => conj (lam j a)) := by
  funext j a
  cases j with
  | inl j => rfl
  | inr j => exact congrFun (sigma_spinCovector (κ j) (lam j)) a

section Family

variable {ι : Type*} [Fintype ι]
variable (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)

def pairedMetric (c : ι → ℂ) (x : Point) : Matrix Index Index ℂ :=
  FiniteWaveFamily.metric (pairedParameters amplitude) (pairedFrequency τ)
    (pairedCovectors k) (pairedCovectors p) (pairedParameters c, x)

def pairedInverse (c : ι → ℂ) (x : Point) : Matrix Index Index ℂ :=
  FiniteWaveFamily.inverse (pairedParameters amplitude) (pairedFrequency τ)
    (pairedCovectors k) (pairedCovectors p) (pairedParameters c, x)

def pairedDomain : Set ((ι → ℂ) × Point) := {u |
  (pairedParameters u.1, u.2) ∈ FiniteWaveFamily.domain
    (pairedParameters amplitude) (pairedFrequency τ) (pairedCovectors k) (pairedCovectors p)}

theorem analyticAt_pairedParameters (c : ι → ℂ) : AnalyticAt ℝ pairedParameters c := by
  apply AnalyticAt.pi
  intro j
  cases j with
  | inl j => exact (ContinuousLinearMap.proj j : (ι → ℂ) →L[ℝ] ℂ).analyticAt c
  | inr j =>
      exact (Complex.conjCLE.toContinuousLinearMap.analyticAt (c j)).comp
        (f := fun z : ι → ℂ => z j) ((ContinuousLinearMap.proj j : (ι → ℂ) →L[ℝ] ℂ).analyticAt c)

theorem analyticAt_pairedJoint (u : (ι → ℂ) × Point) :
    AnalyticAt ℝ (fun v : (ι → ℂ) × Point => (pairedParameters v.1, v.2)) u :=
  ((analyticAt_pairedParameters u.1).comp analyticAt_fst).prod analyticAt_snd

theorem pairedMetric_hermitian_expansion (c : ι → ℂ) (x : Point) (hx : sigma x = x) (a b : Index) :
    pairedMetric amplitude τ k p c x a b = FixedTangent.metric a b +
      ∑ j, (c j * wave (amplitude j) (τ j) (k j) (p j) x a b +
        conj (c j * wave (amplitude j) (τ j) (k j) (p j) x a.swap b.swap)) := by
  have hw (j : ι) : wave (conj (amplitude j)) (-τ j) (sigma (k j)) (sigma (p j)) x a b =
      conj (wave (amplitude j) (τ j) (k j) (p j) x a.swap b.swap) := by
    simpa only [hx] using wave_sigma (amplitude j) (τ j) (k j) (p j) x a b
  unfold pairedMetric FiniteWaveFamily.metric
  rw [Fintype.sum_sum_type]
  simp only [pairedParameters, pairedFrequency, pairedCovectors, Sum.elim_inl, Sum.elim_inr,
    hw, map_mul, Finset.sum_add_distrib]

theorem pairedMetric_reality (c : ι → ℂ) (x : Point) (hx : sigma x = x) :
    sigmaMatrix (pairedMetric amplitude τ k p c x) = pairedMetric amplitude τ k p c x := by
  ext a b
  change conj (pairedMetric amplitude τ k p c x a.swap b.swap) =
    pairedMetric amplitude τ k p c x a b
  rw [pairedMetric_hermitian_expansion amplitude τ k p c x hx a.swap b.swap,
    pairedMetric_hermitian_expansion amplitude τ k p c x hx a b]
  have hcc (z : ℂ) : conj (conj z) = z := by simp
  have hm : conj (FixedTangent.metric a.swap b.swap) = FixedTangent.metric a b :=
    congrFun (congrFun sigmaMatrix_metric a) b
  simp only [map_add, map_sum, hcc, Prod.swap_swap, hm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem pairedInverse_reality (c : ι → ℂ) (x : Point) (hx : sigma x = x)
    (hu : (c, x) ∈ pairedDomain amplitude τ k p) :
    sigmaMatrix (pairedInverse amplitude τ k p c x) = pairedInverse amplitude τ k p c x := by
  have hi := FiniteWaveFamily.inverse_on_domain (pairedParameters amplitude) (pairedFrequency τ)
    (pairedCovectors k) (pairedCovectors p) (pairedParameters c, x) hu
  exact sigmaMatrix_inverse_of_real _ _ (pairedMetric_reality amplitude τ k p c x hx) hi.1 hi.2

theorem analyticAt_pairedMetric (u : (ι → ℂ) × Point) (a b : Index) :
    AnalyticAt ℝ (fun v : (ι → ℂ) × Point => pairedMetric amplitude τ k p v.1 v.2 a b) u :=
  ((FiniteWaveFamily.analyticAt_metric_component (pairedParameters amplitude) (pairedFrequency τ)
    (pairedCovectors k) (pairedCovectors p) (pairedParameters u.1, u.2) a b).restrictScalars).comp
      (f := fun v : (ι → ℂ) × Point => (pairedParameters v.1, v.2)) (analyticAt_pairedJoint u)

theorem analyticAt_pairedInverse (u : (ι → ℂ) × Point)
    (hu : u ∈ pairedDomain amplitude τ k p) (a b : Index) :
    AnalyticAt ℝ (fun v : (ι → ℂ) × Point => pairedInverse amplitude τ k p v.1 v.2 a b) u :=
  ((FiniteWaveFamily.analyticAt_inverse_component (pairedParameters amplitude) (pairedFrequency τ)
    (pairedCovectors k) (pairedCovectors p) (pairedParameters u.1, u.2) hu a b).restrictScalars).comp
      (f := fun v : (ι → ℂ) × Point => (pairedParameters v.1, v.2)) (analyticAt_pairedJoint u)

theorem pairedDomain_open : IsOpen (pairedDomain amplitude τ k p) := by
  have h : Continuous (fun v : (ι → ℂ) × Point => (pairedParameters v.1, v.2)) :=
    continuous_iff_continuousAt.mpr (fun u => (analyticAt_pairedJoint u).continuousAt)
  exact (FiniteWaveFamily.domain_open (pairedParameters amplitude) (pairedFrequency τ)
    (pairedCovectors k) (pairedCovectors p)).preimage h

theorem zero_mem_pairedDomain (x : Point) : (0, x) ∈ pairedDomain amplitude τ k p := by
  change (pairedParameters 0, x) ∈ FiniteWaveFamily.domain _ _ _ _
  rw [pairedParameters_zero]
  exact FiniteWaveFamily.zero_mem_domain _ _ _ _ x

theorem analyticAt_pairedMetric_hermitian (u : (ι → ℂ) × ↥hermitianSubspace) (a b : Index) :
    AnalyticAt ℝ (fun v : (ι → ℂ) × ↥hermitianSubspace =>
      pairedMetric amplitude τ k p v.1 (v.2 : Point) a b) u := by
  have he : AnalyticAt ℝ (fun v : (ι → ℂ) × ↥hermitianSubspace => (v.1, (v.2 : Point))) u :=
    analyticAt_fst.prod ((hermitianSubspace.subtypeL.analyticAt u.2).comp analyticAt_snd)
  exact (analyticAt_pairedMetric amplitude τ k p (u.1, (u.2 : Point)) a b).comp
    (f := fun v : (ι → ℂ) × ↥hermitianSubspace => (v.1, (v.2 : Point))) he

theorem analyticAt_pairedInverse_hermitian (u : (ι → ℂ) × ↥hermitianSubspace)
    (hu : (u.1, (u.2 : Point)) ∈ pairedDomain amplitude τ k p) (a b : Index) :
    AnalyticAt ℝ (fun v : (ι → ℂ) × ↥hermitianSubspace =>
      pairedInverse amplitude τ k p v.1 (v.2 : Point) a b) u := by
  have he : AnalyticAt ℝ (fun v : (ι → ℂ) × ↥hermitianSubspace => (v.1, (v.2 : Point))) u :=
    analyticAt_fst.prod ((hermitianSubspace.subtypeL.analyticAt u.2).comp analyticAt_snd)
  exact (analyticAt_pairedInverse amplitude τ k p (u.1, (u.2 : Point)) hu a b).comp
    (f := fun v : (ι → ℂ) × ↥hermitianSubspace => (v.1, (v.2 : Point))) he

theorem pairedMetric_spin_eq_mixed (κ lam μ : ι → SpinIndex → ℂ) (c : ι → ℂ) (x : Point) :
    pairedMetric amplitude τ (fun j => spinCovector (κ j) (lam j))
      (fun j => spinCovector (κ j) (μ j)) c x =
      FiniteWaveFamily.metric (pairedParameters amplitude) (pairedFrequency τ)
        (MixedWaveWeyl.mixedK κ lam (fun j a => conj (κ j a)) (fun j a => conj (lam j a)))
        (MixedWaveWeyl.mixedP κ μ (fun j a => conj (κ j a)) (fun j a => conj (μ j a)))
        (pairedParameters c, x) := by
  unfold pairedMetric
  rw [pairedCovectors_spin κ lam, pairedCovectors_spin κ μ]
  rfl

end Family

end ProjectiveTwistorEinsteinGerms.LorentzWavePair

