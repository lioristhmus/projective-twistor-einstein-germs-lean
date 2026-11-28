module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_direct_cartan_taylor_construction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_4_coeff_records_determine_formal_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_of_remainder
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_actual_cartan_normal_taylor
public import ProjectiveTwistorEinsteinGerms.Formal.OriginalCoefficientAlgebra

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section ActualCartanNormalTaylor

open FixedTangent PlaneWaves CoordinateFields Spinor Filter
open scoped Topology

/-- Analyticity at the mark follows from the actual marked normal chart. -/
theorem S_6_3_direct_cartan_taylor_construction_v1.cartanMetricAnalyticAtOrigin {Λ : ℂ} {g : MetricField} {ρ : ℝ}
    (h : IsMarkedNormalEinsteinOn Λ g ρ) :
    ∀ i j, AnalyticAt ℂ (fun x => g x i j) 0 :=
  (h.2.2 0 (Metric.mem_ball_self h.1)).1


end ActualCartanNormalTaylor

section CartanTaylorAmplitude

open FixedTangent Spinor FiniteCurvature Amplitude Filter
open FormalOriginalCoefficientAlgebra FormalOriginalCompletedCurvature
open FormalMetricNaturality FormalPrescribedMetric
open scoped Topology

section Records

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

def S_6_3_direct_cartan_taylor_construction_v1.amplitudeMixedInput {n m : ℕ} (z : R) (U : MixedInput ℂ n m) : MixedInput R n m :=
  z • mapMixedInput (Algebra.ofId ℂ R) n m U

theorem S_6_3_direct_cartan_taylor_construction_v1.amplitudeMixedInput_component {n m : ℕ} (z : R) (U : MixedInput ℂ n m)
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    mixedComponent R n m i j (amplitudeMixedInput z U) =
      z * algebraMap ℂ R (mixedComponent ℂ n m i j U) := by
  rw [amplitudeMixedInput, map_smul, mixedComponent_mapMixedInput, smul_eq_mul]
  rfl

private theorem S_6_3_direct_cartan_taylor_construction_v1.amplitudeMixedInput_map {n m : ℕ} (φ : R →ₐ[ℂ] S) (z : R)
    (U : MixedInput ℂ n m) :
    mapMixedInput φ n m (amplitudeMixedInput z U) = amplitudeMixedInput (φ z) U := by
  apply mixedComponent_ext S
  intro i j
  simp only [mixedComponent_mapMixedInput, amplitudeMixedInput_component, map_mul, AlgHom.commutes]

private theorem S_6_3_direct_cartan_taylor_construction_v1.amplitudeMixedInput_complex {n m : ℕ} (z : ℂ) (U : MixedInput ℂ n m) :
    amplitudeMixedInput z U = z • U := by
  apply mixedComponent_ext ℂ
  intro i j
  simp only [amplitudeMixedInput_component, Algebra.algebraMap_self_apply, map_smul, smul_eq_mul]

/-- The two complete lists are extended using the same amplitude scalar. -/
def S_6_3_direct_cartan_taylor_construction_v1.amplitudeFreeLists (z : R) (U : FreeLists ℂ) : FreeLists R :=
  fun r => (amplitudeMixedInput z (U r).1, amplitudeMixedInput z (U r).2)

theorem S_6_3_direct_cartan_taylor_construction_v1.amplitudeFreeLists_map (φ : R →ₐ[ℂ] S) (z : R) (U : FreeLists ℂ) :
    mapFreeLists φ (amplitudeFreeLists z U) = amplitudeFreeLists (φ z) U := by
  funext r
  exact Prod.ext (amplitudeMixedInput_map φ z (U r).1) (amplitudeMixedInput_map φ z (U r).2)

theorem S_6_3_direct_cartan_taylor_construction_v1.amplitudeFreeLists_complex (z : ℂ) (U : FreeLists ℂ) (r : ℕ) :
    amplitudeFreeLists z U r = (z • (U r).1, z • (U r).2) :=
  Prod.ext (amplitudeMixedInput_complex z (U r).1) (amplitudeMixedInput_complex z (U r).2)

/-- Both projection rows over the coefficient algebra carry the same amplitude factors. -/
theorem S_6_3_direct_cartan_taylor_construction_v1.amplitudeAssignment (z : R) (U : FreeLists ℂ) (Λ : ℂ)
    (r : ℕ) (u : ProjectionRow r) :
    originalAssignment (amplitudeFreeLists z U) (z * algebraMap ℂ R Λ) (.inr ⟨r, u⟩) =
      z * algebraMap ℂ R (originalAssignment U Λ (.inr ⟨r, u⟩)) := by
  rcases u with ⟨t, k⟩
  match t with
  | 0 => simp [originalAssignment, amplitudeFreeLists, amplitudeMixedInput_component]
  | 1 => simp [originalAssignment, amplitudeFreeLists, amplitudeMixedInput_component]

end Records

/-- Spatial formal series with a polynomial amplitude coefficient at each multi-index. -/
def S_6_3_direct_cartan_taylor_construction_v1.polynomialAmplitudeMetric (U : FreeLists ℂ) (Λ : ℂ) :
    FormalNormalMetric.Metric (Polynomial ℂ) :=
  candidateMetric (amplitudeFreeLists Polynomial.X U) (Polynomial.X * Polynomial.C Λ)

theorem S_6_3_direct_cartan_taylor_construction_v1.polynomialAmplitudeMetric_map {R : Type*} [CommRing R] [Algebra ℂ R]
    (z : R) (U : FreeLists ℂ) (Λ : ℂ) :
    mapMetric (Polynomial.aeval z) (polynomialAmplitudeMetric U Λ) =
      candidateMetric (amplitudeFreeLists z U) (z * algebraMap ℂ R Λ) := by
  rw [polynomialAmplitudeMetric, mapMetric_candidateMetric, amplitudeFreeLists_map,
    map_mul, Polynomial.aeval_X, Polynomial.aeval_C]

/-- On any amplitude germ represented by one polynomial, Taylor truncation
is evaluation at the nilpotent parameter of the existing jet algebra. -/
theorem S_6_3_direct_cartan_taylor_construction_v1.cartanJetTrunc_of_polynomial_germ (h : T_6_jet_trunc_of_remainder)
    (N : ℕ) (f : ℂ → ℂ) (q : Polynomial ℂ) (hq : f =ᶠ[𝓝 (0 : ℂ)] fun ε => q.eval ε) :
    jetTrunc N f = Polynomial.aeval (parameter N) q := by
  change jetTrunc N f = Polynomial.aeval (AdjoinRoot.root (vanishingPolynomial N)) q
  rw [AdjoinRoot.aeval_eq]
  apply h N f (fun _ => 0) q analyticAt_const
  filter_upwards [hq] with ε he
  simp only [mul_zero, add_zero]
  exact he

end CartanTaylorAmplitude

section DirectCartanTaylorProof

open FixedTangent Amplitude Spinor Filter
open FormalMetricNaturality FormalPrescribedMetric
open scoped Topology

private theorem S_6_3_direct_cartan_taylor_construction_v1.candidateFreeRecords (h : T_a_4_coeff_records_determine_formal_metric)
    {R : Type} [CommRing R] [Algebra ℂ R] (U : FreeLists R) (Λ : R) :
    FreeRecordsOver (candidateMetric U Λ) Λ U := by
  obtain ⟨⟨g, hg, _⟩, complete⟩ := h R U Λ
  rw [candidate_eq_realization g hg.1 hg.2.1 U Λ
    (complete g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2)]
  exact hg.2.2.2

/-- The actual pair of contour records feeding the Cartan amplitude family. -/
def S_6_3_direct_cartan_taylor_construction_v1.cartanInputRecords (a : OriginalInputRep) : FreeLists ℂ :=
  fun r => (generationPlus a r, generationMinus a r)

/-- Each complex specialization of the common spatial series is the actual
spatial Taylor matrix of the Cartan witness on the buffered amplitude domain. -/
theorem S_6_3_direct_cartan_taylor_construction_v1.cartanTaylor_specialization
    (actualCartanNormalTaylor_eq_prescribed : T_2_4_actual_cartan_normal_taylor) {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {W : CartanGenerationWitness k}
    (hW : IsCartanGenerationWitness P a W)
    (p : GenerationParam k) (hp : p ∈ a.base)
    (ε : ℂ) (hε : ε ∈ Metric.closedBall (0 : ℂ) W.Tb) :
    ∃ h, mapMetric (Polynomial.aeval ε)
        (polynomialAmplitudeMetric (cartanInputRecords (a.input p)) (a.label p)) =
      ActualMarkedMetricTaylor.matrixTaylor (W.metric p ε) h := by
  obtain ⟨_, _, _, _, _, hAt⟩ := hW
  obtain ⟨_, hNormal, _, _, _, _, _, _, _, _, hPlus, hMinus⟩ := hAt p hp ε hε
  refine ⟨cartanMetricAnalyticAtOrigin hNormal, ?_⟩
  rw [polynomialAmplitudeMetric_map, Algebra.algebraMap_self_apply]
  symm
  apply actualCartanNormalTaylor_eq_prescribed hNormal
  intro r
  rw [amplitudeFreeLists_complex]
  exact Prod.ext (congrFun hPlus r) (congrFun hMinus r)

private theorem S_6_3_direct_cartan_taylor_construction_v1.cartanTaylor_jet_conditions
    (hComplete : T_a_4_coeff_records_determine_formal_metric)
    (N : ℕ) (a : OriginalInputRep) (Λ : ℂ) :
    IsFiniteGenerationMetric N Λ a (mapMetric (Polynomial.aeval (parameter N))
      (polynomialAmplitudeMetric (cartanInputRecords a) Λ)) := by
  rw [polynomialAmplitudeMetric_map]
  let U := amplitudeFreeLists (parameter N) (cartanInputRecords a)
  let L := generationFormalLambda N Λ
  change IsFiniteGenerationMetric N Λ a (candidateMetric U L)
  refine ⟨candidate_isMarkedMetric U L, FormalOriginalJacobiGauss.candidate_isGeodesicNormal U L,
    OriginalFormalEinstein.candidate_Einstein U L, ?_⟩
  intro r u
  exact (candidateFreeRecords hComplete U L r u).trans
    (amplitudeAssignment (parameter N) (cartanInputRecords a) Λ r u)

/-- Construct the finite spatial Taylor metric of the same Cartan witness at
each amplitude order, with its fixed mark, geodesic normalization, numerical
Einstein equation, and both complete amplitude-scaled curvature records. -/
theorem S_6_3_direct_cartan_taylor_construction_v1.constructDirectCartanTaylor
    (hComplete : T_a_4_coeff_records_determine_formal_metric)
    (hTrunc : T_6_jet_trunc_of_remainder)
    (hActual : T_2_4_actual_cartan_normal_taylor) : DirectCartanTaylorConstruction := by
  intro P k a W hW
  let G := fun p => polynomialAmplitudeMetric (cartanInputRecords (a.input p)) (a.label p)
  let J : CartanMetricJets k := fun N p => mapMetric (Polynomial.aeval (parameter N)) (G p)
  refine ⟨J, ?_⟩
  intro N p hp
  refine ⟨cartanTaylor_jet_conditions hComplete N (a.input p) (a.label p), ?_⟩
  let H : ℂ → FormalNormalMetric.Metric ℂ := fun ε => mapMetric (Polynomial.aeval ε) (G p)
  refine ⟨H, ?_, ?_⟩
  · have hPos : 0 < W.Tb := zero_lt_one.trans hW.1
    have hNear : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ Metric.closedBall (0 : ℂ) W.Tb :=
      Metric.closedBall_mem_nhds 0 hPos
    filter_upwards [hNear] with ε hε
    exact cartanTaylor_specialization hActual hW p hp ε hε
  · intro i j d
    let q := MvPowerSeries.coeff d (G p i j)
    change Polynomial.aeval (parameter N) q = jetTrunc N (fun ε => Polynomial.aeval ε q)
    symm
    apply cartanJetTrunc_of_polynomial_germ hTrunc N _ q
    exact Eventually.of_forall fun ε => congrFun (Polynomial.coe_aeval_eq_eval ε) q

/-- The Cartan metric jets exist for every Cartan witness (`fnc_directCartanTaylor` of
finite-normalization-cartan/v013), from three closed cards. -/
theorem S_6_3_direct_cartan_taylor_construction_v1
    (hComplete : T_a_4_coeff_records_determine_formal_metric)
    (hTrunc : T_6_jet_trunc_of_remainder)
    (hActual : T_2_4_actual_cartan_normal_taylor) :
    T_6_3_direct_cartan_taylor_construction :=
  S_6_3_direct_cartan_taylor_construction_v1.constructDirectCartanTaylor hComplete hTrunc hActual

end DirectCartanTaylorProof

end ProjectiveTwistorEinsteinGerms.Cards
