module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_universal_comparison_any_presentation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_two_sided_inverses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_cocycles_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_transverse_jet_cauchy_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_direct_cartan_taylor_construction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_metric_coefficient_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_normalized_jet_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_cauchy_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_value_at_one
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Proof of `T_6_3_universal_comparison_any_presentation_v1`

Assembles the universal Theorem 6.3 comparison and convergence bundle
`StoredTupleAgreementStrictV2 a F B` for any admissible presentation `P`
(`IsGenerationPresentation P`) strictly from the 13 Stage-1-closed §5/§6 comparison, two-sided
inverse, cocycle, transverse-jet Cauchy, and Taylor convergence cards.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

section UniversalComparisonAssembly

private instance (s : StoredRayComponent) : NormedSpace ℂ (StoredRayArgument s) := by
  cases s <;> first
  | exact (inferInstance : NormedSpace ℂ P9Pt)
  | exact (inferInstance : NormedSpace ℂ MPt)
  | exact (inferInstance : NormedSpace ℂ (MPt × K5Dir))
  | exact (inferInstance : NormedSpace ℂ (P9Pt × ℂ))

private instance (s : StoredRayComponent) : FiniteDimensional ℂ (StoredRayArgument s) := by
  cases s <;> first
  | exact (inferInstance : FiniteDimensional ℂ P9Pt)
  | exact (inferInstance : FiniteDimensional ℂ MPt)
  | exact (inferInstance : FiniteDimensional ℂ (MPt × K5Dir))
  | exact (inferInstance : FiniteDimensional ℂ (P9Pt × ℂ))

private theorem uc_fixedComponentAt {k : ℕ} {U : Set (GenerationParam k)} {R : ℝ}
    {D : GenerationDomains} {Y : GenerationParam k → ℂ → StoredRayTuple ℂ}
    (s : StoredRayComponent) (h : StoredRayAnalyticOn U R D Y s)
    {p : GenerationParam k} (hp : p ∈ U) (hR : 0 ≤ R) {x : StoredRayArgument s}
    (hx : x ∈ D.parent s) :
    AnalyticAt ℂ (fun z : ℂ × StoredRayArgument s => Y p z.1 s z.2) (0, x) := by
  have hall : componentAnalyticOn U R (D.parent s) (fun q ε => Y q ε s) := by
    cases s <;> exact h
  have hpair : AnalyticAt ℂ (fun z : ℂ × StoredRayArgument s => (p, z)) (0, x) :=
    analyticAt_const.prod analyticAt_id
  exact (hall (p, 0, x) ⟨hp, Metric.mem_closedBall_self hR, hx⟩).comp hpair

private theorem uc_truncCoeffAnalyticAt (hc : T_6_amp_coeff_spatial_deriv)
    (readCoeff : T_6_jet_coeff_trunc_formula) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (N m : ℕ) (h : m ≤ N) (Y : ℂ × E → ℂ) (x : E) (hx : AnalyticAt ℂ Y (0, x)) :
    AnalyticAt ℂ (fun y => jetCoeff N (jetTrunc N (fun ε => Y (ε, y))) m) x := by
  obtain ⟨r, hr, ball⟩ := Metric.eventually_nhds_iff.mp hx.eventually_analyticAt
  have rect : AnalyticOnNhd ℂ Y (Metric.ball (0 : ℂ) r ×ˢ Metric.ball x r) := by
    rintro ⟨ε, y⟩ ⟨he, hy⟩
    exact ball (by rw [Prod.dist_eq]; exact max_lt he hy)
  have eqn : (fun y => jetCoeff N (jetTrunc N (fun ε => Y (ε, y))) m) =
      (fun y => ampTaylorCoeff (fun ε => Y (ε, y)) m) := by
    funext y
    exact (readCoeff N _ m).trans (ite_eq_left h)
  rw [eqn]
  exact (hc E _ r Y Metric.isOpen_ball hr rect).1 m x (Metric.mem_ball_self hr)

private theorem uc_finiteStoredCoeffAt (hc : T_6_amp_coeff_spatial_deriv)
    (readCoeff : T_6_jet_coeff_trunc_formula) {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    (finite : IsLaunchFiniteSourceNormalization P a E F) (N m : ℕ) (hm : m ≤ N)
    (q : GenerationParam k) (hq : q ∈ F.nearby) (s : StoredRayComponent)
    (z : StoredRayArgument s) (hz : z ∈ (F.domain N q).core s) :
    AnalyticAt ℂ (fun v => jetCoeff N (F.X N q s v) m) z := by
  obtain ⟨bufF, _, _, _, _, Y, witness⟩ := finite.2.2 N q hq
  dsimp only at witness
  obtain ⟨_, _, _, _, _, holF, _, _, readF⟩ := witness
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ranges⟩ := bufF
  have ha := uc_fixedComponentAt (Y := fun (_ : GenerationParam 0) => Y) s (holF s)
    (p := 0) (Set.mem_univ _) (le_refl 0) ((ranges s).2.2.1 hz)
  apply (uc_truncCoeffAnalyticAt hc readCoeff N m hm (fun v => Y v.1 s v.2) z ha).congr
  filter_upwards [(ranges s).2.1.mem_nhds hz] with v hv
  exact congrArg (fun t => jetCoeff N t m) (readF s v hv).symm

private theorem uc_launchJointStoredJetFromSliceGerms
    (coeff : T_5_jet_coeff_basic)
    (hc : T_6_amp_coeff_spatial_deriv) (readCoeff : T_6_jet_coeff_trunc_formula)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {W : CartanGenerationWitness k}
    {F : FiniteGenerationNormalization k} {B : AnalyticGenerationNormalization k}
    (finite : IsLaunchFiniteSourceNormalization P a E F)
    (cartan : IsLaunchAnalyticNormalization P a W B)
    (spatial : ∀ N p, p ∈ storedJetComparisonBase F B → ∀ s x, x ∈ StoredSkyCore s →
      F.X N p s =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε s y)) :
    HasStoredJetGermMatch F B := by
  have hJ := finite.2.1
  obtain ⟨hB, bufB, tc, _, sky, holB, _⟩ := cartan
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ranges⟩ := bufB
  intro N p hp s x hx
  let D := F.jointCore N s ∩ (B.nearby ×ˢ B.D.core s)
  have hopen : IsOpen D := (hJ N s).1.inter (hB.1.prod (ranges s).2.1)
  have hcenter : (p, x) ∈ D := ⟨(hJ N s).2.1 ⟨hp.1, hx⟩, hp.2, sky s hx⟩
  obtain ⟨r, hr, box⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hcenter)
  have inside {q : GenerationParam k} {y : StoredRayArgument s}
      (hq : dist q p < r) (hy : dist y x < r) : (q, y) ∈ D :=
    box (by change dist (q, y) (p, x) < r; rw [Prod.dist_eq]; exact max_lt hq hy)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨r, hr, ?_⟩
  rintro ⟨q, y⟩ hqy
  rw [Prod.dist_eq, max_lt_iff] at hqy
  have hx0 : dist x x < r := by simpa using hr
  have hqF := ((hJ N s).2.2 _ (inside hqy.1 hx0).1).1
  have hqB := (inside hqy.1 hx0).2.1
  apply (coeff N).2.2.2.2.2
  intro m hm
  let f := fun z => jetCoeff N (F.X N q s z) m
  let g := fun z => jetCoeff N (jetTrunc N (fun ε => B.Y q ε s z)) m
  have hf : AnalyticOnNhd ℂ f (Metric.ball x r) := by
    intro z hz
    have inCore := ((hJ N s).2.2 _ (inside hqy.1 hz).1).2
    exact uc_finiteStoredCoeffAt hc readCoeff finite N m hm q hqF s z inCore
  have hg : AnalyticOnNhd ℂ g (Metric.ball x r) := by
    intro z hz
    have ha := uc_fixedComponentAt s (holB s) hqB (le_of_lt (lt_trans zero_lt_one tc))
      ((ranges s).2.2.1 (inside hqy.1 hz).2.2)
    exact uc_truncCoeffAnalyticAt hc readCoeff N m hm (fun v => B.Y q v.1 s v.2) z ha
  have germ : f =ᶠ[𝓝 x] g := by
    filter_upwards [spatial N q ⟨hqF, hqB⟩ s x hx] with z hz
    exact congrArg (fun t => jetCoeff N t m) hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_ball x r).isPreconnected (Metric.mem_ball_self hr) germ hqy.2

private theorem uc_sliceGermsOfNormalizations
    (hCartanTaylor : T_6_3_direct_cartan_taylor_construction)
    (hFormal : T_6_3_metric_coefficient_comparison)
    (hCompare : T_6_3_launch_normalized_jet_comparison)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {W : CartanGenerationWitness k}
    {F : FiniteGenerationNormalization k} {B : AnalyticGenerationNormalization k}
    (hP : IsGenerationPresentation P)
    (hE : HasSec5ExecutionTranscript P a E) (hW : IsCartanGenerationWitness P a W)
    (hF : IsLaunchFiniteSourceNormalization P a E F) (hB : IsLaunchAnalyticNormalization P a W B) :
    ∀ N p, p ∈ storedJetComparisonBase F B → ∀ s x, x ∈ StoredSkyCore s →
      F.X N p s =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε s y) := by
  obtain ⟨J, hJ⟩ := hCartanTaylor P k a W hW
  have hCoeff : ∀ N p, p ∈ storedJetComparisonBase F B → ∀ i j d,
      MvPowerSeries.coeff d (F.formalMetric N p i j) =
      MvPowerSeries.coeff d (J N p i j) := by
    intro N p hp
    obtain ⟨_, ⟨hFm, hFn, hFe, hFr⟩, _⟩ := hF.2.2 N p hp.1
    obtain ⟨⟨hJm, hJn, hJe, hJr⟩, _⟩ := hJ N p (hB.1.2.2 hp.2)
    exact hFormal N (JetAlgebra N) (AlgHom.id ℂ (JetAlgebra N))
      (generationFormalLambda N (a.label p)) (J N p) (F.formalMetric N p)
      hJm hJn hJe hFm hFn hFe (fun r u => (hFr r u).trans (hJr r u).symm)
  exact hCompare P hP k a E W F B J hE hW hF hB hJ hCoeff

private theorem uc_storedTupleAgreementStrictV2OfNormalizations
    (hTwoSided : T_6_3_two_sided_inverses_v1)
    (hCocycles : T_6_3_stored_cocycles_affine_v1)
    (hTransverse : T_6_3_transverse_jet_cauchy_v1)
    (hCartanTaylor : T_6_3_direct_cartan_taylor_construction)
    (hFormal : T_6_3_metric_coefficient_comparison)
    (hCompare : T_6_3_launch_normalized_jet_comparison)
    (hTail : T_6_3_cauchy_tail)
    (hTaylorHasSum : T_6_3_taylor_hasSum)
    (hValue : T_6_jet_trunc_value_at_one)
    (hCoeffBasic : T_5_jet_coeff_basic)
    (hSpatial : T_6_amp_coeff_spatial_deriv)
    (hCoeffRead : T_6_jet_coeff_trunc_formula)
    (hTruncate : T_6_jet_trunc_truncate)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {W : CartanGenerationWitness k}
    {F : FiniteGenerationNormalization k} {B : AnalyticGenerationNormalization k}
    (hP : IsGenerationPresentation P) (ha : IsGenerationInput a)
    (hE : HasSec5ExecutionTranscript P a E) (hW : IsCartanGenerationWitness P a W)
    (hF : IsLaunchFiniteSourceNormalization P a E F) (hB : IsLaunchAnalyticNormalization P a W B) :
    StoredTupleAgreementStrictV2 a F B := by
  have hSlices := uc_sliceGermsOfNormalizations hCartanTaylor hFormal hCompare hP hE hW hF hB
  have hGerms := uc_launchJointStoredJetFromSliceGerms hCoeffBasic hSpatial hCoeffRead hF hB hSlices
  have hBOrig := hB
  obtain ⟨⟨hFOpen, hFRetained, _⟩, hJoint, _⟩ := hF
  obtain ⟨⟨hBOpen, hBRetained, _⟩, hD, hTc, _, hSky, _, hAmplitude, hBound, _⟩ := hB
  have hOpen : IsOpen (storedJetComparisonBase F B) := hFOpen.inter hBOpen
  have hRetained : a.retained ⊆ storedJetComparisonBase F B := fun _ hp =>
    ⟨hFRetained hp, hBRetained hp⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hCore⟩ := hD
  let X (N : ℕ) (p : GenerationParam k) : StoredRayTuple (JetAlgebra N) :=
    fun s x => jetTrunc N (fun ε => B.Y p ε s x)
  have hX : IsStoredJetExtension F B X := by
    refine ⟨?_, fun _ _ _ _ _ _ => rfl⟩
    intro N s
    let A : Set (GenerationParam k × StoredRayArgument s) :=
      {z | X N z.1 s z.2 = F.X N z.1 s z.2}
    let V := interior (storedJetComparisonDomain F B N s ∩ A)
    refine ⟨V, isOpen_interior, ?_, fun _ hz => (interior_subset hz).1,
      fun z hz => (show z ∈ A from (interior_subset hz).2)⟩
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    have hDomainOpen : IsOpen (storedJetComparisonDomain F B N s) :=
      (hJoint N s).1.inter (hBOpen.prod (hCore s).2.1)
    have hDomain : storedJetComparisonDomain F B N s ∈ 𝓝 (p, x) :=
      hDomainOpen.mem_nhds ⟨(hJoint N s).2.1 ⟨hp.1, hx⟩, ⟨hp.2, hSky s hx⟩⟩
    have hSame := hGerms N p hp s x hx
    exact mem_interior_iff_mem_nhds.mpr (inter_mem hDomain hSame.symm)
  have hConv : ∀ p ∈ storedJetComparisonBase F B, ∀ s x, x ∈ B.D.core s →
      HasSum (ampTaylorCoeff (fun ε => B.Y p ε s x)) (B.Y p 1 s x) := by
    intro p hp s x hx
    have hxParent : x ∈ B.D.parent s := (hCore s).2.2.1 hx
    obtain ⟨hd, _⟩ := hAmplitude p hp.2 s x hxParent
    have h1 : ‖(1 : ℂ)‖ < B.Tc := by rw [norm_one]; exact hTc
    simpa only [one_pow, one_smul] using
      hTaylorHasSum ℂ (fun ε => B.Y p ε s x) B.Tc 1 hd h1
  have hCondTail : ∀ p ∈ storedJetComparisonBase F B, ∀ s x, x ∈ B.D.core s →
      ∀ MC : ℝ, (∀ ε : ℂ, ‖ε‖ = B.Tc → ‖B.Y p ε s x‖ ≤ MC) →
      ∀ Tstar : ℝ, 1 < Tstar → Tstar < B.Tc → ∀ N : ℕ,
        ‖B.Y p 1 s x - polynomialValueAtOne N (X N p s x)‖ ≤
          MC * (Tstar ^ (N + 1))⁻¹ / (1 - Tstar⁻¹) := by
    intro p hp s x hx MC hMC Tstar hTstar hTstarTc N
    have hxParent : x ∈ B.D.parent s := (hCore s).2.2.1 hx
    obtain ⟨hd, hc⟩ := hAmplitude p hp.2 s x hxParent
    obtain ⟨_, ht⟩ := hTail ℂ (fun ε => B.Y p ε s x) B.Tc Tstar MC hTstar hTstarTc hd hc hMC
    rw [hX.2 N p hp s x hx, hValue N (fun ε => B.Y p ε s x)]
    exact ht N
  have hInv1 := hTwoSided k P a W B ha hBOrig
  have hCoc2 := hCocycles k P a W B ha hBOrig
  have hTwoSidedAndCoc : HasStoredTwoSidedInversesAndCocycles a B :=
    ⟨hInv1.1, hInv1.2.1, hInv1.2.2.1, hInv1.2.2.2, hCoc2.1, hCoc2.2⟩
  have hJetBounds : HasTransverseJetCauchyBounds a B X :=
    hTransverse k P a W B (storedJetComparisonBase F B) X ha hBOrig hOpen hRetained
      Set.inter_subset_right (fun N p hp s x hx => hX.2 N p hp s x hx)
  refine ⟨X, hOpen, hRetained, hX, ?_, hConv, hCondTail, ?_, hTwoSidedAndCoc, hJetBounds⟩
  · intro n m h p _ s x _
    exact hTruncate n m h (fun ε => B.Y p ε s x)
  · exact ⟨B.bound, hBound, fun Tstar hTstar hTstarTc p hp s x hx N =>
      hCondTail p (hRetained hp) s x hx B.bound
        (hBound p hp s x ((hCore s).2.2.1 hx)) Tstar hTstar hTstarTc N⟩

end UniversalComparisonAssembly

/-- Proof of `T_6_3_universal_comparison_any_presentation_v1`. -/
theorem S_6_3_universal_comparison_any_presentation_v1_v1
    (hTwoSided : T_6_3_two_sided_inverses_v1)
    (hCocycles : T_6_3_stored_cocycles_affine_v1)
    (hTransverse : T_6_3_transverse_jet_cauchy_v1)
    (hCartanTaylor : T_6_3_direct_cartan_taylor_construction)
    (hFormal : T_6_3_metric_coefficient_comparison)
    (hCompare : T_6_3_launch_normalized_jet_comparison)
    (hTail : T_6_3_cauchy_tail)
    (hTaylorHasSum : T_6_3_taylor_hasSum)
    (hValue : T_6_jet_trunc_value_at_one)
    (hCoeffBasic : T_5_jet_coeff_basic)
    (hSpatial : T_6_amp_coeff_spatial_deriv)
    (hCoeffRead : T_6_jet_coeff_trunc_formula)
    (hTruncate : T_6_jet_trunc_truncate) :
    T_6_3_universal_comparison_any_presentation_v1 :=
  fun _ hP _ _ _ _ _ _ ha hE hW hF hB =>
    uc_storedTupleAgreementStrictV2OfNormalizations hTwoSided hCocycles hTransverse
      hCartanTaylor hFormal hCompare hTail hTaylorHasSum hValue
      hCoeffBasic hSpatial hCoeffRead hTruncate hP ha hE hW hF hB

end ProjectiveTwistorEinsteinGerms.Cards

end
