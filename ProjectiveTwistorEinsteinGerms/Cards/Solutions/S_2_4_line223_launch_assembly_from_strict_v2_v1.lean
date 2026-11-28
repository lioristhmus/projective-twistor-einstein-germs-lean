module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_line223_launch_assembly_from_strict_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_launch_finite_source_construction_from_strict_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_launch_direct_analytic_normalization_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_normalized_jet_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_direct_cartan_taylor_construction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_metric_coefficient_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_fixed_mark_isometric_iff_via
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_cohomologous_equivalence
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_marked_isometry_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_i_reconstruction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_comparison_induced_isometry
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_cauchy_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_value_at_one
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_truncate
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Proof of `T_2_4_line223_launch_assembly_from_strict_v2`

Assembles `LaunchGeneratedFamilyConclusionStrictV2` directly from
`T_6_2_launch_finite_source_construction_from_strict_v2` and the eighteen existing closed Section
2.4/3.1/4.1/4.3/5/6 theorem cards, keeping `HasStrictSec5ExecutionTranscriptV2 P a E`,
`HasAnalyticSec5Readouts a E`, and `HasMarkedReadoutMetrics a E` explicitly exposed on the same
transcript `E`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section StrictV2JointStoredJet

open Amplitude Filter
open scoped Topology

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

private theorem fixedComponentAt {k : ℕ} {U : Set (GenerationParam k)} {R : ℝ}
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

private theorem truncCoeffAnalyticAt (hc : T_6_amp_coeff_spatial_deriv)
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

private theorem finiteStoredCoeffAt (hc : T_6_amp_coeff_spatial_deriv)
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
  have ha := fixedComponentAt (Y := fun (_ : GenerationParam 0) => Y) s (holF s)
    (p := 0) (Set.mem_univ _) (le_refl 0) ((ranges s).2.2.1 hz)
  apply (truncCoeffAnalyticAt hc readCoeff N m hm (fun v => Y v.1 s v.2) z ha).congr
  filter_upwards [(ranges s).2.1.mem_nhds hz] with v hv
  exact congrArg (fun t => jetCoeff N t m) (readF s v hv).symm

private theorem launchJointStoredJetFromSliceGerms (coeff : T_5_jet_coeff_basic)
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
    exact finiteStoredCoeffAt hc readCoeff finite N m hm q hqF s z inCore
  have hg : AnalyticOnNhd ℂ g (Metric.ball x r) := by
    intro z hz
    have ha := fixedComponentAt s (holB s) hqB (le_of_lt (lt_trans zero_lt_one tc))
      ((ranges s).2.2.1 (inside hqy.1 hz).2.2)
    exact truncCoeffAnalyticAt hc readCoeff N m hm (fun v => B.Y q v.1 s v.2) z ha
  have germ : f =ᶠ[𝓝 x] g := by
    filter_upwards [spatial N q ⟨hqF, hqB⟩ s x hx] with z hz
    exact congrArg (fun t => jetCoeff N t m) hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_ball x r).isPreconnected (Metric.mem_ball_self hr) germ hqy.2

end StrictV2JointStoredJet

section StrictV2Assembly

open FixedTangent CoordinateFields Amplitude PlaneWaves Filter
open scoped Topology

private theorem finishStrictV2ChosenNormalization
    (hMetric : T_2_4_metric_level)
    (hVia : T_2_4_fixed_mark_isometric_iff_via)
    (hCech : T_3_1_cech_cohomologous_equivalence)
    (hContour : T_3_1_residue_contour_rep_independent)
    (hUnique : T_4_1_marked_isometry_uniqueness)
    (hInvariant : T_4_1_record_fixed_mark_invariant)
    (hReconstruct : T_4_3_i_reconstruction)
    (hRayIso : T_4_3_ray_comparison_induced_isometry)
    (hTail : T_6_3_cauchy_tail)
    (hValue : T_6_jet_trunc_value_at_one)
    (hCoeffBasic : T_5_jet_coeff_basic)
    (hSpatial : T_6_amp_coeff_spatial_deriv)
    (hCoeffRead : T_6_jet_coeff_trunc_formula)
    (hTruncate : T_6_jet_trunc_truncate)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    {F : FiniteGenerationNormalization k} {W : CartanGenerationWitness k}
    {B : AnalyticGenerationNormalization k}
    (ha : IsGenerationInput a)
    (hExStrict : HasStrictSec5ExecutionTranscriptV2 P a E)
    (hAn : HasAnalyticSec5Readouts a E)
    (hM : HasMarkedReadoutMetrics a E)
    (hW : IsCartanGenerationWitness P a W)
    (hF : IsLaunchFiniteSourceNormalization P a E F)
    (hB : IsLaunchAnalyticNormalization P a W B)
    (hSlices : ∀ N p, p ∈ storedJetComparisonBase F B → ∀ s x, x ∈ StoredSkyCore s →
      F.X N p s =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε s y)) :
    LaunchGeneratedFamilyConclusionStrictV2 P a := by
  have hF' := hF
  obtain ⟨⟨hFOpen, hFRetained, _⟩, hJoint, _⟩ := hF'
  have hB' := hB
  obtain ⟨⟨hBOpen, hBRetained, hBase⟩, hD, hTc, hTb, hSky, _, hAmplitude, hBound, hGeometry⟩ := hB'
  have hOpen : IsOpen (storedJetComparisonBase F B) := hFOpen.inter hBOpen
  have hRetained : a.retained ⊆ storedJetComparisonBase F B := fun _ hp =>
    ⟨hFRetained hp, hBRetained hp⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hCore⟩ := hD
  have hGerms := launchJointStoredJetFromSliceGerms hCoeffBasic hSpatial hCoeffRead hF hB hSlices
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
  refine ⟨E, W, F, B, X, hExStrict, hAn, hM, hW, hF, hB, hOpen, hRetained, hX, ?_, ?_, ?_⟩
  · intro n m h p _ s x _
    exact hTruncate n m h (fun ε => B.Y p ε s x)
  · intro Tstar hTstar hTstarTc p hp s x hx
    have hxParent : x ∈ B.D.parent s := (hCore s).2.2.1 hx
    obtain ⟨hd, hc⟩ := hAmplitude p (hBRetained hp) s x hxParent
    have hb := hBound p hp s x hxParent
    obtain ⟨hs, ht⟩ := hTail ℂ (fun ε => B.Y p ε s x) B.Tc Tstar B.bound
      hTstar hTstarTc hd hc hb
    refine ⟨hs, fun N => ?_⟩
    rw [hX.2 N p (hRetained hp) s x hx, hValue N (fun ε => B.Y p ε s x)]
    exact ht N
  · intro p hp
    have hpBase : p ∈ a.base := hBase hp.2
    have hOne : (1 : ℂ) ∈ Metric.closedBall 0 B.Tc := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_one]
      exact le_of_lt hTc
    have hOneB : (1 : ℂ) ∈ Metric.closedBall 0 W.Tb := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_one]
      exact le_of_lt (hTc.trans hTb)
    obtain ⟨hWg, _, _, _, _, _, _, _, hWr, hWrec, hWplus, hWminus⟩ :=
      hW.2.2.2.2.2 p hpBase 1 hOneB
    obtain ⟨_, _, _, _, _, _, _, _, hS, hSiso, hSbase, -, -, -, -⟩ := hGeometry p hp.2 1 hOne
    simp only [one_mul, one_smul] at hWg hWr hWplus hWminus hS
    obtain ⟨⟨g, hgRec, hg⟩, _⟩ := hReconstruct (a.label p) K5Chart inferInstance (B.ray p 1) hS
    have hIso : FixedMarkIsometric g (W.metric p 1) := (hVia g (W.metric p 1)).2
      ⟨RayHom.base (B.comparison p 1), hRayIso (a.label p) K5Chart inferInstance
        (B.ray p 1) hS K5Chart inferInstance (W.ray p 1) hWr
        g (W.metric p 1) hgRec hWrec (B.comparison p 1) hSiso⟩
    obtain ⟨hgp, hgm⟩ := hInvariant (a.label p) g (W.metric p 1) hg hWg hIso
    have hgpOriginal := hgp.trans hWplus
    have hgmOriginal := hgm.trans hWminus
    refine ⟨hS, hSiso, hSbase, g, hgRec, hg, hIso, hgpOriginal, hgmOriginal, ?_, ?_⟩
    · have horig : IsOriginalInput (a.input p) := ha.2.2.2.2.1 p hpBase
      obtain ⟨g₀, _, h₀p, h₀m, δ, ρ, hrep, heq⟩ :=
        (hMetric (a.label p)).1 (a.input p) horig
      let gp := germPlusRecord (a.label p) g₀
      let gm := germMinusRecord (a.label p) g₀
      let ap := (a.input p).1
      let am := (a.input p).2
      have reverseCech (m : ℤ) (u v : {q : CechClassRep // IsCechClassRep q})
          (h : CechClassRepEquiv m u.1 v.1) : CechClassRepEquiv m v.1 u.1 :=
        @Equivalence.symm _ _ (hCech m) u v h
      have ep : CechCohomologous 2 ap.1 ap.2.1 ap.2.2 δ ρ (residueEncoderPlus gp) :=
        reverseCech 2 ⟨(germInput (a.label p) g₀ δ ρ).1, hrep.1⟩ ⟨ap, horig.1⟩ heq.1
      have em : CechCohomologous (-6) am.1 am.2.1 am.2.2 δ ρ (residueEncoderMinus gm) :=
        reverseCech (-6) ⟨(germInput (a.label p) g₀ δ ρ).2, hrep.2⟩ ⟨am, horig.2⟩ heq.2
      obtain ⟨_, _, _, hp₀⟩ := hContour.1.2 gp h₀p ap.1 ap.2.1 ap.2.2 δ ρ horig.1 ep
      obtain ⟨_, _, _, hm₀⟩ := hContour.2.2 gm h₀m am.1 am.2.1 am.2.2 δ ρ horig.2 em
      have egp : germPlusRecord (a.label p) g = gp := hgpOriginal.trans (funext hp₀)
      have egm : germMinusRecord (a.label p) g = gm := hgmOriginal.trans (funext hm₀)
      have same : germInput (a.label p) g δ ρ = germInput (a.label p) g₀ δ ρ := by
        unfold germInput
        rw [egp, egm]
      refine ⟨δ, ρ, ?_, ?_⟩
      · rw [same]
        exact hrep
      · rw [same]
        exact heq
    · intro g' hg' hplus hminus
      exact hUnique (a.label p) g g' hg hg'
        (hgpOriginal.trans hplus.symm) (hgmOriginal.trans hminus.symm)

/-- Proof of `T_2_4_line223_launch_assembly_from_strict_v2`. -/
theorem S_2_4_line223_launch_assembly_from_strict_v2_v1
    (hFiniteFromStrict : T_6_2_launch_finite_source_construction_from_strict_v2)
    (hAnalytic : T_6_2_launch_direct_analytic_normalization_v2)
    (hCompare : T_6_3_launch_normalized_jet_comparison)
    (hCartanTaylor : T_6_3_direct_cartan_taylor_construction)
    (hFormal : T_6_3_metric_coefficient_comparison)
    (hMetric : T_2_4_metric_level)
    (hVia : T_2_4_fixed_mark_isometric_iff_via)
    (hCech : T_3_1_cech_cohomologous_equivalence)
    (hContour : T_3_1_residue_contour_rep_independent)
    (hUnique : T_4_1_marked_isometry_uniqueness)
    (hInvariant : T_4_1_record_fixed_mark_invariant)
    (hReconstruct : T_4_3_i_reconstruction)
    (hRayIso : T_4_3_ray_comparison_induced_isometry)
    (hTail : T_6_3_cauchy_tail)
    (hValue : T_6_jet_trunc_value_at_one)
    (hCoeffBasic : T_5_jet_coeff_basic)
    (hSpatial : T_6_amp_coeff_spatial_deriv)
    (hCoeffRead : T_6_jet_coeff_trunc_formula)
    (hTruncate : T_6_jet_trunc_truncate) :
    T_2_4_line223_launch_assembly_from_strict_v2 := by
  intro hStrict
  obtain ⟨P, hP, hC, hProduce⟩ := hFiniteFromStrict hStrict
  have family : ∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      LaunchGeneratedFamilyConclusionStrictV2 P a := by
    intro k a ha
    obtain ⟨E, F, hExStrict, hAn, hM, hF⟩ := hProduce k a ha
    obtain ⟨W, B, hW, hB⟩ := hAnalytic P hP k a ha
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
    exact finishStrictV2ChosenNormalization hMetric hVia hCech hContour hUnique hInvariant
      hReconstruct hRayIso hTail hValue hCoeffBasic hSpatial hCoeffRead hTruncate
      ha hExStrict hAn hM hW hF hB
      (hCompare P hP k a E W F B J hExStrict.1 hW hF hB hJ hCoeff)
  refine ⟨P, hP, hC, family, fun Λ a ha => family 0 (singleGenerationInput Λ a) ?_⟩
  exact ⟨isOpen_univ, isCompact_singleton, Set.singleton_nonempty _, Set.subset_univ _,
    fun _ _ => ha, Or.inl rfl⟩

end StrictV2Assembly

end ProjectiveTwistorEinsteinGerms.Cards

end
