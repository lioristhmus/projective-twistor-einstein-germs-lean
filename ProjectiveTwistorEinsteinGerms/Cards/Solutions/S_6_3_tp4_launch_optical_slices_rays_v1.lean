module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp4_launch_optical_slices_rays
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp4_launch_optical_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp4_native_optical_agreement_of_rays
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_optical_fundamental_eq_on_same_potential
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_optical_potential_constant_frame_change
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_optical_hit_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_optical_column
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_symmetric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_clocked_hessian_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_clocked_optical_fundamental
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_clocked_optical_fundamental_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_native_hessian_along_rays
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem tp4c_hitBase_flat_sky (c : Bool × Bool) {x : P9Pt} (hx0 : x 0 = 0)
    (hx1 : x 1 = 0) (hx3 : x 3 = 0) : hitBase c (generationFlatToPhysical x) = 0 := by
  have h0 : generationFlatToPhysical x 0 = 0 := by
    show -x 3 = 0
    rw [hx3, neg_zero]
  have h1 : generationFlatToPhysical x 1 = 0 := by
    show x 1 = 0
    exact hx1
  have h2 : generationFlatToPhysical x 2 = 0 := by
    show x 0 + x 4 * x 3 = 0
    rw [hx0, hx3, mul_zero, add_zero]
  funext q
  simp only [hitBase]
  split_ifs
  · rfl
  · exact h0
  · exact h1
  · exact h2

private theorem tp4c_analyticAt_hitBase (c : Bool × Bool) (v : P9Pt) :
    AnalyticAt ℂ (fun w : P9Pt => hitBase c w) v := by
  refine AnalyticAt.pi (f := fun q (w : P9Pt) => hitBase c w q) fun q => ?_
  simp only [hitBase]
  split_ifs
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (0 : Fin 5)).analyticAt v
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (1 : Fin 5)).analyticAt v
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (2 : Fin 5)).analyticAt v

private theorem tp4c_analyticAt_slice {k : ℕ} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {base : Set (GenerationParam k)} {Tc : ℝ} {parent : Set E}
    {Yc : GenerationParam k → ℂ → E → ℂ}
    (h : componentAnalyticOn base Tc parent Yc) {p : GenerationParam k}
    (hp : p ∈ base) (hTc : 0 ≤ Tc) {x : E} (hx : x ∈ parent) :
    AnalyticAt ℂ (fun e : ℂ × E => Yc p e.1 e.2) (0, x) := by
  have h1 : AnalyticAt ℂ (fun v : GenerationParam k × ℂ × E => Yc v.1 v.2.1 v.2.2)
      (p, (0 : ℂ), x) :=
    h (p, (0 : ℂ), x) (Set.mk_mem_prod hp (Set.mk_mem_prod (Metric.mem_closedBall_self hTc) hx))
  exact AnalyticAt.comp (g := fun v : GenerationParam k × ℂ × E => Yc v.1 v.2.1 v.2.2)
    (f := fun e : ℂ × E => (p, e)) h1 (analyticAt_const.prod analyticAt_id)

private theorem tp4c_compactSky_mem_chart {D : GenerationDomains} (hbuf : HasCommonSkyBuffer D)
    (i : K5Chart) {x : P9Pt} (hx : CompactModelSky x) : x ∈ D.chart i := by
  obtain ⟨-, hdr, -, -, ⟨δ, hδ, htube⟩, -⟩ := hbuf
  obtain ⟨⟨hs0, hs1, hs3⟩, h2, h4⟩ := hx
  apply htube i
  show ‖x 0‖ < δ ∧ ‖x 1‖ < δ ∧ ‖x 3‖ < δ ∧ ‖x 2‖ < D.directionRadius ∧
    ‖x 4‖ < D.directionRadius
  refine ⟨?_, ?_, ?_, lt_of_le_of_lt h2 hdr, lt_of_le_of_lt h4 hdr⟩
  · rw [hs0, norm_zero]
    exact hδ
  · rw [hs1, norm_zero]
    exact hδ
  · rw [hs3, norm_zero]
    exact hδ

private theorem tp4c_modelOverlap {D : GenerationDomains} (hdr : 1 < D.directionRadius)
    {i j : K5Chart} {x : P9Pt} (hx : CompactModelSkyOverlap i j x) : ModelSkyOverlap D i j x := by
  obtain ⟨⟨hs, h2, h4⟩, hov', ⟨hs', h2', h4'⟩⟩ := hx
  unfold ModelSkyOverlap ModelSkyIn
  exact ⟨⟨hs, h2.trans_lt hdr, h4.trans_lt hdr⟩, hov',
    ⟨hs', h2'.trans_lt hdr, h4'.trans_lt hdr⟩⟩

private theorem tp4c_central_facts {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {S : RayTuple K5Chart}
    (hbuf : HasCommonSkyBuffer D) (hG : IsStoredRayGeometry D Y S)
    (hC : IsActualCentralStorage D Y S) {i j : K5Chart} {x : P9Pt}
    (hx : CompactModelSkyOverlap i j x) :
    x ∈ S.2.1 i j ∧ storedPoint Y i j x = k5Transition i j x ∧
      Y (.multiplier i j false) x ≠ 0 ∧ storedEval Y false 0 = 0 ∧
      hitBase (P.physicalChart i) (storedMoser Y i false x) = 0 ∧
      hitBase (P.physicalChart j) (storedMoser Y j false (k5Transition i j x)) = 0 := by
  have hx' := hx
  obtain ⟨hx1, -, hx3⟩ := hx'
  have hxc := tp4c_compactSky_mem_chart hbuf i hx1
  have hx'c := tp4c_compactSky_mem_chart hbuf j hx3
  obtain ⟨-, hdr, -⟩ := hbuf
  have hmo := tp4c_modelOverlap hdr hx
  obtain ⟨U, _, _, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨hU, -, -, -, -, -, -, -, -, hrel⟩ := hG
  obtain ⟨hE0, -, -, -, -, hmos, hov⟩ := hC
  obtain ⟨hxO, hφ⟩ := hov i j x hmo
  obtain ⟨hφs, -, hmul, -⟩ := hrel i j x hxO
  have flat : ∀ (l : K5Chart) (z : P9Pt), z ∈ D.chart l → CompactModelSky z →
      hitBase (P.physicalChart l) (storedMoser Y l false z) = 0 := by
    intro l z hzc hz
    have hzU : z ∈ U l := by
      rw [hU]
      exact hzc
    obtain ⟨⟨hs0, hs1, hs3⟩, h2, h4⟩ := hz
    have hmodel : ModelSkyIn D z := by
      show z ∈ k5Sky ∧ ‖z 2‖ < D.directionRadius ∧ ‖z 4‖ < D.directionRadius
      exact ⟨⟨hs0, hs1, hs3⟩, lt_of_le_of_lt h2 hdr, lt_of_le_of_lt h4 hdr⟩
    rw [(hmos l z hzU hmodel).1]
    exact tp4c_hitBase_flat_sky _ hs0 hs1 hs3
  refine ⟨hxO, hφs.symm.trans hφ, ?_, hE0, flat i x hxc hx1, flat j _ hx'c hx3⟩
  intro h0
  rw [h0, zero_mul] at hmul
  exact zero_ne_one hmul

private theorem tp4c_angle_norm {D : GenerationDomains} (hdr : 1 < D.directionRadius)
    {x : P9Pt} (hx : CompactModelSky x) : ‖launchRayAngle x‖ < D.directionRadius := by
  obtain ⟨-, h2, h4⟩ := hx
  rw [pi_norm_lt_iff (lt_trans zero_lt_one hdr)]
  intro k
  fin_cases k
  · exact lt_of_le_of_lt h2 hdr
  · exact lt_of_le_of_lt h4 hdr

/-- **The light side inputs from the successor predicates.** -/
private theorem tp4_sideInputs_of {P : GenerationPresentation} {D : GenerationDomains}
    {Y : ℂ → StoredRayTuple ℂ} {phys S : ℂ → RayTuple K5Chart} {g : ℂ → MetricField}
    (hbuf : HasCommonSkyBuffer D)
    (hev : ∀ᶠ ε in 𝓝 (0 : ℂ), IsLaunchChartNormalization P D (Y ε) (phys ε) (S ε) ∧
      IsStoredRayGeometry D (Y ε) (S ε) ∧ IsLaunchFreshStoredOptics P D (Y ε) (S ε) (g ε) ∧
      IsActualCentralStorage D (Y ε) (S ε))
    (i j : K5Chart) (x : P9Pt) (hx : CompactModelSkyOverlap i j x)
    (hanMi : AnalyticAt ℂ (fun e : ℂ × P9Pt => storedMoser (Y e.1) i false e.2) ((0 : ℂ), x))
    (hanE : AnalyticAt ℂ (fun e : ℂ × MPt => storedEval (Y e.1) false e.2) ((0 : ℂ), (0 : MPt)))
    (hf : AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graph i) v.2)
      ((0 : ℂ), ((0 : MPt), launchRayAngle x)))
    (hW : ∀ s : Fin 2, AnalyticAt ℂ
      (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graphDirectionInverse i s) v.2)
      ((0 : ℂ), ((0 : MPt), launchRayAngle x)))
    (heavy : TP4HeavyInputs P D Y S i x) :
    TP4SideInputs P D Y phys S g i x := by
  obtain ⟨atMark, hOn, hK1⟩ := heavy
  have hbuf' := hbuf
  obtain ⟨hpr, hdr, -⟩ := hbuf'
  have hx' := hx
  obtain ⟨hx1, -, -⟩ := hx'
  obtain ⟨hN0, hG0, hFr0, hC0⟩ := hev.self_of_nhds
  obtain ⟨hxO, hpt0, -, hE0, hL0i, hL0j⟩ := tp4c_central_facts (P := P) hbuf hG0 hC0 hx
  have hs0 : launchRayStart P (Y 0) i x = 0 := by
    show storedEval (Y 0) false (hitBase (P.physicalChart i) (storedMoser (Y 0) i false x)) = 0
    rw [hL0i, hE0]
  have hin1 : ContinuousAt (fun e : ℂ × P9Pt =>
      (e.1, hitBase (P.physicalChart i) (storedMoser (Y e.1) i false e.2))) ((0 : ℂ), x) :=
    continuousAt_fst.prodMk
      ((tp4c_analyticAt_hitBase (P.physicalChart i) _).continuousAt.comp hanMi.continuousAt)
  have hc1 : ContinuousAt (fun e : ℂ × P9Pt => launchRayStart P (Y e.1) i e.2) ((0 : ℂ), x) :=
    ContinuousAt.comp_of_eq (g := fun e : ℂ × MPt => storedEval (Y e.1) false e.2)
      hanE.continuousAt hin1
      (by
        show ((0 : ℂ), hitBase (P.physicalChart i) (storedMoser (Y 0) i false x)) =
          ((0 : ℂ), (0 : MPt))
        rw [hL0i])
  have hstart : Tendsto (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) i v.2) (𝓝 ((0 : ℂ), x))
      (𝓝 0) := by
    have h : Tendsto (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) i v.2) (𝓝 ((0 : ℂ), x))
        (𝓝 (launchRayStart P (Y 0) i x)) := hc1.tendsto
    rw [hs0] at h
    exact h
  -- the fresh-optics ray at `(0, x)`
  have hray0 : ∃ (x' : ℂ → MPt) (U : Set ℂ), IsLaunchOpticsRay P (Y 0) (S 0) (g 0) i x x' U := by
    rcases hS0 : S 0 with ⟨U₀, O, φ, α, c, Q, G1, G2, G3, G4, G5⟩
    rw [hS0] at hN0 hFr0 hG0 hxO
    obtain ⟨-, -, hball⟩ := hN0
    obtain ⟨-, -, -, -, -, -, -, -, -, hrel⟩ := hG0
    obtain ⟨hφ, -⟩ := hrel i j x hxO
    obtain ⟨A, B, x', w, e, f, U, G, _, _, _, _, htsg, -, -, hFund, h0, -, hode, -, -, -, -, -,
      -, -, -, hconf⟩ := hFr0 i j x hxO
    have h1 : ‖storedEval (Y 0) false (hitBase (P.physicalChart i) (storedMoser (Y 0) i false x))‖ <
        D.pointRadius / 2 := by
      rw [hL0i, hE0, norm_zero]
      exact half_pos hpr
    have h2 : ‖storedEval (Y 0) false (hitBase (P.physicalChart j)
        (storedMoser (Y 0) j false (φ i j x)))‖ < D.pointRadius / 2 := by
      have hφ' : φ i j x = k5Transition i j x := hφ.trans hpt0
      rw [hφ', hL0j, hE0, norm_zero]
      exact half_pos hpr
    have hV0 : (0 : ℂ) ∈ U := hFund.2.1
    obtain ⟨hcvx, hin⟩ := hconf h1 h2
    have hx0 : x' 0 = launchRayStart P (Y 0) i x := by
      rw [launchRayStart, ← h0]
      exact ((hball (x' 0) (hin 0 hV0)).1).symm
    refine ⟨x', U, ?_⟩
    dsimp only [IsLaunchOpticsRay]
    exact ⟨A, B, w, e, f, G, htsg, hV0, hcvx, hx0, hode⟩
  -- the flat chart form near `x`
  have hα0 : (S 0).2.2.2.1 i =ᶠ[𝓝 x] k5AlphaCLM := by
    have hxc : x ∈ D.chart i := tp4c_compactSky_mem_chart hbuf i hx1
    rcases hS0 : S 0 with ⟨U₀, O, φ, α, c, Q, G1, G2, G3, G4, G5⟩
    rw [hS0] at hN0 hG0
    obtain ⟨hα, -⟩ := hN0
    obtain ⟨hU, -⟩ := hG0
    filter_upwards [(hbuf.2.2.2.1 i).mem_nhds hxc] with z hz
    have hzU : z ∈ U₀ i := by
      rw [hU]
      exact hz
    exact hα i z hzU
  exact ⟨hev.mono fun _ h => ⟨h.1, h.2.1⟩, hpr, tp4c_angle_norm hdr hx1, hstart, hf, hW, atMark,
    hOn, hK1, hs0, hray0, hα0⟩

/-- **Group 5, component `.optical i j false m n`, from the ray jet agreement.** -/
private theorem tp4_launchOpticalSlices_rays (tp4_launchOpticalSlices : (open FixedTangent PlaneWaves CoordinateFields Amplitude Filter in open scoped Topology in ∀ {k : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {E : Sec5ExecutionTranscript k}, ∀ {F : FiniteGenerationNormalization k}, ∀ {W : CartanGenerationWitness k}, ∀ {B : AnalyticGenerationNormalization k}, (T_5_3_optical_fundamental_eq_on_same_potential) → (T_5_3_optical_potential_constant_frame_change) → (T_6_3_optical_hit_jets) → (IsLaunchFiniteSourceNormalization P a E F) → (IsLaunchAnalyticNormalization P a W B) → ∀ (N : ℕ), ∀ (p : GenerationParam k), (p ∈ storedJetComparisonBase F B) → ∀ (i : K5Chart), ∀ (j : K5Chart), ∀ (m : Fin 2), ∀ (n : Fin 2), ∀ (x : P9Pt), (x ∈ StoredSkyCore (.optical i j false m n)) → (F.X N p (.multiplier i j false) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.multiplier i j false) y)) → (F.X N p (.hitTime i j) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.hitTime i j) y)) → (∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (Q : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
      TR4FiniteWitness P a E F N p L A Q Y →
        TP4NativeOpticalAgreement P N Y (B.Y p) Q (B.ray p) L.metric (W.metric p) i x) → F.X N p (.optical i j false m n) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j false m n) y))) (tp4_nativeOpticalAgreement_of_rays : T_5_3_native_optical_column → T_5_3_native_hessian_symmetric → T_5_3_native_clocked_hessian_analytic → T_5_3_native_clocked_optical_fundamental → T_6_3_clocked_optical_fundamental_jets → T_6_3_native_hessian_along_rays → T_6_3_tp4_native_optical_agreement_of_rays) {k : ℕ} {P : GenerationPresentation}
    {a : GenerationInput k} {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (uniq : T_5_3_optical_fundamental_eq_on_same_potential)
    (fc : T_5_3_optical_potential_constant_frame_change) (hit : T_6_3_optical_hit_jets)
    (col : T_5_3_native_optical_column) (hsym : T_5_3_native_hessian_symmetric)
    (han : T_5_3_native_clocked_hessian_analytic)
    (fund : T_5_3_native_clocked_optical_fundamental)
    (fundJ : T_6_3_clocked_optical_fundamental_jets) (along : T_6_3_native_hessian_along_rays)
    (hF : IsLaunchFiniteSourceNormalization P a E F) (hB : IsLaunchAnalyticNormalization P a W B)
    (N : ℕ) (p : GenerationParam k) (hp : p ∈ storedJetComparisonBase F B)
    (i j : K5Chart) (m n : Fin 2) (x : P9Pt) (hx : x ∈ StoredSkyCore (.optical i j false m n))
    (hMult : F.X N p (.multiplier i j false) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.multiplier i j false) y))
    (hTime : F.X N p (.hitTime i j) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.hitTime i j) y))
    (hGraph : F.X N p (.graph i) =ᶠ[𝓝 ((0 : MPt), launchRayAngle x)]
      fun y => jetTrunc N (fun ε => B.Y p ε (.graph i) y))
    (ray : ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (Q : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
      TR4FiniteWitness P a E F N p L A Q Y →
        LaunchRayJetAgreement P N Y (B.Y p) Q (B.ray p) L.metric (W.metric p) i x)
    (heavyF : ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (Q : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
      TR4FiniteWitness P a E F N p L A Q Y → TP4HeavyInputs P (F.domain N p) Y Q i x)
    (heavyB : TP4HeavyInputs P B.D (B.Y p) (B.ray p) i x) :
    F.X N p (.optical i j false m n) =ᶠ[𝓝 x]
      fun y => jetTrunc N (fun ε => B.Y p ε (.optical i j false m n) y) := by
  have hxS : CompactModelSkyOverlap i j x := hx
  have hx' := hxS
  obtain ⟨hx1, -, -⟩ := hx'
  have hpF : p ∈ F.nearby := hp.1
  have hpB : p ∈ B.nearby := hp.2
  have hF' := hF
  obtain ⟨-, hJoint, hFp⟩ := hF'
  obtain ⟨hbufF, -, -⟩ := hFp N p hpF
  have hB' := hB
  obtain ⟨-, hBbuf, hTc, -, -, hanB, -, -, hper⟩ := hB'
  have hTcpos : 0 < B.Tc := lt_trans zero_lt_one hTc
  have hq1 : ‖launchRayAngle x‖ ≤ 1 := by
    obtain ⟨-, h2, h4⟩ := hx1
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_
    fin_cases k
    · exact h2
    · exact h4
  have hgcore : (((0 : MPt), launchRayAngle x) : MPt × K5Dir) ∈ StoredSkyCore (.graph i) := by
    show ((0 : MPt), launchRayAngle x).1 = 0 ∧ ‖((0 : MPt), launchRayAngle x).2‖ ≤ 1
    exact ⟨rfl, hq1⟩
  -- analytic side inputs
  have hBbuf' := hBbuf
  obtain ⟨hprB, hdrB, -, -, -, hchMB, -, hball8B, _, -, hmB⟩ := hBbuf'
  have h0B : (0 : MPt) ∈ Metric.ball (0 : MPt) B.D.pointRadius := Metric.mem_ball_self hprB
  have hqB : ‖launchRayAngle x‖ < B.D.directionRadius := tp4c_angle_norm hdrB hx1
  have inB : TP4SideInputs P B.D (B.Y p) (W.ray p) (B.ray p) (W.metric p) i x := by
    refine tp4_sideInputs_of hBbuf ?_ i j x hxS ?_ ?_ ?_ ?_ heavyB
    · filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hTcpos] with ε hε
      obtain ⟨-, -, hN, -, hG, -, hC, hFr, -⟩ := hper p hpB ε hε
      exact ⟨hN, hG, hFr, hC⟩
    · exact AnalyticAt.pi (f := fun s (e : ℂ × P9Pt) => B.Y p e.1 (.moser i false s) e.2)
        fun s => tp4c_analyticAt_slice (E := P9Pt) (parent := B.D.parent (.moser i false s))
          (Yc := fun p' ε => B.Y p' ε (.moser i false s)) (hanB (.moser i false s)) hpB
          hTcpos.le ((hmB _).2.2.1 (hchMB i s (tp4c_compactSky_mem_chart hBbuf i hx1)))
    · exact AnalyticAt.pi (f := fun s (e : ℂ × MPt) => B.Y p e.1 (.evaluation false s) e.2)
        fun s => tp4c_analyticAt_slice (E := MPt) (parent := B.D.parent (.evaluation false s))
          (Yc := fun p' ε => B.Y p' ε (.evaluation false s)) (hanB (.evaluation false s)) hpB
          hTcpos.le ((hmB _).2.2.1 ((hball8B 0 h0B).1 false s))
    · exact tp4c_analyticAt_slice (E := MPt × K5Dir) (parent := B.D.parent (.graph i))
        (Yc := fun p' ε => B.Y p' ε (.graph i)) (hanB (.graph i)) hpB hTcpos.le
        ((hmB _).2.2.1 ((hball8B 0 h0B).2.2 i _ hqB).1)
    · intro s
      exact tp4c_analyticAt_slice (E := MPt × K5Dir)
        (parent := B.D.parent (.graphDirectionInverse i s))
        (Yc := fun p' ε => B.Y p' ε (.graphDirectionInverse i s))
        (hanB (.graphDirectionInverse i s)) hpB hTcpos.le
        ((hmB _).2.2.1 (((hball8B 0 h0B).2.2 i _ hqB).2.2 s))
  refine tp4_launchOpticalSlices uniq fc hit hF hB N p hp i j m n x hx hMult hTime ?_
  intro L A₀ Q Y hwit
  have hwit' := hwit
  obtain ⟨-, -, -, -, -, hanal, hev, -, hX⟩ := hwit'
  have hbufF' := hbufF
  obtain ⟨hprF, hdrF, -, -, -, hchMF, -, hball8F, _, -, hmF⟩ := hbufF'
  have h0F : (0 : MPt) ∈ Metric.ball (0 : MPt) (F.domain N p).pointRadius :=
    Metric.mem_ball_self hprF
  have hqF : ‖launchRayAngle x‖ < (F.domain N p).directionRadius := tp4c_angle_norm hdrF hx1
  have inF : TP4SideInputs P (F.domain N p) Y (generationPhysicalRay P (a.label p) L A₀) Q
      L.metric i x := by
    refine tp4_sideInputs_of hbufF ?_ i j x hxS ?_ ?_ ?_ ?_ (heavyF L A₀ Q Y hwit)
    · filter_upwards [hev] with ε hε
      obtain ⟨-, hN, -, hG, hFr, hC, -⟩ := hε
      exact ⟨hN, hG, hFr, hC⟩
    · exact AnalyticAt.pi (f := fun s (e : ℂ × P9Pt) => Y e.1 (.moser i false s) e.2)
        fun s => tp4c_analyticAt_slice (base := Set.univ) (Tc := 0) (E := P9Pt)
          (parent := (F.domain N p).parent (.moser i false s)) (p := (0 : GenerationParam 0))
          (Yc := fun _ ε => Y ε (.moser i false s)) (hanal (.moser i false s)) (Set.mem_univ _)
          le_rfl ((hmF _).2.2.1 (hchMF i s (tp4c_compactSky_mem_chart hbufF i hx1)))
    · exact AnalyticAt.pi (f := fun s (e : ℂ × MPt) => Y e.1 (.evaluation false s) e.2)
        fun s => tp4c_analyticAt_slice (base := Set.univ) (Tc := 0) (E := MPt)
          (parent := (F.domain N p).parent (.evaluation false s)) (p := (0 : GenerationParam 0))
          (Yc := fun _ ε => Y ε (.evaluation false s)) (hanal (.evaluation false s))
          (Set.mem_univ _) le_rfl ((hmF _).2.2.1 ((hball8F 0 h0F).1 false s))
    · exact tp4c_analyticAt_slice (base := Set.univ) (Tc := 0) (E := MPt × K5Dir)
        (parent := (F.domain N p).parent (.graph i)) (p := (0 : GenerationParam 0))
        (Yc := fun _ ε => Y ε (.graph i)) (hanal (.graph i)) (Set.mem_univ _) le_rfl
        ((hmF _).2.2.1 ((hball8F 0 h0F).2.2 i _ hqF).1)
    · intro s
      exact tp4c_analyticAt_slice (base := Set.univ) (Tc := 0) (E := MPt × K5Dir)
        (parent := (F.domain N p).parent (.graphDirectionInverse i s))
        (p := (0 : GenerationParam 0))
        (Yc := fun _ ε => Y ε (.graphDirectionInverse i s)) (hanal (.graphDirectionInverse i s))
        (Set.mem_univ _) le_rfl ((hmF _).2.2.1 (((hball8F 0 h0F).2.2 i _ hqF).2.2 s))
  -- the graph jets near `(0, q_x)`
  have hcG : (((0 : MPt), launchRayAngle x) : MPt × K5Dir) ∈ (F.domain N p).core (.graph i) :=
    ((hJoint N (.graph i)).2.2 (p, ((0 : MPt), launchRayAngle x))
      ((hJoint N (.graph i)).2.1 (Set.mk_mem_prod hpF hgcore))).2
  have hGJ : ∀ᶠ w in 𝓝 ((0 : MPt), launchRayAngle x),
      jetTrunc N (fun ε => Y ε (.graph i) w) = jetTrunc N (fun ε => B.Y p ε (.graph i) w) := by
    filter_upwards [hGraph, ((hmF (.graph i)).2.1).mem_nhds hcG] with w h1 h2
    exact (hX (.graph i) w h2).symm.trans h1
  exact tp4_nativeOpticalAgreement_of_rays col hsym han fund fundJ along N i inF inB hGJ
    (ray L A₀ Q Y hwit)

/-- The card `T_6_3_tp4_launch_optical_slices_rays`. -/
theorem S_6_3_tp4_launch_optical_slices_rays_v1
    (h1 : T_6_3_tp4_launch_optical_slices)
    (h2 : T_6_3_tp4_native_optical_agreement_of_rays)
    (h3 : T_5_3_optical_fundamental_eq_on_same_potential)
    (h4 : T_5_3_optical_potential_constant_frame_change)
    (h5 : T_6_3_optical_hit_jets)
    (h6 : T_5_3_native_optical_column)
    (h7 : T_5_3_native_hessian_symmetric)
    (h8 : T_5_3_native_clocked_hessian_analytic)
    (h9 : T_5_3_native_clocked_optical_fundamental)
    (h10 : T_6_3_clocked_optical_fundamental_jets)
    (h11 : T_6_3_native_hessian_along_rays) :
    T_6_3_tp4_launch_optical_slices_rays := by
  unfold T_6_3_tp4_launch_optical_slices_rays
  intro k P a E F W B hF hB N p hp i j m n x hx hMult hTime hGraph ray heavyF heavyB
  exact @tp4_launchOpticalSlices_rays (by unfold T_6_3_tp4_launch_optical_slices at h1; intro a1 a2 a3 a4 a5 a6 a7 _c8 _c9 _c10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24; exact @h1 a1 a2 a3 a4 a5 a6 a7 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24) (fun _ _ _ _ _ _ => h2) k P a E F W B h3 h4 h5 h6 h7 h8 h9 h10 h11 hF hB N p hp i j m n x hx hMult hTime hGraph ray heavyF heavyB

end ProjectiveTwistorEinsteinGerms.Cards
