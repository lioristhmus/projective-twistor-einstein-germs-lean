module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr4_launch_hit_time_slices
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_coeff_sub_of_jet_trunc_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_hit_time_jets_abstract
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_inverse_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Analytic.Constructions

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

private theorem tr4hSlice {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {base : Set (GenerationParam k)} {Tc : ℝ} {parent : Set E}
    {Yc : GenerationParam k → ℂ → E → ℂ}
    (h : componentAnalyticOn base Tc parent Yc) {p : GenerationParam k}
    (hp : p ∈ base) (hTc : 0 ≤ Tc) {x : E} (hx : x ∈ parent) :
    AnalyticAt ℂ (fun e : ℂ × E => Yc p e.1 e.2) (0, x) := by
  have h1 : AnalyticAt ℂ (fun v : GenerationParam k × ℂ × E => Yc v.1 v.2.1 v.2.2)
      (p, (0 : ℂ), x) :=
    h (p, (0 : ℂ), x) (Set.mk_mem_prod hp (Set.mk_mem_prod (Metric.mem_closedBall_self hTc) hx))
  exact AnalyticAt.comp (g := fun v : GenerationParam k × ℂ × E => Yc v.1 v.2.1 v.2.2)
    (f := fun e : ℂ × E => (p, e)) h1 (analyticAt_const.prod analyticAt_id)

private theorem tr4hCompactSky_chart {D : GenerationDomains} (dom : HasCommonSkyBuffer D)
    (i : K5Chart) {z₀ : P9Pt} (hz₀ : CompactModelSky z₀) :
    z₀ ∈ D.chart i ∧ ModelSkyIn D z₀ := by
  obtain ⟨-, hR, -, -, ⟨δ, hδ, htube⟩, -⟩ := dom
  obtain ⟨⟨h0, h1, h3⟩, h2, h4⟩ := hz₀
  have hmem : z₀ ∈ k5Tube δ D.directionRadius := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [h0, norm_zero]
      exact hδ
    · rw [h1, norm_zero]
      exact hδ
    · rw [h3, norm_zero]
      exact hδ
    · linarith
    · linarith
  exact ⟨htube i hmem, ⟨⟨h0, h1, h3⟩, by linarith, by linarith⟩⟩

private theorem tr4HitBase_analyticAt (c : Bool × Bool) (v : P9Pt) :
    AnalyticAt ℂ (fun w : P9Pt => hitBase c w) v := by
  refine AnalyticAt.pi (f := fun q (w : P9Pt) => hitBase c w q) fun q => ?_
  simp only [hitBase]
  split_ifs
  · exact analyticAt_const
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (0 : Fin 5)).analyticAt v
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (1 : Fin 5)).analyticAt v
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) (2 : Fin 5)).analyticAt v

private theorem tr4SmallNear {Z V : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {f : Z → V} {z : Z}
    (hf : AnalyticAt ℂ f z) (h0 : f z = 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ v in 𝓝 z, ‖f v‖ < c := by
  have ht : Tendsto f (𝓝 z) (𝓝 0) := by
    have h := hf.continuousAt.tendsto
    rwa [h0] at h
  filter_upwards [ht (ball_mem_nhds 0 hc)] with v hv
  simpa [Metric.mem_ball, dist_zero_right] using hv

/-- The scalar form of `tr2_jetTrunc_eq_of_coeff_sub`. -/
private theorem tr4JetTrunc_eq_of_coeff_sub (N : ℕ) {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (h : ∀ k ≤ N, ampTaylorCoeff (fun ε => f ε - g ε) k = 0) :
    jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h2 : ampTaylorCoeff (fun ε => f ε - g ε) k = ampTaylorCoeff f k - ampTaylorCoeff g k := by
    unfold ampTaylorCoeff
    rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, smul_sub]
  have h3 : ampTaylorCoeff f k = ampTaylorCoeff g k := by
    rw [← sub_eq_zero, ← h2]
    exact h k hk'
  rw [h3]

/-- Two jointly analytic functions that agree, for every small amplitude, near `x` agree as a
joint germ at `(0, x)` (identity theorem in the space variable). -/
private theorem tr4_eventually_joint_of_slices {f g : ℂ × P9Pt → MPt} {x : P9Pt}
    (hf : AnalyticAt ℂ f (0, x)) (hg : AnalyticAt ℂ g (0, x))
    (h : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ᶠ y in 𝓝 x, f (ε, y) = g (ε, y)) :
    ∀ᶠ v in 𝓝 ((0 : ℂ), x), f v = g v := by
  obtain ⟨r, hr, hfg⟩ :=
    Metric.eventually_nhds_iff.mp (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  obtain ⟨δ, hδ, hh⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [Metric.ball_mem_nhds ((0 : ℂ), x) (lt_min hr hδ)] with v hv
  have hv' : dist v.1 0 < min r δ ∧ dist v.2 x < min r δ := by
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using hv
  have hεr : dist v.1 0 < r := lt_of_lt_of_le hv'.1 (min_le_left _ _)
  have hεδ : dist v.1 0 < δ := lt_of_lt_of_le hv'.1 (min_le_right _ _)
  have hyr : v.2 ∈ Metric.ball x r := lt_of_lt_of_le hv'.2 (min_le_left _ _)
  have hslice : ∀ φ : ℂ × P9Pt → MPt, (∀ z : ℂ × P9Pt, dist z (0, x) < r → AnalyticAt ℂ φ z) →
      AnalyticOnNhd ℂ (fun y' => φ (v.1, y')) (Metric.ball x r) := by
    intro φ hφ y' hy'
    have hz : dist (v.1, y') ((0 : ℂ), x) < r := by
      rw [Prod.dist_eq]
      exact max_lt hεr (Metric.mem_ball.mp hy')
    exact AnalyticAt.comp (g := φ) (f := fun y'' : P9Pt => (v.1, y'')) (hφ _ hz)
      (analyticAt_const.prod analyticAt_id)
  have hEq := (hslice f (fun z hz => (hfg hz).1)).eqOn_of_preconnected_of_eventuallyEq
    (hslice g (fun z hz => (hfg hz).2)) (convex_ball x r).isPreconnected
    (Metric.mem_ball_self hr) (hh hεδ)
  exact hEq hyr

/-- The ray start of chart `c` at a point of the compact model sky: jointly analytic, `0` at
amplitude `0`. -/
private theorem tr4StartAt {P : GenerationPresentation} {D : GenerationDomains}
    {Y : ℂ → StoredRayTuple ℂ} {S0 : RayTuple K5Chart}
    (dom : HasCommonSkyBuffer D) (center : IsActualCentralStorage D (Y 0) S0)
    (geom : IsStoredRayGeometry D (Y 0) S0)
    (anM : ∀ (c : K5Chart) (s : Fin 5) (y : P9Pt), y ∈ D.parent (.moser c false s) →
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y v.1 (.moser c false s) v.2) ((0 : ℂ), y))
    (anE : ∀ (s : Index) (y : MPt), y ∈ D.parent (.evaluation false s) →
      AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.evaluation false s) v.2) ((0 : ℂ), y))
    (c : K5Chart) {y : P9Pt} (hy : CompactModelSky y) :
    AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) c v.2) ((0 : ℂ), y) ∧
      launchRayStart P (Y 0) c y = 0 ∧
      hitBase (P.physicalChart c) (storedMoser (Y 0) c false y) = 0 ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => storedMoser (Y v.1) c false v.2) ((0 : ℂ), y) ∧
      AnalyticAt ℂ (fun v : ℂ × MPt => storedEval (Y v.1) false v.2) ((0 : ℂ), (0 : MPt)) := by
  obtain ⟨hyc, hyM⟩ := tr4hCompactSky_chart dom c hy
  have dom' := dom
  obtain ⟨hpr, -, -, -, -, hchM, -, hball, _, -, hm⟩ := dom'
  have h0 : (0 : MPt) ∈ Metric.ball (0 : MPt) D.pointRadius := Metric.mem_ball_self hpr
  obtain ⟨U, _, _, _, _, _, _, _, _, _, _⟩ := S0
  obtain ⟨hEf0, -, -, -, -, hcen, -⟩ := center
  have hU : U = D.chart := geom.1
  have hyU : y ∈ U c := by
    rw [hU]
    exact hyc
  have hM0 : storedMoser (Y 0) c false y = generationFlatToPhysical y := (hcen c y hyU hyM).1
  have hHB : hitBase (P.physicalChart c) (storedMoser (Y 0) c false y) = 0 := by
    rw [hM0]
    have hy' := hy
    obtain ⟨⟨hy0, hy1, hy3⟩, -, -⟩ := hy'
    funext q
    simp [hitBase, generationFlatToPhysical, hy0, hy1, hy3]
  have aM : AnalyticAt ℂ (fun v : ℂ × P9Pt => storedMoser (Y v.1) c false v.2) ((0 : ℂ), y) :=
    AnalyticAt.pi (f := fun s (v : ℂ × P9Pt) => Y v.1 (.moser c false s) v.2) fun s =>
      anM c s y ((hm (.moser c false s)).2.2.1 (hchM c s hyc))
  have aE : AnalyticAt ℂ (fun v : ℂ × MPt => storedEval (Y v.1) false v.2)
      ((0 : ℂ), (0 : MPt)) :=
    AnalyticAt.pi (f := fun s (v : ℂ × MPt) => Y v.1 (.evaluation false s) v.2) fun s =>
      anE s 0 ((hm (.evaluation false s)).2.2.1 ((hball 0 h0).1 false s))
  have aE' : AnalyticAt ℂ (fun v : ℂ × MPt => storedEval (Y v.1) false v.2)
      ((0 : ℂ), hitBase (P.physicalChart c) (storedMoser (Y 0) c false y)) := by
    rw [hHB]
    exact aE
  refine ⟨?_, ?_, hHB, aM, aE⟩
  · exact AnalyticAt.comp (g := fun v : ℂ × MPt => storedEval (Y v.1) false v.2)
      (f := fun v : ℂ × P9Pt =>
        (v.1, hitBase (P.physicalChart c) (storedMoser (Y v.1) c false v.2)))
      aE' (analyticAt_fst.prod (AnalyticAt.comp (g := hitBase (P.physicalChart c))
        (f := fun v : ℂ × P9Pt => storedMoser (Y v.1) c false v.2)
        (tr4HitBase_analyticAt _ _) aM))
  · rw [launchRayStart, hHB]
    exact hEf0

/-- One side at a point of the compact model overlap: cores, joint analyticity and central
values of the contact transition, the hit time and the target `launchRayStart_j(φ_ij z)`. -/
private theorem tr4HitSide {P : GenerationPresentation} {D : GenerationDomains}
    {Y : ℂ → StoredRayTuple ℂ} {S0 : RayTuple K5Chart}
    (dom : HasCommonSkyBuffer D) (center : IsActualCentralStorage D (Y 0) S0)
    (geom : IsStoredRayGeometry D (Y 0) S0) (hHT : CentralHitTimeStorage D (Y 0))
    (anM : ∀ (c : K5Chart) (s : Fin 5) (y : P9Pt), y ∈ D.parent (.moser c false s) →
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y v.1 (.moser c false s) v.2) ((0 : ℂ), y))
    (anE : ∀ (s : Index) (y : MPt), y ∈ D.parent (.evaluation false s) →
      AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.evaluation false s) v.2) ((0 : ℂ), y))
    (i j : K5Chart)
    (anC : ∀ (s : Fin 5) (y : P9Pt), y ∈ D.parent (.contact i j s) →
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y v.1 (.contact i j s) v.2) ((0 : ℂ), y))
    (anT : ∀ y : P9Pt, y ∈ D.parent (.hitTime i j) →
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y v.1 (.hitTime i j) v.2) ((0 : ℂ), y))
    {x : P9Pt} (hx : CompactModelSkyOverlap i j x) :
    (∀ s : Fin 5, x ∈ D.core (.contact i j s)) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt => storedPoint (Y v.1) i j v.2) ((0 : ℂ), x) ∧
    x ∈ D.core (.hitTime i j) ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt => Y v.1 (.hitTime i j) v.2) ((0 : ℂ), x) ∧
    Y 0 (.hitTime i j) x = 0 ∧
    storedPoint (Y 0) i j x = k5Transition i j x ∧
    AnalyticAt ℂ (fun v : ℂ × P9Pt =>
      launchRayStart P (Y v.1) j (storedPoint (Y v.1) i j v.2)) ((0 : ℂ), x) ∧
    launchRayStart P (Y 0) j (storedPoint (Y 0) i j x) = 0 := by
  have hdr : 1 < D.directionRadius := dom.2.1
  have dom' := dom
  obtain ⟨-, -, -, -, -, -, -, -, _, -, hm⟩ := dom'
  have hx' := hx
  obtain ⟨⟨hs, h2, h4⟩, hov, ⟨hs', h2', h4'⟩⟩ := hx'
  have hmodel : ModelSkyOverlap D i j x :=
    ⟨⟨hs, h2.trans_lt hdr, h4.trans_lt hdr⟩, hov, ⟨hs', h2'.trans_lt hdr, h4'.trans_lt hdr⟩⟩
  obtain ⟨aS, vS, -, -, -⟩ := tr4StartAt (P := P) dom center geom anM anE j hx.2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := S0
  obtain ⟨-, -, -, -, -, -, hovC⟩ := center
  obtain ⟨-, hcoreCH, hcoreT, -, -, -, -, -, -, hφ⟩ := geom
  obtain ⟨hxO, hφx⟩ := hovC i j x hmodel
  have hpt : storedPoint (Y 0) i j x = k5Transition i j x := ((hφ i j x hxO).1).symm.trans hφx
  have hxC : ∀ s, x ∈ D.core (.contact i j s) := fun s => (hcoreCH i j s hxO).1
  have hxT : x ∈ D.core (.hitTime i j) := hcoreT i j hxO
  have aP : AnalyticAt ℂ (fun v : ℂ × P9Pt => storedPoint (Y v.1) i j v.2) ((0 : ℂ), x) :=
    AnalyticAt.pi (f := fun s (v : ℂ × P9Pt) => Y v.1 (.contact i j s) v.2) fun s =>
      anC s x ((hm (.contact i j s)).2.2.1 (hxC s))
  have aS' : AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) j v.2)
      ((0 : ℂ), storedPoint (Y 0) i j x) := by
    rw [hpt]
    exact aS
  refine ⟨hxC, aP, hxT, anT x ((hm (.hitTime i j)).2.2.1 hxT), hHT i j x hmodel, hpt, ?_, ?_⟩
  · exact AnalyticAt.comp (g := fun v : ℂ × P9Pt => launchRayStart P (Y v.1) j v.2)
      (f := fun v : ℂ × P9Pt => (v.1, storedPoint (Y v.1) i j v.2)) aS' (analyticAt_fst.prod aP)
  · rw [hpt]
    exact vS

/-- A fresh-optics witness at `z ∈ O i j` with both endpoints well inside the retained ball is an
optics ray whose value at the stored hit time is the target `launchRayStart_j(φ_ij z)`. -/
private theorem tr4OpticsHit_of_fresh {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {phys S : RayTuple K5Chart} {g : MetricField}
    (hN : IsLaunchChartNormalization P D Y phys S) (hFr : IsLaunchFreshStoredOptics P D Y S g)
    (hG : IsStoredRayGeometry D Y S) (i j : K5Chart) (z : P9Pt) (hz : z ∈ S.2.1 i j)
    (h1 : ‖launchRayStart P Y i z‖ < D.pointRadius / 2)
    (h2 : ‖launchRayStart P Y j (storedPoint Y i j z)‖ < D.pointRadius / 2) :
    ∃ (x : ℂ → MPt) (U : Set ℂ), IsLaunchOpticsRay P Y S g i z x U ∧
      Y (.hitTime i j) z ∈ U ∧
      x (Y (.hitTime i j) z) = launchRayStart P Y j (storedPoint Y i j z) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := phys
  obtain ⟨_, O, φ, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨-, -, hball⟩ := hN
  obtain ⟨-, -, -, -, -, -, -, -, -, hφ⟩ := hG
  have hpt : φ i j z = storedPoint Y i j z := (hφ i j z hz).1
  obtain ⟨A, B, x, w, e, f, U, G, _, _, _, _, htsg, hτ, -, hFund, h0, hτx, hode, -, -, -, -, -,
    -, -, -, hconf⟩ := hFr i j z hz
  have hV0 : (0 : ℂ) ∈ U := hFund.2.1
  rw [hpt] at hconf hτx
  obtain ⟨hcvx, hin⟩ := hconf h1 h2
  have hx0 : x 0 = launchRayStart P Y i z := by
    rw [launchRayStart, ← h0]
    exact ((hball (x 0) (hin 0 hV0)).1).symm
  have hxτ : x (Y (.hitTime i j) z) = launchRayStart P Y j (storedPoint Y i j z) := by
    rw [launchRayStart, ← hτx]
    exact ((hball _ (hin _ hτ)).1).symm
  refine ⟨x, U, ?_, hτ, hxτ⟩
  dsimp only [IsLaunchOpticsRay]
  exact ⟨A, B, w, e, f, G, htsg, hV0, hcvx, hx0, hode⟩

private theorem tr4OverlapOpen {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} (hG : IsStoredRayGeometry D Y S) (i j : K5Chart) :
    IsOpen (S.2.1 i j) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, -, hAtlas, -⟩ := hG
  exact (hAtlas.2.1 i j).1

private theorem tr4OverlapMem {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {S : RayTuple K5Chart} (hdr : 1 < D.directionRadius) (hC : IsActualCentralStorage D Y S)
    (i j : K5Chart) (x : P9Pt) (hx : CompactModelSkyOverlap i j x) : x ∈ S.2.1 i j := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, hov⟩ := hC
  obtain ⟨⟨hs, h2, h4⟩, hov', ⟨hs', h2', h4'⟩⟩ := hx
  exact (hov i j x ⟨⟨hs, h2.trans_lt hdr, h4.trans_lt hdr⟩, hov',
    ⟨hs', h2'.trans_lt hdr, h4'.trans_lt hdr⟩⟩).1

/-- One side: for every small amplitude, near `x`, the stored ray at the stored hit time is the
target. -/
private theorem tr4HitEq_side {P : GenerationPresentation} {D : GenerationDomains}
    {Y : ℂ → StoredRayTuple ℂ} {phys S : ℂ → RayTuple K5Chart} {g : ℂ → MetricField}
    (hdr : 1 < D.directionRadius)
    (hamp : ∀ᶠ ε in 𝓝 (0 : ℂ), IsLaunchChartNormalization P D (Y ε) (phys ε) (S ε) ∧
      IsLaunchFreshStoredOptics P D (Y ε) (S ε) (g ε) ∧ IsStoredRayGeometry D (Y ε) (S ε) ∧
      IsActualCentralStorage D (Y ε) (S ε))
    (i j : K5Chart) {x : P9Pt} (hx : CompactModelSkyOverlap i j x)
    {ρ : ℝ} {X : ℂ → P9Pt → ℂ → MPt}
    (hid : ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), x), ∀ (x' : ℂ → MPt) (U : Set ℂ),
      IsLaunchOpticsRay P (Y y.1) (S y.1) (g y.1) i y.2 x' U →
        Set.EqOn x' (X y.1 y.2) (U ∩ Metric.ball (0 : ℂ) ρ))
    (hτ : ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), x), ‖Y y.1 (.hitTime i j) y.2‖ < ρ)
    (hsi : ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), x),
      ‖launchRayStart P (Y y.1) i y.2‖ < D.pointRadius / 2)
    (hsj : ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), x),
      ‖launchRayStart P (Y y.1) j (storedPoint (Y y.1) i j y.2)‖ < D.pointRadius / 2) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ᶠ z in 𝓝 x,
      X ε z (Y ε (.hitTime i j) z) = launchRayStart P (Y ε) j (storedPoint (Y ε) i j z) := by
  obtain ⟨r, hr, hJr⟩ := Metric.eventually_nhds_iff.mp (hid.and (hτ.and (hsi.and hsj)))
  filter_upwards [hamp, Metric.ball_mem_nhds (0 : ℂ) hr] with ε hε hεr
  obtain ⟨hN, hFr, hG, hC⟩ := hε
  filter_upwards [(tr4OverlapOpen hG i j).mem_nhds (tr4OverlapMem hdr hC i j x hx), Metric.ball_mem_nhds x hr] with z hzO hzr
  have hd : dist (ε, z) ((0 : ℂ), x) < r := by
    rw [Prod.dist_eq]
    exact max_lt hεr hzr
  obtain ⟨hidz, hτz, hsiz, hsjz⟩ := hJr hd
  obtain ⟨x', U, hray, hτU, hxτ⟩ := tr4OpticsHit_of_fresh hN hFr hG i j z hzO hsiz hsjz
  have hmem : Y ε (.hitTime i j) z ∈ U ∩ Metric.ball (0 : ℂ) ρ := by
    refine ⟨hτU, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact hτz
  exact ((hidz x' U hray hmem).symm).trans hxτ

/-- The start jets in vector form (the first part of TO8's `to8StartJets`). -/
private theorem tr4StartJetsVec (compv : T_6_jet_multivariate_comp_vec) (N : ℕ)
    (mF mB : ℂ × P9Pt → Fin 5 → ℂ) (eF eB : ℂ × MPt → MPt)
    (L : P9Pt → MPt) (hLc : Continuous L) (hLa : ∀ v, AnalyticAt ℂ L v)
    (x : P9Pt) (hLF : L (mF (0, x)) = 0)
    (hmF : AnalyticAt ℂ mF (0, x)) (hmB : AnalyticAt ℂ mB (0, x))
    (heF : AnalyticAt ℂ eF (0, 0)) (heB : AnalyticAt ℂ eB (0, 0))
    (hm : ∀ᶠ y in 𝓝 x, jetTruncVec N (fun ε => mF (ε, y)) = jetTruncVec N (fun ε => mB (ε, y)))
    (he : ∀ᶠ w in 𝓝 (0 : MPt),
      jetTruncVec N (fun ε => eF (ε, w)) = jetTruncVec N (fun ε => eB (ε, w))) :
    ∀ᶠ y in 𝓝 x, jetTruncVec N (fun ε => eF (ε, L (mF (ε, y)))) =
      jetTruncVec N (fun ε => eB (ε, L (mB (ε, y)))) := by
  have tM : Tendsto (fun w : MPt => ((0 : ℂ), w)) (𝓝 0) (𝓝 ((0 : ℂ), (0 : MPt))) :=
    (continuous_const.prodMk continuous_id).tendsto 0
  have tP : Tendsto (fun y : P9Pt => ((0 : ℂ), y)) (𝓝 x) (𝓝 ((0 : ℂ), x)) :=
    (continuous_const.prodMk continuous_id).tendsto x
  have Pe : ∀ᶠ w in 𝓝 (0 : MPt), ∀ᶠ w' in 𝓝 w, AnalyticAt ℂ eF (0, w') ∧
      AnalyticAt ℂ eB (0, w') ∧
      jetTruncVec N (fun ε => eF (ε, w')) = jetTruncVec N (fun ε => eB (ε, w')) :=
    ((tM.eventually heF.eventually_analyticAt).and
      ((tM.eventually heB.eventually_analyticAt).and he)).eventually_nhds
  have Pm : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ mF (0, y) ∧ AnalyticAt ℂ mB (0, y) :=
    (tP.eventually hmF.eventually_analyticAt).and (tP.eventually hmB.eventually_analyticAt)
  have cF : ContinuousAt (fun y : P9Pt => L (mF (0, y))) x :=
    hLc.continuousAt.comp (hmF.continuousAt.comp tP)
  have tF : Tendsto (fun y : P9Pt => L (mF (0, y))) (𝓝 x) (𝓝 (L (mF (0, x)))) := cF
  rw [hLF] at tF
  filter_upwards [Pm, hm, tF.eventually Pe] with y hmy hjm hPeF
  have aY : AnalyticAt ℂ (fun ε : ℂ => mF (ε, y)) 0 :=
    AnalyticAt.comp (g := mF) (f := fun ε : ℂ => (ε, y)) hmy.1 (analyticAt_id.prod analyticAt_const)
  have aZ : AnalyticAt ℂ (fun ε : ℂ => mB (ε, y)) 0 :=
    AnalyticAt.comp (g := mB) (f := fun ε : ℂ => (ε, y)) hmy.2 (analyticAt_id.prod analyticAt_const)
  have aFv : AnalyticAt ℂ (fun v : ℂ × P9Pt => eF (v.1, L v.2)) (0, mF (0, y)) :=
    AnalyticAt.comp (g := eF) (f := fun v : ℂ × P9Pt => (v.1, L v.2)) hPeF.self_of_nhds.1
      (analyticAt_fst.prod (AnalyticAt.comp (g := L) (f := fun v : ℂ × P9Pt => v.2)
        (hLa _) analyticAt_snd))
  have aGv : AnalyticAt ℂ (fun v : ℂ × P9Pt => eB (v.1, L v.2)) (0, mF (0, y)) :=
    AnalyticAt.comp (g := eB) (f := fun v : ℂ × P9Pt => (v.1, L v.2)) hPeF.self_of_nhds.2.1
      (analyticAt_fst.prod (AnalyticAt.comp (g := L) (f := fun v : ℂ × P9Pt => v.2)
        (hLa _) analyticAt_snd))
  have hv1 : ∀ᶠ v in 𝓝 (mF (0, y)),
      jetTruncVec N (fun ε => eF (ε, L v)) = jetTruncVec N (fun ε => eB (ε, L v)) :=
    ((hLc.tendsto (mF (0, y))).eventually hPeF).mono fun _ hv => hv.2.2
  exact compv (Fin 5) Index N (fun v => eF (v.1, L v.2)) (fun v => eB (v.1, L v.2))
    (fun ε => mF (ε, y)) (fun ε => mB (ε, y)) aY aZ aFv aGv hv1 hjm

/-- **The `hSlices` germ of `.hitTime i j`** on the successor definition v009. Hypotheses: the jet
cards (statements), the germs of groups 1 (`.moser j false`), 2 (`.contact i j`) and 3
(`.evaluation false`), the ray statement at `x` for every finite witness (`ray`, the conclusion of
`tr4_launchRayJetAgreement_slices`), and the nonvanishing of the analytic ray field at the mark
(`hV0`). -/
private theorem tr4_launchHitTimeSlices (tr3_coeff_sub_of_jetTruncVec : T_6_jet_coeff_clm_comp → T_6_jet_coeff_trunc_formula → T_6_3_tr3_coeff_sub_of_jet_trunc_vec) (tr3_hitTime_jets_abstract : T_6_jet_inverse_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_6_3_tr3_hit_time_jets_abstract)
    (inv : T_6_jet_inverse_congruent) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail)
    (compv : T_6_jet_multivariate_comp_vec) (clm : T_6_jet_coeff_clm_comp)
    (reads : T_6_jet_coeff_trunc_formula)
    {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {F : FiniteGenerationNormalization k}
    {W : CartanGenerationWitness k} {B : AnalyticGenerationNormalization k}
    (hF : IsLaunchFiniteSourceNormalization P a E F) (hB : IsLaunchAnalyticNormalization P a W B)
    (N : ℕ) (p : GenerationParam k) (hp : p ∈ storedJetComparisonBase F B)
    (hMoser : ∀ (i : K5Chart) (j : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.moser i false j) →
      F.X N p (.moser i false j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.moser i false j) y))
    (hEval : ∀ (inv : Bool) (j : Index) (x : MPt), x ∈ StoredSkyCore (.evaluation inv j) →
      F.X N p (.evaluation inv j) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.evaluation inv j) y))
    (hContact : ∀ (i j : K5Chart) (q : Fin 5) (x : P9Pt), x ∈ StoredSkyCore (.contact i j q) →
      F.X N p (.contact i j q) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.contact i j q) y))
    (i j : K5Chart) (x : P9Pt) (hx : x ∈ StoredSkyCore (.hitTime i j))
    (ray : ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow)
      (Q : ℂ → RayTuple K5Chart) (Y : ℂ → StoredRayTuple ℂ),
      TR4FiniteWitness P a E F N p L A Q Y →
        LaunchRayJetAgreement P N Y (B.Y p) Q (B.ray p) L.metric (W.metric p) i x)
    (hV0 : launchRayField (B.Y p 0) (W.metric p 0) i (launchRayAngle x) 0 ≠ 0) :
    F.X N p (.hitTime i j) =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => B.Y p ε (.hitTime i j) y) := by
  have hxS : CompactModelSkyOverlap i j x := hx
  have hpF : p ∈ F.nearby := hp.1
  have hpB : p ∈ B.nearby := hp.2
  have hzero : (0 : MPt) ∈ ({x | x = 0} : Set MPt) := rfl
  -- the finite witness
  obtain ⟨dF, -, L, A, Q, Y, witness⟩ := hF.2.2 N p hpF
  have hR := ray L A Q Y witness
  dsimp only at witness
  obtain ⟨-, -, -, -, cF, rF, sF, -, readF⟩ := witness
  obtain ⟨-, -, -, hG0, -, -, -, -, -, hHT0⟩ := sF.self_of_nhds
  have anMF : ∀ (c : K5Chart) (s : Fin 5) (y : P9Pt),
      y ∈ (F.domain N p).parent (.moser c false s) →
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y v.1 (.moser c false s) v.2) ((0 : ℂ), y) :=
    fun c s y hy => tr4hSlice (E := P9Pt) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.moser c false s))
      (Yc := fun _ ε => Y ε (.moser c false s)) (rF (.moser c false s)) (p := 0)
      (Set.mem_univ _) le_rfl hy
  have anEF : ∀ (s : Index) (y : MPt), y ∈ (F.domain N p).parent (.evaluation false s) →
      AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.evaluation false s) v.2) ((0 : ℂ), y) :=
    fun s y hy => tr4hSlice (E := MPt) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.evaluation false s))
      (Yc := fun _ ε => Y ε (.evaluation false s)) (rF (.evaluation false s)) (p := 0)
      (Set.mem_univ _) le_rfl hy
  have anCF : ∀ (s : Fin 5) (y : P9Pt), y ∈ (F.domain N p).parent (.contact i j s) →
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y v.1 (.contact i j s) v.2) ((0 : ℂ), y) :=
    fun s y hy => tr4hSlice (E := P9Pt) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.contact i j s))
      (Yc := fun _ ε => Y ε (.contact i j s)) (rF (.contact i j s)) (p := 0)
      (Set.mem_univ _) le_rfl hy
  have anTF : ∀ y : P9Pt, y ∈ (F.domain N p).parent (.hitTime i j) →
      AnalyticAt ℂ (fun v : ℂ × P9Pt => Y v.1 (.hitTime i j) v.2) ((0 : ℂ), y) :=
    fun y hy => tr4hSlice (E := P9Pt) (base := Set.univ) (Tc := 0)
      (parent := (F.domain N p).parent (.hitTime i j))
      (Yc := fun _ ε => Y ε (.hitTime i j)) (rF (.hitTime i j)) (p := 0)
      (Set.mem_univ _) le_rfl hy
  obtain ⟨hxCF, aPF, hxTF, aτF, τF0, hptF, aTF, TF0⟩ :=
    tr4HitSide (P := P) dF cF hG0 hHT0 anMF anEF i j anCF anTF hxS
  -- the analytic witness
  have hB' := hB
  obtain ⟨-, dB, hTc, -, -, hreg, -, -, hamp⟩ := hB'
  have hTc0 : (0 : ℝ) ≤ B.Tc := by linarith
  obtain ⟨-, -, -, -, hGB0, -, hCB0, -, -, -, -, -, hHTB0, -⟩ :=
    hamp p hpB 0 (Metric.mem_closedBall_self hTc0)
  have anMB : ∀ (c : K5Chart) (s : Fin 5) (y : P9Pt), y ∈ B.D.parent (.moser c false s) →
      AnalyticAt ℂ (fun v : ℂ × P9Pt => B.Y p v.1 (.moser c false s) v.2) ((0 : ℂ), y) :=
    fun c s y hy => tr4hSlice (E := P9Pt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.moser c false s)) (Yc := fun p' ε => B.Y p' ε (.moser c false s))
      (hreg (.moser c false s)) hpB hTc0 hy
  have anEB : ∀ (s : Index) (y : MPt), y ∈ B.D.parent (.evaluation false s) →
      AnalyticAt ℂ (fun v : ℂ × MPt => B.Y p v.1 (.evaluation false s) v.2) ((0 : ℂ), y) :=
    fun s y hy => tr4hSlice (E := MPt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.evaluation false s))
      (Yc := fun p' ε => B.Y p' ε (.evaluation false s)) (hreg (.evaluation false s)) hpB hTc0 hy
  have anCB : ∀ (s : Fin 5) (y : P9Pt), y ∈ B.D.parent (.contact i j s) →
      AnalyticAt ℂ (fun v : ℂ × P9Pt => B.Y p v.1 (.contact i j s) v.2) ((0 : ℂ), y) :=
    fun s y hy => tr4hSlice (E := P9Pt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.contact i j s)) (Yc := fun p' ε => B.Y p' ε (.contact i j s))
      (hreg (.contact i j s)) hpB hTc0 hy
  have anTB : ∀ y : P9Pt, y ∈ B.D.parent (.hitTime i j) →
      AnalyticAt ℂ (fun v : ℂ × P9Pt => B.Y p v.1 (.hitTime i j) v.2) ((0 : ℂ), y) :=
    fun y hy => tr4hSlice (E := P9Pt) (base := B.nearby) (Tc := B.Tc)
      (parent := B.D.parent (.hitTime i j)) (Yc := fun p' ε => B.Y p' ε (.hitTime i j))
      (hreg (.hitTime i j)) hpB hTc0 hy
  obtain ⟨-, aPB, -, aτB, τB0, -, aTB, TB0⟩ :=
    tr4HitSide (P := P) dB hCB0 hGB0 hHTB0 anMB anEB i j anCB anTB hxS
  have ampB : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsLaunchChartNormalization P B.D (B.Y p ε) (W.ray p ε) (B.ray p ε) ∧
      IsLaunchFreshStoredOptics P B.D (B.Y p ε) (B.ray p ε) (W.metric p ε) ∧
      IsStoredRayGeometry B.D (B.Y p ε) (B.ray p ε) ∧
      IsActualCentralStorage B.D (B.Y p ε) (B.ray p ε) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) (by linarith : (0 : ℝ) < B.Tc)] with ε hε
    obtain ⟨-, -, hN, -, hG, -, hC, hFr, -⟩ := hamp p hpB ε hε
    exact ⟨hN, hFr, hG, hC⟩
  -- the rays
  obtain ⟨ρ, XF, XB, hρ, hev, han, hjet⟩ := hR
  obtain ⟨hanF, hanB⟩ := han 0 (Metric.mem_ball_self hρ)
  have stF := tr4StartAt (P := P) dF cF hG0 anMF anEF i hxS.1
  have stB := tr4StartAt (P := P) dB hCB0 hGB0 anMB anEB i hxS.1
  -- the identity `X(τ) = T` on both sides
  have eqF := tr4HitEq_side (P := P) (phys := generationPhysicalRay P (a.label p) L A) dF.2.1
    (sF.mono fun _ h => ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩) i j hxS
    (hev.mono fun _ h => h.2.2.1) (tr4SmallNear aτF τF0 hρ)
    (tr4SmallNear stF.1 stF.2.1 (half_pos dF.1)) (tr4SmallNear aTF TF0 (half_pos dF.1))
  have eqB := tr4HitEq_side (P := P) (phys := W.ray p) dB.2.1 ampB i j hxS
    (hev.mono fun _ h => h.2.2.2) (tr4SmallNear aτB τB0 hρ)
    (tr4SmallNear stB.1 stB.2.1 (half_pos dB.1)) (tr4SmallNear aTB TB0 (half_pos dB.1))
  have aXτF : AnalyticAt ℂ (fun v : ℂ × P9Pt => XF v.1 v.2 (Y v.1 (.hitTime i j) v.2))
      ((0 : ℂ), x) := by
    have h' : AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => XF y.1 y.2.1 y.2.2)
        ((0 : ℂ), x, Y 0 (.hitTime i j) x) := by
      rw [τF0]
      exact hanF
    exact AnalyticAt.comp (g := fun y : ℂ × P9Pt × ℂ => XF y.1 y.2.1 y.2.2)
      (f := fun v : ℂ × P9Pt => (v.1, v.2, Y v.1 (.hitTime i j) v.2)) h'
      (analyticAt_fst.prod (analyticAt_snd.prod aτF))
  have aXτB : AnalyticAt ℂ (fun v : ℂ × P9Pt => XB v.1 v.2 (B.Y p v.1 (.hitTime i j) v.2))
      ((0 : ℂ), x) := by
    have h' : AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => XB y.1 y.2.1 y.2.2)
        ((0 : ℂ), x, B.Y p 0 (.hitTime i j) x) := by
      rw [τB0]
      exact hanB
    exact AnalyticAt.comp (g := fun y : ℂ × P9Pt × ℂ => XB y.1 y.2.1 y.2.2)
      (f := fun v : ℂ × P9Pt => (v.1, v.2, B.Y p v.1 (.hitTime i j) v.2)) h'
      (analyticAt_fst.prod (analyticAt_snd.prod aτB))
  have hEqF := tr4_eventually_joint_of_slices aXτF aTF eqF
  have hEqB := tr4_eventually_joint_of_slices aXτB aTB eqB
  -- `ℓ`: a coordinate of the analytic field at the mark
  have hX0 : XB 0 x 0 = 0 := by
    have h := (hev.self_of_nhds).2.1.1
    exact h.trans stB.2.1
  have hd : HasDerivAt (XB 0 x)
      (launchRayField (B.Y p 0) (W.metric p 0) i (launchRayAngle x) (XB 0 x 0)) 0 :=
    (hev.self_of_nhds).2.1.2 0 (Metric.mem_ball_self hρ)
  rw [hX0] at hd
  have hl := hanB.differentiableAt.hasFDerivAt
  have hfF : HasFDerivAt (fun u : ℂ => ((0 : ℂ), x, u))
      ((0 : ℂ →L[ℂ] ℂ).prod ((0 : ℂ →L[ℂ] P9Pt).prod (ContinuousLinearMap.id ℂ ℂ))) (0 : ℂ) :=
    (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) (0 : ℂ)).prodMk
      ((hasFDerivAt_const (𝕜 := ℂ) x (0 : ℂ)).prodMk (hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)))
  have hd2 := (hl.comp (0 : ℂ) hfF).hasDerivAt
  have hval := hd2.unique hd
  have e1 : (fderiv ℂ (fun y : ℂ × P9Pt × ℂ => XB y.1 y.2.1 y.2.2) ((0 : ℂ), x, (0 : ℂ))).comp
      ((0 : ℂ →L[ℂ] ℂ).prod ((0 : ℂ →L[ℂ] P9Pt).prod (ContinuousLinearMap.id ℂ ℂ))) 1 =
      fderiv ℂ (fun y : ℂ × P9Pt × ℂ => XB y.1 y.2.1 y.2.2) ((0 : ℂ), x, (0 : ℂ))
        ((0 : ℂ), (0 : P9Pt), (1 : ℂ)) := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply, ContinuousLinearMap.id_apply]
  have hval' : fderiv ℂ (fun y : ℂ × P9Pt × ℂ => XB y.1 y.2.1 y.2.2) ((0 : ℂ), x, (0 : ℂ))
      ((0 : ℂ), (0 : P9Pt), (1 : ℂ)) =
        launchRayField (B.Y p 0) (W.metric p 0) i (launchRayAngle x) 0 := e1.symm.trans hval
  obtain ⟨l, hl0⟩ := Function.ne_iff.mp hV0
  have ha : (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) l)
      (fderiv ℂ (fun y : ℂ × P9Pt × ℂ => XB y.1 y.2.1 y.2.2) ((0 : ℂ), x, (0 : ℂ))
        ((0 : ℂ), (0 : P9Pt), (1 : ℂ))) ≠ 0 := by
    rw [hval']
    exact hl0
  -- the ray jets
  have tW : Tendsto (fun w : P9Pt × ℂ => ((0 : ℂ), w.1, w.2)) (𝓝 (x, (0 : ℂ)))
      (𝓝 ((0 : ℂ), x, (0 : ℂ))) :=
    (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).tendsto (x, (0 : ℂ))
  have XJ : ∀ᶠ w : P9Pt × ℂ in 𝓝 (x, (0 : ℂ)), ∀ k ≤ N,
      ampTaylorCoeff (fun ε => XF ε w.1 w.2 - XB ε w.1 w.2) k = 0 := by
    filter_upwards [tW.eventually hanF.eventually_analyticAt,
      tW.eventually hanB.eventually_analyticAt,
      (continuous_fst.tendsto (x, (0 : ℂ))).eventually hjet,
      (continuous_snd.tendsto (x, (0 : ℂ))).eventually (Metric.ball_mem_nhds (0 : ℂ) hρ)]
      with w h1 h2 h3 h4
    have s1 : AnalyticAt ℂ (fun ε => XF ε w.1 w.2) 0 :=
      AnalyticAt.comp (g := fun y : ℂ × P9Pt × ℂ => XF y.1 y.2.1 y.2.2)
        (f := fun ε : ℂ => (ε, w.1, w.2)) h1
        (analyticAt_id.prod (analyticAt_const.prod analyticAt_const))
    have s2 : AnalyticAt ℂ (fun ε => XB ε w.1 w.2) 0 :=
      AnalyticAt.comp (g := fun y : ℂ × P9Pt × ℂ => XB y.1 y.2.1 y.2.2)
        (f := fun ε : ℂ => (ε, w.1, w.2)) h2
        (analyticAt_id.prod (analyticAt_const.prod analyticAt_const))
    exact tr3_coeff_sub_of_jetTruncVec clm reads N s1 s2 (funext fun c => h3 w.2 h4 c)
  -- the target jets
  obtain ⟨ajF, -, hLjF, amjF, aejF⟩ := tr4StartAt (P := P) dF cF hG0 anMF anEF j hxS.2.2
  obtain ⟨ajB, -, -, amjB, aejB⟩ := tr4StartAt (P := P) dB hCB0 hGB0 anMB anEB j hxS.2.2
  have dF' := dF
  obtain ⟨hprF, -, -, -, -, hchMF, -, hballF, _, -, hmF⟩ := dF'
  have h0F : (0 : MPt) ∈ ball (0 : MPt) (F.domain N p).pointRadius := mem_ball_self hprF
  have hxjF : k5Transition i j x ∈ (F.domain N p).chart j :=
    (tr4hCompactSky_chart dF j hxS.2.2).1
  have hmJ : ∀ᶠ y in 𝓝 (k5Transition i j x),
      jetTruncVec N (fun ε => storedMoser (Y ε) j false y) =
        jetTruncVec N (fun ε => storedMoser (B.Y p ε) j false y) := by
    have hs : ∀ s : Fin 5, ∀ᶠ y in 𝓝 (k5Transition i j x),
        jetTrunc N (fun ε => Y ε (.moser j false s) y) =
          jetTrunc N (fun ε => B.Y p ε (.moser j false s) y) := by
      intro s
      filter_upwards [hMoser j s _ hxS.2.2,
        ((hmF (.moser j false s)).2.1).mem_nhds (hchMF j s hxjF)] with y h1 h2
      exact (readF (.moser j false s) y h2).symm.trans h1
    filter_upwards [Filter.eventually_all.2 hs] with y hy
    funext s
    exact hy s
  have heJ : ∀ᶠ w in 𝓝 (0 : MPt),
      jetTruncVec N (fun ε => storedEval (Y ε) false w) =
        jetTruncVec N (fun ε => storedEval (B.Y p ε) false w) := by
    have hs : ∀ s : Index, ∀ᶠ w in 𝓝 (0 : MPt),
        jetTrunc N (fun ε => Y ε (.evaluation false s) w) =
          jetTrunc N (fun ε => B.Y p ε (.evaluation false s) w) := by
      intro s
      filter_upwards [hEval false s 0 hzero,
        ((hmF (.evaluation false s)).2.1).mem_nhds ((hballF 0 h0F).1 false s)] with w h1 h2
      exact (readF (.evaluation false s) w h2).symm.trans h1
    filter_upwards [Filter.eventually_all.2 hs] with w hw
    funext s
    exact hw s
  have hLa : ∀ v, AnalyticAt ℂ (hitBase (P.physicalChart j)) v := fun v =>
    tr4HitBase_analyticAt (P.physicalChart j) v
  have hLc : Continuous (hitBase (P.physicalChart j)) :=
    continuous_iff_continuousAt.2 fun v => (hLa v).continuousAt
  have SJ : ∀ᶠ y in 𝓝 (k5Transition i j x),
      jetTruncVec N (fun ε => launchRayStart P (Y ε) j y) =
        jetTruncVec N (fun ε => launchRayStart P (B.Y p ε) j y) :=
    tr4StartJetsVec compv N (fun u : ℂ × P9Pt => storedMoser (Y u.1) j false u.2)
      (fun u : ℂ × P9Pt => storedMoser (B.Y p u.1) j false u.2)
      (fun u : ℂ × MPt => storedEval (Y u.1) false u.2)
      (fun u : ℂ × MPt => storedEval (B.Y p u.1) false u.2)
      (hitBase (P.physicalChart j)) hLc hLa (k5Transition i j x) hLjF amjF amjB aejF aejB hmJ heJ
  have hcJ : ∀ᶠ z in 𝓝 x, jetTruncVec N (fun ε => storedPoint (Y ε) i j z) =
      jetTruncVec N (fun ε => storedPoint (B.Y p ε) i j z) := by
    have hs : ∀ s : Fin 5, ∀ᶠ z in 𝓝 x, jetTrunc N (fun ε => Y ε (.contact i j s) z) =
        jetTrunc N (fun ε => B.Y p ε (.contact i j s) z) := by
      intro s
      filter_upwards [hContact i j s x hxS, ((hmF (.contact i j s)).2.1).mem_nhds (hxCF s)]
        with y h1 h2
      exact (readF (.contact i j s) y h2).symm.trans h1
    filter_upwards [Filter.eventually_all.2 hs] with z hz
    funext s
    exact hz s
  have tP : Tendsto (fun z : P9Pt => ((0 : ℂ), z)) (𝓝 x) (𝓝 ((0 : ℂ), x)) :=
    (continuous_const.prodMk continuous_id).tendsto x
  have tq : Tendsto (fun z : P9Pt => storedPoint (Y 0) i j z) (𝓝 x)
      (𝓝 (k5Transition i j x)) := by
    have hc : ContinuousAt (fun z : P9Pt => storedPoint (Y 0) i j z) x :=
      aPF.continuousAt.comp tP
    have ht := hc.tendsto
    rwa [hptF] at ht
  have tq0 : Tendsto (fun z : P9Pt => ((0 : ℂ), storedPoint (Y 0) i j z)) (𝓝 x)
      (𝓝 ((0 : ℂ), k5Transition i j x)) := tendsto_const_nhds.prodMk_nhds tq
  have EA : ∀ᶠ z in 𝓝 x,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) j v.2)
        ((0 : ℂ), storedPoint (Y 0) i j z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => launchRayStart P (B.Y p v.1) j v.2)
        ((0 : ℂ), storedPoint (Y 0) i j z) :=
    (tq0.eventually ajF.eventually_analyticAt).and (tq0.eventually ajB.eventually_analyticAt)
  have ES : ∀ᶠ z in 𝓝 x, ∀ᶠ w in 𝓝 (storedPoint (Y 0) i j z),
      jetTruncVec N (fun ε => launchRayStart P (Y ε) j w) =
        jetTruncVec N (fun ε => launchRayStart P (B.Y p ε) j w) :=
    tq.eventually SJ.eventually_nhds
  have EP : ∀ᶠ z in 𝓝 x,
      AnalyticAt ℂ (fun v : ℂ × P9Pt => storedPoint (Y v.1) i j v.2) ((0 : ℂ), z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => storedPoint (B.Y p v.1) i j v.2) ((0 : ℂ), z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt =>
        launchRayStart P (Y v.1) j (storedPoint (Y v.1) i j v.2)) ((0 : ℂ), z) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt =>
        launchRayStart P (B.Y p v.1) j (storedPoint (B.Y p v.1) i j v.2)) ((0 : ℂ), z) :=
    (tP.eventually aPF.eventually_analyticAt).and ((tP.eventually aPB.eventually_analyticAt).and
      ((tP.eventually aTF.eventually_analyticAt).and (tP.eventually aTB.eventually_analyticAt)))
  have TJ : ∀ᶠ z in 𝓝 x, ∀ k ≤ N, ampTaylorCoeff (fun ε =>
      launchRayStart P (Y ε) j (storedPoint (Y ε) i j z) -
        launchRayStart P (B.Y p ε) j (storedPoint (B.Y p ε) i j z)) k = 0 := by
    filter_upwards [EA, ES, EP, hcJ] with z hA hS hP hc
    have yF : AnalyticAt ℂ (fun ε => storedPoint (Y ε) i j z) 0 :=
      AnalyticAt.comp (f := fun ε : ℂ => (ε, z)) hP.1 (analyticAt_id.prod analyticAt_const)
    have yB : AnalyticAt ℂ (fun ε => storedPoint (B.Y p ε) i j z) 0 :=
      AnalyticAt.comp (f := fun ε : ℂ => (ε, z)) hP.2.1 (analyticAt_id.prod analyticAt_const)
    have tF' : AnalyticAt ℂ (fun ε => launchRayStart P (Y ε) j (storedPoint (Y ε) i j z)) 0 :=
      AnalyticAt.comp (f := fun ε : ℂ => (ε, z)) hP.2.2.1 (analyticAt_id.prod analyticAt_const)
    have tB' : AnalyticAt ℂ
        (fun ε => launchRayStart P (B.Y p ε) j (storedPoint (B.Y p ε) i j z)) 0 :=
      AnalyticAt.comp (f := fun ε : ℂ => (ε, z)) hP.2.2.2 (analyticAt_id.prod analyticAt_const)
    have hcomp := compv (Fin 5) Index N (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) j v.2)
      (fun v : ℂ × P9Pt => launchRayStart P (B.Y p v.1) j v.2)
      (fun ε => storedPoint (Y ε) i j z) (fun ε => storedPoint (B.Y p ε) i j z)
      yF yB hA.1 hA.2 hS hc
    exact tr3_coeff_sub_of_jetTruncVec clm reads N tF' tB' hcomp
  -- the hit-time jets
  have hjτ := tr3_hitTime_jets_abstract inv coeff series tail N
    (XF := fun y : ℂ × P9Pt × ℂ => XF y.1 y.2.1 y.2.2)
    (XB := fun y : ℂ × P9Pt × ℂ => XB y.1 y.2.1 y.2.2)
    (TF := fun v : ℂ × P9Pt => launchRayStart P (Y v.1) j (storedPoint (Y v.1) i j v.2))
    (TB := fun v : ℂ × P9Pt => launchRayStart P (B.Y p v.1) j (storedPoint (B.Y p v.1) i j v.2))
    (τF := fun v : ℂ × P9Pt => Y v.1 (.hitTime i j) v.2)
    (τB := fun v : ℂ × P9Pt => B.Y p v.1 (.hitTime i j) v.2) (z₀ := x)
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) l)
    hanF hanB aTF aTB aτF aτB τF0 τB0 ha XJ TJ hEqF hEqB
  filter_upwards [hjτ, ((hmF (.hitTime i j)).2.1).mem_nhds hxTF,
    tP.eventually aτF.eventually_analyticAt, tP.eventually aτB.eventually_analyticAt]
    with y h1 h2 h3 h4
  rw [readF (.hitTime i j) y h2]
  have s3 : AnalyticAt ℂ (fun ε => Y ε (.hitTime i j) y) 0 :=
    AnalyticAt.comp (f := fun ε : ℂ => (ε, y)) h3 (analyticAt_id.prod analyticAt_const)
  have s4 : AnalyticAt ℂ (fun ε => B.Y p ε (.hitTime i j) y) 0 :=
    AnalyticAt.comp (f := fun ε : ℂ => (ε, y)) h4 (analyticAt_id.prod analyticAt_const)
  exact tr4JetTrunc_eq_of_coeff_sub N s3 s4 h1

/-- The card `T_6_3_tr4_launch_hit_time_slices`. -/
theorem S_6_3_tr4_launch_hit_time_slices_v1
    (h1 : T_6_3_tr3_coeff_sub_of_jet_trunc_vec)
    (h2 : T_6_3_tr3_hit_time_jets_abstract)
    (h3 : T_6_jet_inverse_congruent)
    (h4 : T_6_3_taylor_coeff_bound)
    (h5 : T_6_3_taylor_hasSum)
    (h6 : T_6_3_geometric_tail)
    (h7 : T_6_jet_multivariate_comp_vec)
    (h8 : T_6_jet_coeff_clm_comp)
    (h9 : T_6_jet_coeff_trunc_formula) :
    T_6_3_tr4_launch_hit_time_slices := by
  unfold T_6_3_tr4_launch_hit_time_slices
  intro k P a E F W B hF hB N p hp hMoser hEval hContact i j x hx ray hV0
  exact @tr4_launchHitTimeSlices (fun _ _ => h1) (fun _ _ _ _ => h2) h3 h4 h5 h6 h7 h8 h9 k P a E F W B hF hB N p hp hMoser hEval hContact i j x hx ray hV0

end ProjectiveTwistorEinsteinGerms.Cards
