module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp4_native_family_side
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp4_native_det_of_witness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp4_reads_near_side
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_optical_column
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_symmetric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_clocked_hessian_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_clocked_optical_fundamental
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.PathConnected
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

private theorem tp4_entry_analyticAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : E → Fin 2 → Fin 2 → ℂ} {p : E} (h : AnalyticAt ℂ H p) (m n : Fin 2) :
    AnalyticAt ℂ (fun w => H w m n) p := by
  have h1 : AnalyticAt ℂ (fun w => H w m) p :=
    AnalyticAt.comp (g := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) m)
      (f := H) ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) m).analyticAt
        (H p)) h
  exact AnalyticAt.comp (g := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) n)
    (f := fun w => H w m)
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) n).analyticAt (H p m)) h1

private theorem tp4_matDeriv_eq_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : E × ℂ → Fin 2 → Fin 2 → ℂ} {p : E} {u : ℂ} (hH : DifferentiableAt ℂ H (p, u)) :
    matDeriv 1 (fun t => H (p, t)) u = Matrix.of (fderiv ℂ H (p, u) ((0 : E), (1 : ℂ))) := by
  have h : HasDerivAt (fun t => H (p, t)) (fderiv ℂ H (p, u) ((0 : E), (1 : ℂ))) u :=
    HasFDerivAt.comp_hasDerivAt (x := u) hH.hasFDerivAt
      ((hasDerivAt_const u p).prodMk (hasDerivAt_id u))
  show Matrix.of (iteratedDeriv 1 (fun t => H (p, t)) u) = _
  rw [iteratedDeriv_one, h.deriv]

/-- The determinant of the time derivative stays nonzero near a point where it is nonzero. -/
private theorem tp4_det_eventually {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {H : E × ℂ → Fin 2 → Fin 2 → ℂ} {p₀ : E} (hH : AnalyticAt ℂ H (p₀, 0))
    (h0 : (matDeriv 1 (fun t => H (p₀, t)) 0).det ≠ 0) :
    ∀ᶠ w in 𝓝 (p₀, (0 : ℂ)), (matDeriv 1 (fun t => H (w.1, t)) w.2).det ≠ 0 := by
  have hDc : ContinuousAt (fun w => fderiv ℂ H w ((0 : E), (1 : ℂ))) (p₀, 0) :=
    (ContinuousLinearMap.apply ℂ (Fin 2 → Fin 2 → ℂ) ((0 : E), (1 : ℂ))).continuous.continuousAt.comp
      hH.fderiv.continuousAt
  have he : ∀ a b, ContinuousAt (fun w => fderiv ℂ H w ((0 : E), (1 : ℂ)) a b) (p₀, 0) :=
    fun a b => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hDc a) b
  have hc : ContinuousAt (fun w => (Matrix.of (fderiv ℂ H w ((0 : E), (1 : ℂ)))).det) (p₀, 0) := by
    have h := ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
    have hfun : (fun w => (Matrix.of (fderiv ℂ H w ((0 : E), (1 : ℂ)))).det) =
        fun w => fderiv ℂ H w ((0 : E), (1 : ℂ)) 0 0 * fderiv ℂ H w ((0 : E), (1 : ℂ)) 1 1 -
          fderiv ℂ H w ((0 : E), (1 : ℂ)) 0 1 * fderiv ℂ H w ((0 : E), (1 : ℂ)) 1 0 := by
      funext w
      rw [Matrix.det_fin_two]
      rfl
    rw [hfun]
    exact h
  have h0' : (Matrix.of (fderiv ℂ H (p₀, 0) ((0 : E), (1 : ℂ)))).det ≠ 0 := by
    rw [← tp4_matDeriv_eq_fderiv hH.differentiableAt]
    exact h0
  filter_upwards [hc.eventually_ne h0', hH.eventually_analyticAt] with w hw hwa
  rw [tp4_matDeriv_eq_fderiv (p := w.1) (u := w.2) hwa.differentiableAt]
  exact hw

private theorem tp4_analyticAt_angle {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : E × P9Pt) : AnalyticAt ℂ (fun e : E × P9Pt => launchRayAngle e.2) p := by
  refine AnalyticAt.pi (f := fun k (e : E × P9Pt) => launchRayAngle e.2 k) fun k => ?_
  fin_cases k
  · show AnalyticAt ℂ (fun e : E × P9Pt => e.2 2) p
    exact AnalyticAt.comp (g := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2)
      (f := fun e : E × P9Pt => e.2)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt p.2) analyticAt_snd
  · show AnalyticAt ℂ (fun e : E × P9Pt => e.2 4) p
    exact AnalyticAt.comp (g := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4)
      (f := fun e : E × P9Pt => e.2)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4).analyticAt p.2) analyticAt_snd

/-- **The native optical family of one side.** -/
private theorem tp4_native_family_side (tp4_native_det_of_witness : T_6_3_tp4_native_det_of_witness) (tp4_readsNear_side : T_5_3_native_optical_column → T_5_3_native_hessian_symmetric → T_6_3_tp4_reads_near_side) (col : T_5_3_native_optical_column)
    (hsym : T_5_3_native_hessian_symmetric) (han : T_5_3_native_clocked_hessian_analytic)
    (fund : T_5_3_native_clocked_optical_fundamental)
    {P : GenerationPresentation} {D : GenerationDomains}
    {Y : ℂ → StoredRayTuple ℂ} {phys S : ℂ → RayTuple K5Chart} {g : ℂ → MetricField}
    (i : K5Chart)
    (hamp : ∀ᶠ ε in 𝓝 (0 : ℂ), IsLaunchChartNormalization P D (Y ε) (phys ε) (S ε) ∧
      IsStoredRayGeometry D (Y ε) (S ε))
    (hpt : 0 < D.pointRadius) {z₀ : P9Pt}
    (hq₀ : ‖launchRayAngle z₀‖ < D.directionRadius)
    (hstart : Tendsto (fun v : ℂ × P9Pt => launchRayStart P (Y v.1) i v.2)
      (𝓝 ((0 : ℂ), z₀)) (𝓝 0))
    (hf : AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graph i) v.2)
      ((0 : ℂ), ((0 : MPt), launchRayAngle z₀)))
    (hW : ∀ s : Fin 2, AnalyticAt ℂ
      (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graphDirectionInverse i s) v.2)
      ((0 : ℂ), ((0 : MPt), launchRayAngle z₀)))
    (atMark : ∀ q : K5Dir, ‖q‖ < D.directionRadius →
      generationLaunchLabel (Y 0) i 0 q = (q 0, q 1))
    (hOn : ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      v.2 = k5Jet1 (fun q' => Y v.1 (.graph i) (launchRayStart P (Y v.1) i v.2, q'))
        (launchRayAngle v.2))
    (hK1 : ∀ᶠ w : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)), match S w.1 with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        IsSkyChartCompatible O φ (Q w.2) ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q w.2 a b u) (Q w.2 a' b' u') →
            P1P1Same a b u a' b' u')
    {ρ : ℝ} {X : ℂ → P9Pt → ℂ → MPt} (hρ : 0 < ρ)
    (hid : ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ∀ (x : ℂ → MPt) (U : Set ℂ),
      IsLaunchOpticsRay P (Y y.1) (S y.1) (g y.1) i y.2 x U →
        Set.EqOn x (X y.1 y.2) (U ∩ Metric.ball (0 : ℂ) ρ))
    (hstart0 : launchRayStart P (Y 0) i z₀ = 0)
    (hX0 : X 0 z₀ 0 = launchRayStart P (Y 0) i z₀)
    (hXa : AnalyticAt ℂ (fun y : ℂ × P9Pt × ℂ => X y.1 y.2.1 y.2.2) ((0 : ℂ), z₀, (0 : ℂ)))
    (hray0 : ∃ (x : ℂ → MPt) (U : Set ℂ), IsLaunchOpticsRay P (Y 0) (S 0) (g 0) i z₀ x U)
    (hα0 : (S 0).2.2.2.1 i =ᶠ[𝓝 z₀] k5AlphaCLM) :
    ∃ r : ℝ, 0 < r ∧ ∃ Fm : ℂ → P9Pt → ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ m n, AnalyticAt ℂ (fun q : ℂ × P9Pt × ℂ => Fm q.1 q.2.1 q.2.2 m n)
        ((0 : ℂ), z₀, (0 : ℂ))) ∧
      ∀ r' : ℝ, 0 < r' → r' ≤ r → ∀ (ε : ℂ) (y : P9Pt), ‖ε‖ < r' → dist y z₀ < r' →
        TP4NativeReads P (Y ε) (S ε) (g ε) i y (Metric.ball (0 : ℂ) r') (tp4T Y X i ε y)
          (Fm ε y) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) r',
          AnalyticAt ℂ (fun e : ℂ × ℂ => tp4T Y X i e.1 y e.2) (ε, t) ∧
          AnalyticAt ℂ (fun e : ℂ × ℂ => fun a b => Fm e.1 y e.2 a b) (ε, t) := by
  -- the reads-near family
  have hRN := tp4_readsNear_side col hsym i hamp hpt hq₀ hstart hf hW atMark hOn hK1 hρ hid
  -- the clocked data
  set p₀ : ℂ × P9Pt := ((0 : ℂ), z₀) with hp₀
  have hX00 : X 0 z₀ 0 = 0 := hX0.trans hstart0
  have hXc : AnalyticAt ℂ (fun w : (ℂ × P9Pt) × ℂ => X w.1.1 w.1.2 w.2) (p₀, 0) :=
    AnalyticAt.comp (x := (p₀, (0 : ℂ))) (g := fun y : ℂ × P9Pt × ℂ => X y.1 y.2.1 y.2.2)
      (f := fun w : (ℂ × P9Pt) × ℂ => (w.1.1, w.1.2, w.2)) hXa
      ((((ContinuousLinearMap.fst ℂ ℂ P9Pt).comp (ContinuousLinearMap.fst ℂ (ℂ × P9Pt) ℂ)).prod
        (((ContinuousLinearMap.snd ℂ ℂ P9Pt).comp (ContinuousLinearMap.fst ℂ (ℂ × P9Pt) ℂ)).prod
          (ContinuousLinearMap.snd ℂ (ℂ × P9Pt) ℂ))).analyticAt _)
  have hGw : ∀ w : (ℂ × P9Pt) × (MPt × K5Dir), AnalyticAt ℂ
      (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graph i) v.2) (w.1.1, w.2) →
      AnalyticAt ℂ (fun w : (ℂ × P9Pt) × (MPt × K5Dir) => Y w.1.1 (.graph i) w.2) w :=
    fun w hw => AnalyticAt.comp (x := w) (g := fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graph i) v.2)
      (f := fun w : (ℂ × P9Pt) × (MPt × K5Dir) => (w.1.1, w.2)) hw
      ((((ContinuousLinearMap.fst ℂ ℂ P9Pt).comp
        (ContinuousLinearMap.fst ℂ (ℂ × P9Pt) (MPt × K5Dir))).prod
          (ContinuousLinearMap.snd ℂ (ℂ × P9Pt) (MPt × K5Dir))).analyticAt _)
  have hGa : AnalyticAt ℂ (fun w : (ℂ × P9Pt) × (MPt × K5Dir) => Y w.1.1 (.graph i) w.2)
      (p₀, X p₀.1 p₀.2 0, launchRayAngle p₀.2) := by
    apply hGw
    show AnalyticAt ℂ (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graph i) v.2)
      ((0 : ℂ), (X 0 z₀ 0, launchRayAngle z₀))
    rw [hX00]
    exact hf
  -- the joint Hessian
  have hmapc : ContinuousAt (fun w : (ℂ × P9Pt) × ℂ =>
      (w.1, X w.1.1 w.1.2 w.2, launchRayAngle w.1.2)) (p₀, 0) :=
    continuousAt_fst.prodMk (hXc.continuousAt.prodMk (by
      have hA : Continuous launchRayAngle := by
        refine continuous_pi fun k => ?_
        fin_cases k
        · exact continuous_apply 2
        · exact continuous_apply 4
      exact (hA.comp (continuous_snd.comp continuous_fst)).continuousAt))
  have hTan : ∀ᶠ w in 𝓝 (p₀, (0 : ℂ)),
      AnalyticAt ℂ (fun w : (ℂ × P9Pt) × ℂ => tp4T Y X i w.1.1 w.1.2 w.2) w := by
    have hG1 := (hmapc.tendsto.eventually hGa.eventually_analyticAt)
    filter_upwards [hG1, hXc.eventually_analyticAt] with w h1 h2
    exact han (fun w : (ℂ × P9Pt) × (MPt × K5Dir) => Y w.1.1 (.graph i) w.2)
      (fun w : (ℂ × P9Pt) × ℂ => X w.1.1 w.1.2 w.2) (fun e : ℂ × P9Pt => launchRayAngle e.2)
      w h1 h2 (tp4_analyticAt_angle w.1)
  -- the determinant at the centre
  have hRN0 : TP4NativeReadsNear P (Y 0) (g 0) (S 0).2.1 (S 0).2.2.1 (S 0).2.2.2.1
      (S 0).2.2.2.2.2.1 i z₀
      (fun u => nativeAngleHessian (fun q => Y 0 (.graph i) (X 0 z₀ u, q)) (launchRayAngle z₀)) :=
    hRN.self_of_nhds
  have hTd0 : DifferentiableAt ℂ (fun u => tp4T Y X i 0 z₀ u) 0 :=
    (AnalyticAt.comp (g := fun w : (ℂ × P9Pt) × ℂ => tp4T Y X i w.1.1 w.1.2 w.2)
      (f := fun u : ℂ => (p₀, u)) hTan.self_of_nhds
      (analyticAt_const.prod analyticAt_id)).differentiableAt
  have hdet0 : (matDeriv 1 (fun u => tp4T Y X i 0 z₀ u) 0).det ≠ 0 := by
    obtain ⟨x, U, hopt⟩ := hray0
    rcases hS0 : S 0 with ⟨U', O, φ, α, c, Q, G1, G2, G3, G4, G5⟩
    rw [hS0] at hopt hα0 hRN0
    dsimp only [IsLaunchOpticsRay] at hopt
    obtain ⟨A, B, w, e, f, G, htsg, h0U, hconv, hx0, hode⟩ := hopt
    exact tp4_native_det_of_witness hα0 htsg h0U hTd0
      (hRN0 A B x w e f U G htsg h0U hconv hx0 hode)
  -- the fundamental matrices
  obtain ⟨H, r, hr, hHa, hHf⟩ := fund
    (fun w : (ℂ × P9Pt) × (MPt × K5Dir) => Y w.1.1 (.graph i) w.2)
    (fun w : (ℂ × P9Pt) × ℂ => X w.1.1 w.1.2 w.2) (fun e : ℂ × P9Pt => launchRayAngle e.2) p₀
    hGa hXc (tp4_analyticAt_angle p₀) hdet0
  have hdetEv := tp4_det_eventually (H := fun w : (ℂ × P9Pt) × ℂ => tp4T Y X i w.1.1 w.1.2 w.2)
    hTan.self_of_nhds hdet0
  obtain ⟨r1, hr1, h1⟩ := Metric.eventually_nhds_iff.mp (hTan.and hdetEv)
  obtain ⟨r2, hr2, h2⟩ := Metric.eventually_nhds_iff.mp hRN
  refine ⟨min (min r1 r2) r, lt_min (lt_min hr1 hr2) hr, fun ε y t => H ((ε, y), t), ?_, ?_⟩
  · intro m n
    have hH0 : AnalyticAt ℂ H (p₀, 0) :=
      hHa (p₀, 0) ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
    exact AnalyticAt.comp (x := ((0 : ℂ), z₀, (0 : ℂ))) (g := fun w : (ℂ × P9Pt) × ℂ => H w m n)
      (f := fun q : ℂ × P9Pt × ℂ => ((q.1, q.2.1), q.2.2)) (tp4_entry_analyticAt hH0 m n)
      ((((ContinuousLinearMap.fst ℂ ℂ (P9Pt × ℂ)).prod
        ((ContinuousLinearMap.fst ℂ P9Pt ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (P9Pt × ℂ)))).prod
          ((ContinuousLinearMap.snd ℂ P9Pt ℂ).comp
            (ContinuousLinearMap.snd ℂ ℂ (P9Pt × ℂ)))).analyticAt _)
  intro r' hr' hr'r ε y hε hy
  have hr'1 : r' ≤ r1 := hr'r.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr'2 : r' ≤ r2 := hr'r.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr'3 : r' ≤ r := hr'r.trans (min_le_right _ _)
  have hεy : dist ((ε, y) : ℂ × P9Pt) p₀ < r' := by
    rw [hp₀, Prod.dist_eq, dist_zero_right]
    exact max_lt hε hy
  have hpt' : ∀ t ∈ Metric.ball (0 : ℂ) r',
      dist (((ε, y), t) : (ℂ × P9Pt) × ℂ) (p₀, 0) < r' := by
    intro t ht
    rw [Prod.dist_eq]
    exact max_lt hεy (Metric.mem_ball.mp ht)
  have hgood : ∀ t ∈ Metric.ball (0 : ℂ) r',
      AnalyticAt ℂ (fun w : (ℂ × P9Pt) × ℂ => tp4T Y X i w.1.1 w.1.2 w.2) ((ε, y), t) ∧
        (matDeriv 1 (fun t' => tp4T Y X i ε y t') t).det ≠ 0 :=
    fun t ht => h1 (lt_of_lt_of_le (hpt' t ht) hr'1)
  have hHat : ∀ t ∈ Metric.ball (0 : ℂ) r', AnalyticAt ℂ H ((ε, y), t) := fun t ht =>
    hHa ((ε, y), t) ⟨lt_of_lt_of_le hεy hr'3, lt_of_lt_of_le (Metric.mem_ball.mp ht) hr'3⟩
  have hfundr := hHf (ε, y) (lt_of_lt_of_le hεy hr'3)
  refine ⟨⟨?_, fun t ht => (hgood t ht).2, ?_, h2 (lt_of_lt_of_le hεy hr'2)⟩, ?_⟩
  · intro t ht
    exact (AnalyticAt.comp (g := fun w : (ℂ × P9Pt) × ℂ => tp4T Y X i w.1.1 w.1.2 w.2)
      (f := fun u : ℂ => ((ε, y), u)) (hgood t ht).1
      (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
  · refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hr', hfundr.2.2.1, fun t ht => ?_⟩
    exact hfundr.2.2.2 t (Metric.ball_subset_ball hr'3 ht)
  · intro t ht
    refine ⟨?_, ?_⟩
    · exact AnalyticAt.comp (x := (ε, t))
        (g := fun w : (ℂ × P9Pt) × ℂ => tp4T Y X i w.1.1 w.1.2 w.2)
        (f := fun e : ℂ × ℂ => ((e.1, y), e.2)) (hgood t ht).1
        ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)
    · exact AnalyticAt.comp (x := (ε, t)) (g := H) (f := fun e : ℂ × ℂ => ((e.1, y), e.2))
        (hHat t ht)
        ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd)

/-- The card `T_6_3_tp4_native_family_side`. -/
theorem S_6_3_tp4_native_family_side_v1
    (h1 : T_6_3_tp4_native_det_of_witness)
    (h2 : T_6_3_tp4_reads_near_side)
    (h3 : T_5_3_native_optical_column)
    (h4 : T_5_3_native_hessian_symmetric)
    (h5 : T_5_3_native_clocked_hessian_analytic)
    (h6 : T_5_3_native_clocked_optical_fundamental) :
    T_6_3_tp4_native_family_side := by
  unfold T_6_3_tp4_native_family_side
  intro P D Y phys S g i hamp hpt z₀ hq₀ hstart hf hW atMark hOn hK1 ρ X hρ hid hstart0 hX0 hXa hray0 hα0
  exact @tp4_native_family_side h1 (fun _ _ => h2) h3 h4 h5 h6 P D Y phys S g i hamp hpt z₀ hq₀ hstart hf hW atMark hOn hK1 ρ X hρ hid hstart0 hX0 hXa hray0 hα0

end ProjectiveTwistorEinsteinGerms.Cards
