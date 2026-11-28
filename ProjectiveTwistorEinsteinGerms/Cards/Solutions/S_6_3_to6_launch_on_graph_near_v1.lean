module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_launch_on_graph_near
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_exists_preimage_near_type0
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_sky_family_hit_base_hit_dir
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem to6HitBase_continuous (c : Bool × Bool) : Continuous (hitBase c) := by
  refine continuous_pi fun p => ?_
  show Continuous fun w : Fin 5 → ℂ =>
    if p = (p1Hat c.1, p1Hat c.2) then 0
    else if p = (p1Other c.1, p1Hat c.2) then w 0
    else if p = (p1Hat c.1, p1Other c.2) then w 1 else w 2
  exact continuous_if_const _ (fun _ => continuous_const) fun _ =>
    continuous_if_const _ (fun _ => continuous_apply 0) fun _ =>
      continuous_if_const _ (fun _ => continuous_apply 1) fun _ => continuous_apply 2

private theorem to6_launchOnGraph_near (to6_exists_preimage_near : T_6_3_to6_exists_preimage_near_type0) (to6_skyFamily_hitBase_hitDir : T_6_3_to6_sky_family_hit_base_hit_dir) {P : GenerationPresentation} {D : GenerationDomains}
    {Y : ℂ → StoredRayTuple ℂ} {phys S : ℂ → RayTuple K5Chart} (i : K5Chart) {r : ℝ}
    (hr : 0 < r)
    (hN : ∀ᶠ ε in 𝓝 (0 : ℂ), IsLaunchChartNormalization P D (Y ε) (phys ε) (S ε))
    (hMos : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ z ∈ D.chart i,
      storedMoser (Y ε) i true (storedMoser (Y ε) i false z) = z)
    (hPhys : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
      (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
      (ρ₀ R K T Tm : ℝ),
      phys ε = generationRayTupleWithFrame P Λ g F γ A r Tm ∧ IsHitFlowData g F γ ρ₀ R K T ∧
      r ≤ R ∧ 3 * r ≤ Tm ∧ Tm ≤ T ∧
      IsHitTransition F γ Tm r P.physicalChart (hitTransition F γ Tm r P.physicalChart))
    (hpt : 0 < D.pointRadius)
    {z₀ : P9Pt} (hz₀ : z₀ ∈ D.chart i) (hchart : IsOpen (D.chart i))
    (hsky : z₀ 0 = 0 ∧ z₀ 1 = 0 ∧ z₀ 3 = 0)
    (hz2 : ‖z₀ 2‖ < 5 / 4) (hz4 : ‖z₀ 4‖ < 5 / 4)
    (hq₀ : ‖launchRayAngle z₀‖ < D.directionRadius)
    (hM0 : storedMoser (Y 0) i false z₀ = generationFlatToPhysical z₀)
    (hMc : ∀ s, ContinuousAt (fun v : ℂ × P9Pt => Y v.1 (.moser i false s) v.2) ((0 : ℂ), z₀))
    (hEc : ∀ s, ContinuousAt (fun v : ℂ × MPt => Y v.1 (.evaluation false s) v.2)
      ((0 : ℂ), (0 : MPt)))
    (hE0 : storedEval (Y 0) false 0 = 0)
    (hEi : ∀ s, AnalyticAt ℂ (fun v : ℂ × MPt => Y v.1 (.evaluation true s) v.2)
      ((0 : ℂ), (0 : MPt)))
    (hEi0 : storedEval (Y 0) true 0 = 0)
    (hEid : HasFDerivAt (storedEval (Y 0) true) (ContinuousLinearMap.id ℂ MPt) 0)
    (hW : ∀ s, AnalyticAt ℂ
      (fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graphDirectionInverse i s) v.2)
      ((0 : ℂ), ((0 : MPt), launchRayAngle z₀)))
    (atMark : ∀ q : K5Dir, ‖q‖ < D.directionRadius →
      generationLaunchLabel (Y 0) i 0 q = (q 0, q 1)) :
    ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      v.2 = k5Jet1 (fun q' => Y v.1 (.graph i) (launchRayStart P (Y v.1) i v.2, q'))
        (launchRayAngle v.2) := by
  -- step 1: the evaluation inverse is onto a neighbourhood of the mark, uniformly in `ε`
  have hEa : AnalyticAt ℂ (fun v : ℂ × MPt => storedEval (Y v.1) true v.2)
      ((0 : ℂ), (0 : MPt)) := AnalyticAt.pi hEi
  have hEder : fderiv ℂ (fun e : MPt => storedEval (Y ((0 : ℂ), e).1) true ((0 : ℂ), e).2) 0 =
      ContinuousLinearMap.id ℂ MPt := hEid.fderiv
  have hS1 := to6_exists_preimage_near hEa
    (by rw [hEder]; exact ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩)
    (Metric.ball_mem_nhds (0 : MPt) hpt)
  have hS1' : ∀ᶠ p : ℂ × MPt in 𝓝 ((0 : ℂ), (0 : MPt)),
      ∃ y ∈ Metric.ball (0 : MPt) D.pointRadius, storedEval (Y p.1) true y = p.2 := by
    have h0 : storedEval (Y ((0 : ℂ), (0 : MPt)).1) true ((0 : ℂ), (0 : MPt)).2 = 0 := hEi0
    rw [h0] at hS1
    exact hS1
  -- step 2: the direction inverse is onto a neighbourhood of `-q₀`, uniformly in `(ε, x)`
  set q₀ : K5Dir := launchRayAngle z₀
  have hW' : ∀ s, AnalyticAt ℂ
      (fun v : (ℂ × MPt) × K5Dir => Y v.1.1 (.graphDirectionInverse i s) (v.1.2, v.2))
      (((0 : ℂ), (0 : MPt)), q₀) := by
    intro s
    have hρ : AnalyticAt ℂ (fun v : (ℂ × MPt) × K5Dir => (v.1.1, (v.1.2, v.2)))
        (((0 : ℂ), (0 : MPt)), q₀) :=
      (AnalyticAt.comp (g := fun p : ℂ × MPt => p.1)
          (f := fun v : (ℂ × MPt) × K5Dir => v.1) analyticAt_fst analyticAt_fst).prod
        ((AnalyticAt.comp (g := fun p : ℂ × MPt => p.2)
          (f := fun v : (ℂ × MPt) × K5Dir => v.1) analyticAt_snd analyticAt_fst).prod
          analyticAt_snd)
    exact AnalyticAt.comp
      (g := fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graphDirectionInverse i s) v.2)
      (f := fun v : (ℂ × MPt) × K5Dir => (v.1.1, (v.1.2, v.2))) (hW s) hρ
  have hWa : AnalyticAt ℂ (fun v : (ℂ × MPt) × K5Dir =>
      (Y v.1.1 (.graphDirectionInverse i 0) (v.1.2, v.2),
        Y v.1.1 (.graphDirectionInverse i 1) (v.1.2, v.2))) (((0 : ℂ), (0 : MPt)), q₀) :=
    (hW' 0).prod (hW' 1)
  have hδpos : 0 < D.directionRadius - ‖q₀‖ := by linarith
  have hball : ∀ q ∈ Metric.ball q₀ (D.directionRadius - ‖q₀‖), ‖q‖ < D.directionRadius := by
    intro q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have h2 : ‖q‖ - ‖q₀‖ ≤ ‖q - q₀‖ := norm_sub_norm_le q q₀
    linarith
  have hlin : (fun q : K5Dir =>
      (Y (((0 : ℂ), (0 : MPt)), q).1.1 (.graphDirectionInverse i 0)
          ((((0 : ℂ), (0 : MPt)), q).1.2, (((0 : ℂ), (0 : MPt)), q).2),
        Y (((0 : ℂ), (0 : MPt)), q).1.1 (.graphDirectionInverse i 1)
          ((((0 : ℂ), (0 : MPt)), q).1.2, (((0 : ℂ), (0 : MPt)), q).2)))
      =ᶠ[𝓝 q₀] fun q : K5Dir => ((-q 0, -q 1) : ℂ × ℂ) := by
    filter_upwards [Metric.ball_mem_nhds q₀ hδpos] with q hq
    have h := atMark q (hball q hq)
    unfold generationLaunchLabel at h
    rw [Prod.mk.injEq] at h
    obtain ⟨h0, h1⟩ := h
    show (Y 0 (.graphDirectionInverse i 0) (0, q), Y 0 (.graphDirectionInverse i 1) (0, q)) =
      (-q 0, -q 1)
    rw [← h0, ← h1, neg_neg, neg_neg]
  have hlinD : HasFDerivAt (fun q : K5Dir => ((-q 0, -q 1) : ℂ × ℂ))
      ((-(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0)).prod
        (-(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1))) q₀ :=
    ((hasFDerivAt_apply 0 q₀).neg).prodMk ((hasFDerivAt_apply 1 q₀).neg)
  have hWder := (hlinD.congr_of_eventuallyEq hlin).fderiv
  have hS2 := to6_exists_preimage_near hWa (by
      rw [hWder]
      refine ⟨fun a b hab => ?_, fun c => ⟨![-c.1, -c.2], ?_⟩⟩
      · have h1 : -a 0 = -b 0 := congrArg Prod.fst hab
        have h2 : -a 1 = -b 1 := congrArg Prod.snd hab
        funext k
        fin_cases k
        · exact neg_inj.mp h1
        · exact neg_inj.mp h2
      · show ((-(-c.1), -(-c.2)) : ℂ × ℂ) = c
        exact Prod.ext (neg_neg c.1) (neg_neg c.2))
    (Metric.ball_mem_nhds q₀ hδpos)
  have hW0 : (Y (((0 : ℂ), (0 : MPt)), q₀).1.1 (.graphDirectionInverse i 0)
          ((((0 : ℂ), (0 : MPt)), q₀).1.2, (((0 : ℂ), (0 : MPt)), q₀).2),
        Y (((0 : ℂ), (0 : MPt)), q₀).1.1 (.graphDirectionInverse i 1)
          ((((0 : ℂ), (0 : MPt)), q₀).1.2, (((0 : ℂ), (0 : MPt)), q₀).2)) =
      ((-z₀ 2, -z₀ 4) : ℂ × ℂ) :=
    hlin.eq_of_nhds
  rw [hW0] at hS2
  -- step 3: limits at `(0, z₀)`
  have hMcont : ContinuousAt (fun v : ℂ × P9Pt => storedMoser (Y v.1) i false v.2)
      ((0 : ℂ), z₀) := continuousAt_pi.2 hMc
  have hMt : Tendsto (fun v : ℂ × P9Pt => storedMoser (Y v.1) i false v.2) (𝓝 ((0 : ℂ), z₀))
      (𝓝 (generationFlatToPhysical z₀)) := by
    rw [← hM0]
    exact hMcont
  have hHB0 : hitBase (P.physicalChart i) (generationFlatToPhysical z₀) = 0 := by
    funext p
    simp [hitBase, generationFlatToPhysical, hsky.1, hsky.2.1, hsky.2.2]
  have hHBt : Tendsto (fun v : ℂ × P9Pt =>
      hitBase (P.physicalChart i) (storedMoser (Y v.1) i false v.2)) (𝓝 ((0 : ℂ), z₀))
      (𝓝 0) := by
    rw [← hHB0]
    exact ((to6HitBase_continuous (P.physicalChart i)).tendsto _).comp hMt
  have hpair : Tendsto (fun v : ℂ × P9Pt =>
      (v.1, hitBase (P.physicalChart i) (storedMoser (Y v.1) i false v.2))) (𝓝 ((0 : ℂ), z₀))
      (𝓝 ((0 : ℂ), (0 : MPt))) :=
    (continuous_fst.tendsto ((0 : ℂ), z₀)).prodMk_nhds hHBt
  have hxt : Tendsto (fun v : ℂ × P9Pt => storedEval (Y v.1) false
      (hitBase (P.physicalChart i) (storedMoser (Y v.1) i false v.2))) (𝓝 ((0 : ℂ), z₀))
      (𝓝 0) := by
    rw [← hE0]
    exact tendsto_pi_nhds.2 fun s => (hEc s).tendsto.comp hpair
  have hdirt : Tendsto (fun v : ℂ × P9Pt =>
      ((storedMoser (Y v.1) i false v.2 3, storedMoser (Y v.1) i false v.2 4) : ℂ × ℂ))
      (𝓝 ((0 : ℂ), z₀)) (𝓝 ((-z₀ 2, -z₀ 4) : ℂ × ℂ)) := by
    have h3 : generationFlatToPhysical z₀ 3 = -z₀ 2 := by simp [generationFlatToPhysical]
    have h4 : generationFlatToPhysical z₀ 4 = -z₀ 4 := by simp [generationFlatToPhysical]
    rw [← h3, ← h4]
    exact (((continuous_apply 3).tendsto _).comp hMt).prodMk_nhds
      (((continuous_apply 4).tendsto _).comp hMt)
  have hquad : Tendsto (fun v : ℂ × P9Pt =>
      (((v.1, storedEval (Y v.1) false
          (hitBase (P.physicalChart i) (storedMoser (Y v.1) i false v.2))) : ℂ × MPt),
        ((storedMoser (Y v.1) i false v.2 3, storedMoser (Y v.1) i false v.2 4) : ℂ × ℂ)))
      (𝓝 ((0 : ℂ), z₀)) (𝓝 (((0 : ℂ), (0 : MPt)), ((-z₀ 2, -z₀ 4) : ℂ × ℂ))) :=
    ((continuous_fst.tendsto ((0 : ℂ), z₀)).prodMk_nhds hxt).prodMk_nhds hdirt
  have hfst : Tendsto (fun v : ℂ × P9Pt => v.1) (𝓝 ((0 : ℂ), z₀)) (𝓝 (0 : ℂ)) :=
    continuous_fst.tendsto ((0 : ℂ), z₀)
  have hsmall : ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      ‖hitBase (P.physicalChart i) (storedMoser (Y v.1) i false v.2)‖ < r / 5 :=
    hHBt.norm.eventually (eventually_lt_nhds (by rw [norm_zero]; linarith))
  have hd3 : ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      ‖storedMoser (Y v.1) i false v.2 3‖ < 5 / 4 :=
    ((continuous_fst.tendsto _).comp hdirt).norm.eventually
      (eventually_lt_nhds (by show ‖-z₀ 2‖ < 5 / 4; rw [norm_neg]; exact hz2))
  have hd4 : ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      ‖storedMoser (Y v.1) i false v.2 4‖ < 5 / 4 :=
    ((continuous_snd.tendsto _).comp hdirt).norm.eventually
      (eventually_lt_nhds (by show ‖-z₀ 4‖ < 5 / 4; rw [norm_neg]; exact hz4))
  -- step 4: the point
  filter_upwards [hfst.eventually hN, hfst.eventually hMos, hfst.eventually hPhys,
    (continuous_snd.tendsto ((0 : ℂ), z₀)).eventually (hchart.mem_nhds hz₀), hsmall, hd3, hd4,
    hpair.eventually hS1', hquad.eventually hS2] with v hNv hMv hPv hzc hb h3 h4 hy hq
  obtain ⟨Λ, g, F, γ, A, ρ₀, R, K, T, Tm, hphys, hD, hrR, h3r, hTm, hφ⟩ := hPv
  obtain ⟨y, hyb, hyE₀⟩ := hy
  have hyE : storedEval (Y v.1) true y =
      hitBase (P.physicalChart i) (storedMoser (Y v.1) i false v.2) := hyE₀
  obtain ⟨q', hq'b, hq'E⟩ := hq
  have hq'R : ‖q'‖ < D.directionRadius := hball q' hq'b
  -- the stored chart normalization at `ε = v.1`
  rcases hS : S v.1 with ⟨U, O, φ, α, cc, Q, G1, G2, G3, G4, G5⟩
  rw [hS, hphys] at hNv
  obtain ⟨-, -, hballN⟩ := hNv
  have hEy := (hballN y hyb).1
  rw [hyE] at hEy
  -- `hEy : E(h) = y`, so the start is `y` and `E⁻¹` of it is `h`
  have hx₀ : launchRayStart P (Y v.1) i v.2 = y := hEy
  have hx₀b : launchRayStart P (Y v.1) i v.2 ∈ Metric.ball (0 : MPt) D.pointRadius := by
    rw [hx₀]
    exact hyb
  have hEinv : storedEval (Y v.1) true (launchRayStart P (Y v.1) i v.2) =
      hitBase (P.physicalChart i) (storedMoser (Y v.1) i false v.2) := by
    rw [hx₀]
    exact hyE
  obtain ⟨-, -, -, -, hgraph⟩ := hballN _ hx₀b
  obtain ⟨-, -, -, -, -, -, h7⟩ := hgraph i q' hq'R
  have hwpair : (Y v.1 (.graphDirectionInverse i 0) (launchRayStart P (Y v.1) i v.2, q'),
      Y v.1 (.graphDirectionInverse i 1) (launchRayStart P (Y v.1) i v.2, q')) =
      hitDir (storedMoser (Y v.1) i false v.2) := hq'E
  have hB := (to6_skyFamily_hitBase_hitDir hD hr hrR h3r hTm hφ i hb h3 h4).2
  have key : atlasCoord (hitTransition F γ Tm r P.physicalChart)
      (skyFamily F γ Tm r P.physicalChart
        (storedEval (Y v.1) true (launchRayStart P (Y v.1) i v.2))
        (P.physicalChart i).1 (P.physicalChart i).2
        (Y v.1 (.graphDirectionInverse i 0) (launchRayStart P (Y v.1) i v.2, q'),
          Y v.1 (.graphDirectionInverse i 1) (launchRayStart P (Y v.1) i v.2, q'))) i =
      storedMoser (Y v.1) i false v.2 := by
    rw [hEinv, hwpair]
    exact hB
  have h7' : storedMoser (Y v.1) i true (storedMoser (Y v.1) i false v.2) =
      k5Jet1 (fun q'' => Y v.1 (.graph i) (launchRayStart P (Y v.1) i v.2, q'')) q' := by
    rw [← key]
    exact h7
  rw [hMv v.2 hzc] at h7'
  have ha2 : v.2 2 = q' 0 := (congrFun h7' 2).trans rfl
  have ha4 : v.2 4 = q' 1 := (congrFun h7' 4).trans rfl
  have hangle : launchRayAngle v.2 = q' := by
    funext k
    fin_cases k
    · exact ha2
    · exact ha4
  rw [hangle]
  exact h7'

/-- The card `T_6_3_to6_launch_on_graph_near`. -/
theorem S_6_3_to6_launch_on_graph_near_v1
    (h1 : T_6_3_to6_exists_preimage_near_type0)
    (h2 : T_6_3_to6_sky_family_hit_base_hit_dir) :
    T_6_3_to6_launch_on_graph_near := by
  unfold T_6_3_to6_launch_on_graph_near
  intro P D Y phys S i r hr hN hMos hPhys hpt z₀ hz₀ hchart hsky hz2 hz4 hq₀ hM0 hMc hEc hE0 hEi hEi0 hEid hW atMark
  exact @to6_launchOnGraph_near h1 h2 P D Y phys S i r hr hN hMos hPhys hpt z₀ hz₀ hchart hsky hz2 hz4 hq₀ hM0 hMc hEc hE0 hEi hEi0 hEid hW atMark

end ProjectiveTwistorEinsteinGerms.Cards
