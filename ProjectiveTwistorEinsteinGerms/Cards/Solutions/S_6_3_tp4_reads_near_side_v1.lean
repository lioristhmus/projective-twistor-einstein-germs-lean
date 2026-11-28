module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp4_reads_near_side
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_exists_preimage_near_type0
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tp4_native_span_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_p1p1_same_conv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_optical_column
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_native_hessian_symmetric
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
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Analysis.Analytic.Composition
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem tp4bAtlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (h : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q) :
    AtlasSame O φ q p := by
  obtain ⟨-, -, -, -, maps, inv, -, -⟩ := h
  obtain ⟨hp, hq⟩ := hpq
  refine ⟨?_, ?_⟩
  · rw [← hq]
    exact maps p.1 q.1 hp
  · rw [← hq]
    exact inv p.1 q.1 p.2 hp

private theorem tp4bAtlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (h : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)} (hpq : AtlasSame O φ p q)
    (hqr : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨-, -, -, -, -, -, cocycle, -⟩ := h
  obtain ⟨hp, hq⟩ := hpq
  obtain ⟨hq', hr⟩ := hqr
  have hmem : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by
    rw [hq]
    exact hq'
  obtain ⟨hpr, heq⟩ := cocycle p.1 q.1 r.1 p.2 hp hmem
  refine ⟨hpr, ?_⟩
  rw [← heq, hq, hr]

private theorem tp4bGraphClause {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {phys S : RayTuple K5Chart}
    (hN : IsLaunchChartNormalization P D Y phys S) (i : K5Chart) {x : MPt}
    (hx : x ∈ Metric.ball (0 : MPt) D.pointRadius) {q : K5Dir}
    (hq : ‖q‖ < D.directionRadius) :
    match S with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      AtlasSame O φ (Q x i.2 i.1 (generationLaunchLabel Y i x q))
        (i, k5Jet1 (fun q' => Y (.graph i) (x, q')) q) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := phys
  obtain ⟨_, O, φ, _, _, Q, _, _, _, _, _⟩ := S
  obtain ⟨-, -, hball⟩ := hN
  obtain ⟨-, hsame, -, -, -, -, hmodel⟩ := (hball x hx).2.2.2.2 i q hq
  exact ⟨hsame.1, hsame.2.trans hmodel⟩

private theorem tp4bLabelAt {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {phys S : RayTuple K5Chart}
    (hN : IsLaunchChartNormalization P D Y phys S) (hG : IsStoredRayGeometry D Y S)
    (i : K5Chart) {z : P9Pt} {x₁ : MPt} (hx₁ : x₁ ∈ Metric.ball (0 : MPt) D.pointRadius)
    {q : K5Dir} (hq : ‖q‖ < D.directionRadius)
    (hOn : z = k5Jet1 (fun q' => Y (.graph i) (x₁, q')) q) :
    match S with
    | (_, O, φ, _, _, Q, _, _, _, _, _) =>
      (∀ a b u a' b' u', AtlasSame O φ (Q x₁ a b u) (Q x₁ a' b' u') →
        P1P1Same a b u a' b' u') →
      ∀ (A B : Bool) (w₁ : ℂ × ℂ), AtlasInChart O (Q x₁ A B w₁) i →
        atlasCoord φ (Q x₁ A B w₁) i = z →
        P1P1Same A B w₁ i.2 i.1 (generationLaunchLabel Y i x₁ q) := by
  have hgr := tp4bGraphClause hN i hx₁ hq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := phys
  obtain ⟨_, O, φ, _, _, Q, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, -, hAtlas, -⟩ := hG
  intro hinj A B w₁ hin hco
  have hgr' : AtlasSame O φ (Q x₁ i.2 i.1 (generationLaunchLabel Y i x₁ q))
      (i, k5Jet1 (fun q' => Y (.graph i) (x₁, q')) q) := hgr
  have hone : AtlasSame O φ (Q x₁ A B w₁) (i, k5Jet1 (fun q' => Y (.graph i) (x₁, q')) q) :=
    ⟨hin, hco.trans hOn⟩
  exact hinj _ _ _ _ _ _ (tp4bAtlasSame_trans hAtlas hone (tp4bAtlasSame_symm hAtlas hgr'))

/-- **Reads near the start, one side.** -/
private theorem tp4_readsNear_side (to6_exists_preimage_near : T_6_3_to6_exists_preimage_near_type0) (tp4_native_span_at : T_5_3_native_optical_column → T_6_3_tp4_native_span_at) (tr3_p1p1Same_conv : T_6_3_tr3_p1p1_same_conv) (col : T_5_3_native_optical_column)
    (hsym : T_5_3_native_hessian_symmetric)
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
        Set.EqOn x (X y.1 y.2) (U ∩ Metric.ball (0 : ℂ) ρ)) :
    ∀ᶠ v : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      TP4NativeReadsNear P (Y v.1) (g v.1) (S v.1).2.1 (S v.1).2.2.1 (S v.1).2.2.2.1
        (S v.1).2.2.2.2.2.1 i v.2
        (fun u => nativeAngleHessian (fun q => Y v.1 (.graph i) (X v.1 v.2 u, q))
          (launchRayAngle v.2)) := by
  have hfst : Tendsto (fun v : ℂ × P9Pt => v.1) (𝓝 ((0 : ℂ), z₀)) (𝓝 (0 : ℂ)) :=
    continuous_fst.tendsto ((0 : ℂ), z₀)
  have hsnd : Tendsto (fun v : ℂ × P9Pt => v.2) (𝓝 ((0 : ℂ), z₀)) (𝓝 z₀) :=
    continuous_snd.tendsto ((0 : ℂ), z₀)
  have hAngC : Continuous launchRayAngle := by
    refine continuous_pi fun k => ?_
    fin_cases k
    · exact continuous_apply 2
    · exact continuous_apply 4
  have hang : Tendsto (fun v : ℂ × P9Pt => launchRayAngle v.2) (𝓝 ((0 : ℂ), z₀))
      (𝓝 (launchRayAngle z₀)) := (hAngC.tendsto z₀).comp hsnd
  have hpx : Tendsto (fun v : ℂ × P9Pt => (v.1, launchRayStart P (Y v.1) i v.2))
      (𝓝 ((0 : ℂ), z₀)) (𝓝 ((0 : ℂ), (0 : MPt))) := hfst.prodMk_nhds hstart
  have hpxq' : Tendsto (fun v : ℂ × P9Pt =>
      ((v.1, launchRayStart P (Y v.1) i v.2), launchRayAngle v.2))
      (𝓝 ((0 : ℂ), z₀)) (𝓝 (((0 : ℂ), (0 : MPt)), launchRayAngle z₀)) :=
    hpx.prodMk_nhds hang
  have hρ' : AnalyticAt ℂ (fun v : (ℂ × MPt) × K5Dir => (v.1.1, (v.1.2, v.2)))
      (((0 : ℂ), (0 : MPt)), launchRayAngle z₀) :=
    (AnalyticAt.comp (g := fun p : ℂ × MPt => p.1)
        (f := fun v : (ℂ × MPt) × K5Dir => v.1) analyticAt_fst analyticAt_fst).prod
      ((AnalyticAt.comp (g := fun p : ℂ × MPt => p.2)
        (f := fun v : (ℂ × MPt) × K5Dir => v.1) analyticAt_snd analyticAt_fst).prod
        analyticAt_snd)
  have hW' : ∀ s : Fin 2, AnalyticAt ℂ
      (fun v : (ℂ × MPt) × K5Dir => Y v.1.1 (.graphDirectionInverse i s) (v.1.2, v.2))
      (((0 : ℂ), (0 : MPt)), launchRayAngle z₀) := fun s =>
    AnalyticAt.comp
      (g := fun v : ℂ × (MPt × K5Dir) => Y v.1 (.graphDirectionInverse i s) v.2)
      (f := fun v : (ℂ × MPt) × K5Dir => (v.1.1, (v.1.2, v.2))) (hW s) hρ'
  have hℓ : AnalyticAt ℂ
      (fun y : (ℂ × MPt) × K5Dir => generationLaunchLabel (Y y.1.1) i y.1.2 y.2)
      (((0 : ℂ), (0 : MPt)), launchRayAngle z₀) :=
    ((hW' 0).neg).prod ((hW' 1).neg)
  have hδ : 0 < D.directionRadius - ‖launchRayAngle z₀‖ := by linarith
  have hballq : ∀ q ∈ Metric.ball (launchRayAngle z₀) (D.directionRadius - ‖launchRayAngle z₀‖),
      ‖q‖ < D.directionRadius := by
    intro q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have h2 : ‖q‖ - ‖launchRayAngle z₀‖ ≤ ‖q - launchRayAngle z₀‖ :=
      norm_sub_norm_le q (launchRayAngle z₀)
    linarith
  have hmark : (fun q : K5Dir => generationLaunchLabel (Y 0) i 0 q) =ᶠ[𝓝 (launchRayAngle z₀)]
      ⇑(ContinuousLinearEquiv.finTwoArrow ℂ ℂ) := by
    filter_upwards [Metric.ball_mem_nhds (launchRayAngle z₀) hδ] with q hq
    simp only [ContinuousLinearEquiv.finTwoArrow_apply]
    exact atMark q (hballq q hq)
  have hd1 : HasFDerivAt (fun q : K5Dir => generationLaunchLabel (Y 0) i 0 q)
      (ContinuousLinearEquiv.finTwoArrow ℂ ℂ : K5Dir →L[ℂ] ℂ × ℂ) (launchRayAngle z₀) :=
    (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).hasFDerivAt.congr_of_eventuallyEq hmark
  have hbij : Function.Bijective (fderiv ℂ
      (fun q : K5Dir => generationLaunchLabel (Y 0) i 0 q) (launchRayAngle z₀)) := by
    rw [hd1.fderiv, ContinuousLinearEquiv.coe_coe]
    exact (ContinuousLinearEquiv.finTwoArrow ℂ ℂ).bijective
  have hsurj := to6_exists_preimage_near
    (f := fun y : (ℂ × MPt) × K5Dir => generationLaunchLabel (Y y.1.1) i y.1.2 y.2)
    (l₀ := ((0 : ℂ), (0 : MPt))) (e₀ := launchRayAngle z₀) hℓ hbij
    (Metric.ball_mem_nhds (launchRayAngle z₀) hδ)
  have hℓt : Tendsto (fun v : ℂ × P9Pt => ((v.1, launchRayStart P (Y v.1) i v.2),
      generationLaunchLabel (Y v.1) i (launchRayStart P (Y v.1) i v.2) (launchRayAngle v.2)))
      (𝓝 ((0 : ℂ), z₀))
      (𝓝 (((0 : ℂ), (0 : MPt)), generationLaunchLabel (Y 0) i 0 (launchRayAngle z₀))) :=
    hpx.prodMk_nhds (hℓ.continuousAt.tendsto.comp hpxq')
  have hSv := hℓt.eventually hsurj.eventually_nhds
  -- the pointwise inputs near `((0, 0), q₀)`
  have hm2 : Tendsto (fun y : (ℂ × MPt) × K5Dir => (y.1.1, (y.1.2, y.2)))
      (𝓝 (((0 : ℂ), (0 : MPt)), launchRayAngle z₀))
      (𝓝 ((0 : ℂ), ((0 : MPt), launchRayAngle z₀))) :=
    (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).tendsto _
  have hE2 := hm2.eventually hf.eventually_analyticAt
  have hE7 := hm2.eventually (Filter.eventually_all.2 fun s => (hW s).eventually_analyticAt)
  have hE4 : ∀ᶠ y : (ℂ × MPt) × K5Dir in 𝓝 (((0 : ℂ), (0 : MPt)), launchRayAngle z₀),
      ‖y.1.2‖ < D.pointRadius :=
    (continuous_fst.snd.tendsto (((0 : ℂ), (0 : MPt)), launchRayAngle z₀)).norm.eventually
      (eventually_lt_nhds (by simpa using hpt))
  have hE5 : ∀ᶠ y : (ℂ × MPt) × K5Dir in 𝓝 (((0 : ℂ), (0 : MPt)), launchRayAngle z₀),
      ‖y.2‖ < D.directionRadius :=
    (continuous_snd.tendsto (((0 : ℂ), (0 : MPt)), launchRayAngle z₀)).norm.eventually
      (eventually_lt_nhds hq₀)
  have hm4 : Tendsto (fun y : (ℂ × MPt) × K5Dir => y.1)
      (𝓝 (((0 : ℂ), (0 : MPt)), launchRayAngle z₀)) (𝓝 ((0 : ℂ), (0 : MPt))) :=
    continuous_fst.tendsto _
  have hE6 := hm4.eventually hK1
  have hGood := hE2.and (hE7.and (hE4.and (hE5.and hE6)))
  have hGv := hpxq'.eventually hGood.eventually_nhds
  filter_upwards [hfst.eventually hamp, hGv, hSv, hOn, hid] with v hA hGd hSurj hOnv hidv
  obtain ⟨hN, hG⟩ := hA
  obtain ⟨-, -, hx0b, hq, hK10⟩ := hGd.self_of_nhds
  have hx0ball : launchRayStart P (Y v.1) i v.2 ∈ Metric.ball (0 : MPt) D.pointRadius :=
    mem_ball_zero_iff.2 hx0b
  have hK10' : match S v.1 with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        IsSkyChartCompatible O φ (Q (launchRayStart P (Y v.1) i v.2)) ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q (launchRayStart P (Y v.1) i v.2) a b u)
            (Q (launchRayStart P (Y v.1) i v.2) a' b' u') → P1P1Same a b u a' b' u' := hK10
  rcases hS : S v.1 with ⟨U', O, φ, α, c, Q, G1, G2, G3, G4, G5⟩
  rw [hS] at hN hG hK10' hidv
  have hN' := hN
  have hG' := hG
  have hLabel0 := tp4bLabelAt (q := launchRayAngle v.2) hN hG i hx0ball hq hOnv
  obtain ⟨-, -, -, -, -, -, -, hAtlas, -⟩ := hG'
  show TP4NativeReadsNear P (Y v.1) (g v.1) O φ α Q i v.2 _
  intro A B x w e f U G htsg h0U hconv hx0 hode
  have hopt : IsLaunchOpticsRay P (Y v.1) (U', O, φ, α, c, Q, G1, G2, G3, G4, G5) (g v.1) i v.2
      x U := by
    dsimp only [IsLaunchOpticsRay]
    exact ⟨A, B, w, e, f, G, htsg, h0U, hconv, hx0, hode⟩
  have hxX := hidv x U hopt
  have htsg' := htsg
  obtain ⟨-, -, hUo, hxd, hwd, -, htraj⟩ := htsg'
  obtain ⟨hin0, hco0, -⟩ := htraj 0 h0U
  rw [hx0] at hin0 hco0
  have hP0 := hLabel0 hK10'.2 A B (w 0) hin0 hco0
  obtain ⟨hκ0, hκc, hκev⟩ := tr3_p1p1Same_conv hP0
  have hxc : ContinuousAt x 0 := (hxd.differentiableAt (hUo.mem_nhds h0U)).continuousAt
  have hwc : ContinuousAt w 0 := (hwd.differentiableAt (hUo.mem_nhds h0U)).continuousAt
  have hxt : Tendsto x (𝓝 0) (𝓝 (launchRayStart P (Y v.1) i v.2)) := by
    rw [← hx0]
    exact hxc
  have hT1 : Tendsto (fun t : ℂ => ((v.1, x t), launchRayAngle v.2)) (𝓝 (0 : ℂ))
      (𝓝 ((v.1, launchRayStart P (Y v.1) i v.2), launchRayAngle v.2)) :=
    (tendsto_const_nhds.prodMk_nhds hxt).prodMk_nhds tendsto_const_nhds
  have hκt : Tendsto (fun t : ℂ => tr3Conv A B i.2 i.1 (w t)) (𝓝 (0 : ℂ))
      (𝓝 (generationLaunchLabel (Y v.1) i (launchRayStart P (Y v.1) i v.2)
        (launchRayAngle v.2))) := by
    rw [← hκ0]
    exact hκc.tendsto.comp hwc
  have hT2 : Tendsto (fun t : ℂ => ((v.1, x t), tr3Conv A B i.2 i.1 (w t))) (𝓝 (0 : ℂ))
      (𝓝 ((v.1, launchRayStart P (Y v.1) i v.2), generationLaunchLabel (Y v.1) i
        (launchRayStart P (Y v.1) i v.2) (launchRayAngle v.2))) :=
    (tendsto_const_nhds.prodMk_nhds hxt).prodMk_nhds hκt
  have hGt := hT1.eventually hGd
  have hSt := hT2.eventually hSurj
  have hPt := hwc.tendsto.eventually hκev
  filter_upwards [hGt, hSt, hPt, hUo.mem_nhds h0U, Metric.ball_mem_nhds (0 : ℂ) hρ] with t
    hGt' hSt' hPt' htU htρ
  obtain ⟨hfa, hWa, hxb, -, hK1n⟩ := hGt'
  obtain ⟨q', hq'b, hq'eq⟩ := hSt'
  have hK1t : IsSkyChartCompatible O φ (Q (x t)) ∧
      ∀ a b u a' b' u', AtlasSame O φ (Q (x t) a b u) (Q (x t) a' b' u') →
        P1P1Same a b u a' b' u' := by
    have h : match S v.1 with
        | (_, O, φ, _, _, Q, _, _, _, _, _) =>
          IsSkyChartCompatible O φ (Q (x t)) ∧
            ∀ a b u a' b' u', AtlasSame O φ (Q (x t) a b u) (Q (x t) a' b' u') →
              P1P1Same a b u a' b' u' := hK1n
    rw [hS] at h
    exact h
  have hxtb : x t ∈ Metric.ball (0 : MPt) D.pointRadius := mem_ball_zero_iff.2 hxb
  obtain ⟨hin, hco, -⟩ := htraj t htU
  have hgr : AtlasSame O φ (Q (x t) i.2 i.1 (generationLaunchLabel (Y v.1) i (x t) q'))
      (i, k5Jet1 (fun q'' => Y v.1 (.graph i) (x t, q'')) q') :=
    tp4bGraphClause hN i hxtb (hballq q' hq'b)
  have hPl' : P1P1Same A B (w t) i.2 i.1 (generationLaunchLabel (Y v.1) i (x t) q') := by
    rw [hq'eq]
    exact hPt'
  have h1 : AtlasSame O φ (Q (x t) A B (w t)) (i, k5Jet1 (fun q'' => Y v.1 (.graph i) (x t, q'')) q') :=
    tp4bAtlasSame_trans hAtlas (hK1t.1 _ _ _ _ _ _ hPl') hgr
  have hz : v.2 = k5Jet1 (fun q'' => Y v.1 (.graph i) (x t, q'')) q' := hco.symm.trans h1.2
  have hqq : launchRayAngle v.2 = q' := by
    funext k
    fin_cases k
    · exact (congrFun hz 2).trans rfl
    · exact (congrFun hz 4).trans rfl
  have hOnt : v.2 = k5Jet1 (fun q'' => Y v.1 (.graph i) (x t, q'')) (launchRayAngle v.2) := by
    rw [hqq]
    exact hz
  have hPl : P1P1Same A B (w t) i.2 i.1
      (generationLaunchLabel (Y v.1) i (x t) (launchRayAngle v.2)) := by
    rw [hqq]
    exact hPl'
  have hfs : AnalyticAt ℂ (fun q'' => Y v.1 (.graph i) (x t, q'')) (launchRayAngle v.2) :=
    AnalyticAt.comp (g := fun w' : ℂ × (MPt × K5Dir) => Y w'.1 (.graph i) w'.2)
      (f := fun q'' : K5Dir => (v.1, (x t, q''))) hfa
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
  have hWs : ∀ s : Fin 2, AnalyticAt ℂ
      (fun q'' => Y v.1 (.graphDirectionInverse i s) (x t, q'')) (launchRayAngle v.2) :=
    fun s => AnalyticAt.comp
      (g := fun w' : ℂ × (MPt × K5Dir) => Y w'.1 (.graphDirectionInverse i s) w'.2)
      (f := fun q'' : K5Dir => (v.1, (x t, q''))) (hWa s)
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
  have hℓd : DifferentiableAt ℂ (fun q'' => generationLaunchLabel (Y v.1) i (x t) q'')
      (launchRayAngle v.2) :=
    (((hWs 0).neg).prod ((hWs 1).neg)).differentiableAt
  have hspan := tp4_native_span_at col hN' hG i hxtb hq hOnt hfs hℓd hK1t.1 A B (w t) hPl
  simp only [← hxX ⟨htU, htρ⟩]
  exact ⟨fun k l => hsym _ _ hfs k l, hspan⟩

/-- The card `T_6_3_tp4_reads_near_side`. -/
theorem S_6_3_tp4_reads_near_side_v1
    (h1 : T_6_3_to6_exists_preimage_near_type0)
    (h2 : T_6_3_tp4_native_span_at)
    (h3 : T_6_3_tr3_p1p1_same_conv)
    (h4 : T_5_3_native_optical_column)
    (h5 : T_5_3_native_hessian_symmetric) :
    T_6_3_tp4_reads_near_side := by
  unfold T_6_3_tp4_reads_near_side
  intro P D Y phys S g i hamp hpt z₀ hq₀ hstart hf hW atMark hOn hK1 ρ X hρ hid
  exact @tp4_readsNear_side h1 (fun _ => h2) h3 h4 h5 P D Y phys S g i hamp hpt z₀ hq₀ hstart hf hW atMark hOn hK1 ρ X hρ hid

end ProjectiveTwistorEinsteinGerms.Cards
