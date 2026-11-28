module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_optics_ray_eq_on_stored_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to4_ray_eq_on_ball_of_flow_type0
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to5_sky_kod_eq_graph_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to5_velocity_eq_field
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to6_exists_preimage_near_type0
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to7_launch_label_local_inverse_param
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr3_p1p1_same_conv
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

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology NNReal

private theorem tr3AtlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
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

private theorem tr3AtlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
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

/-- The graph clause of the normalization: the normalized sky at the launch label is the stored
graph point. -/
private theorem tr3GraphClause {P : GenerationPresentation} {D : GenerationDomains}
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

/-- At the start: a witness label whose sky point is the stored graph point is the launch label
in `ℙ¹ × ℙ¹` (label injectivity). -/
private theorem tr3LabelAt {P : GenerationPresentation} {D : GenerationDomains}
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
  have hgr := tr3GraphClause hN i hx₁ hq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := phys
  obtain ⟨_, O, φ, _, _, Q, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, -, hAtlas, -⟩ := hG
  intro hinj A B w₁ hin hco
  have hgr' : AtlasSame O φ (Q x₁ i.2 i.1 (generationLaunchLabel Y i x₁ q))
      (i, k5Jet1 (fun q' => Y (.graph i) (x₁, q')) q) := hgr
  have hone : AtlasSame O φ (Q x₁ A B w₁) (i, k5Jet1 (fun q' => Y (.graph i) (x₁, q')) q) :=
    ⟨hin, hco.trans hOn⟩
  exact hinj _ _ _ _ _ _ (tr3AtlasSame_trans hAtlas hone (tr3AtlasSame_symm hAtlas hgr'))

/-- At a point `x₁` of an optics ray whose witness label is carried, in the chart `(i.2, i.1)`,
to a launch label `ℓ_i(x₁, q')`: the velocity is the stored ray field at the angle of `z`. -/
private theorem tr3VelocityAt (to5_skyKod_eq_graph_fderiv : T_6_3_to5_sky_kod_eq_graph_fderiv) (to5_velocity_eq_field : T_6_3_to5_velocity_eq_field) {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {phys S : RayTuple K5Chart} {g : MetricField}
    (hN : IsLaunchChartNormalization P D Y phys S) (hG : IsStoredRayGeometry D Y S)
    (hAux : IsPrescribedAuxiliaryMetric D Y g) (i : K5Chart) {z : P9Pt} {x₁ : MPt}
    (hx₁ : x₁ ∈ Metric.ball (0 : MPt) D.pointRadius) {q : K5Dir}
    (hq : ‖q‖ < D.directionRadius) (hqz : launchRayAngle z = q)
    {ψ : MPt → K5Dir} (hψd : DifferentiableAt ℂ ψ x₁) (hψ0 : ψ x₁ = q)
    (hinv : ∀ᶠ x in 𝓝 x₁, generationLaunchLabel Y i x (ψ x) = generationLaunchLabel Y i x₁ q)
    (hf : AnalyticAt ℂ (fun y : MPt × K5Dir => Y (.graph i) y) (x₁, q))
    {q' : K5Dir} (hq' : ‖q'‖ < D.directionRadius) :
    match S with
    | (_, O, φ, α, _, Q, _, _, _, _, _) =>
      (∀ᶠ x in 𝓝 x₁, IsSkyChartCompatible O φ (Q x) ∧
        ∀ a b u a' b' u', AtlasSame O φ (Q x a b u) (Q x a' b' u') →
          P1P1Same a b u a' b' u') →
      ∀ (A B : Bool) (w₁ lab : ℂ × ℂ), AtlasInChart O (Q x₁ A B w₁) i →
        atlasCoord φ (Q x₁ A B w₁) i = z → P1P1Same A B w₁ i.2 i.1 lab →
        generationLaunchLabel Y i x₁ q' = lab → ∀ v' : MPt,
        (∀ k : Index, metricPair (generationAuxMetric Y g x₁) v' (Pi.single k 1) =
          skyKod φ α Q x₁ (Pi.single k 1) A B w₁ i) →
        v' = launchRayField Y g i q x₁ := by
  have hKod := to5_skyKod_eq_graph_fderiv hN hG i hx₁ hψd hψ0 hq hinv hf
  have hgr := tr3GraphClause hN i hx₁ hq'
  have hdet : (generationAuxMetric Y g x₁).det ≠ 0 := (hAux x₁ hx₁).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := phys
  obtain ⟨_, O, φ, α, _, Q, _, _, _, _, _⟩ := S
  obtain ⟨-, -, -, -, -, -, -, hAtlas, -⟩ := hG
  intro hK1 A B w₁ lab hin hco hP hlab v' hv'
  have hgr' : AtlasSame O φ (Q x₁ i.2 i.1 lab)
      (i, k5Jet1 (fun q'' => Y (.graph i) (x₁, q'')) q') := by
    rw [← hlab]
    exact hgr
  have h1 : AtlasSame O φ (Q x₁ A B w₁) (i, k5Jet1 (fun q'' => Y (.graph i) (x₁, q'')) q') :=
    tr3AtlasSame_trans hAtlas ((hK1.self_of_nhds).1 A B w₁ i.2 i.1 lab hP) hgr'
  have hz : z = k5Jet1 (fun q'' => Y (.graph i) (x₁, q'')) q' := hco.symm.trans h1.2
  have ha2 : z 2 = q' 0 := (congrFun hz 2).trans rfl
  have ha4 : z 4 = q' 1 := (congrFun hz 4).trans rfl
  have hqq : q = q' := by
    rw [← hqz]
    funext k
    fin_cases k
    · exact ha2
    · exact ha4
  have hcoord : atlasCoord φ (Q x₁ A B w₁) i =
      k5Jet1 (fun q'' => Y (.graph i) (x₁, q'')) q := by
    rw [hco, hz, hqq]
  have hK := hKod (hK1.mono fun _ h => h.1) (hK1.self_of_nhds).2 A B w₁ hin hcoord
  unfold launchRayField
  exact to5_velocity_eq_field hdet fun k => (hv' k).trans (hK (Pi.single k 1))

/-- `idF`/`idB`: every optics ray agrees with every stored ray on `U ∩ ball 0 ρ`, for `(ε, z)`
near `(0, z₀)` (abstract form over an amplitude family; the hypotheses are those of
`to7_launchCauchySlope_uniform` and the joint analyticity `hV` of the stored ray field). -/
private theorem tr3_opticsRay_eqOn_storedRay (to4_ray_eqOn_ball_of_flow : T_6_3_to4_ray_eq_on_ball_of_flow_type0) (to5_skyKod_eq_graph_fderiv : T_6_3_to5_sky_kod_eq_graph_fderiv) (to5_velocity_eq_field : T_6_3_to5_velocity_eq_field) (to6_exists_preimage_near : T_6_3_to6_exists_preimage_near_type0) (to7_launchLabelLocalInverse_param : T_6_3_to7_launch_label_local_inverse_param) (tr3_p1p1Same_conv : T_6_3_tr3_p1p1_same_conv) {P : GenerationPresentation} {D : GenerationDomains}
    {Y : ℂ → StoredRayTuple ℂ} {phys S : ℂ → RayTuple K5Chart} {g : ℂ → MetricField}
    (i : K5Chart)
    (hamp : ∀ᶠ ε in 𝓝 (0 : ℂ), IsLaunchChartNormalization P D (Y ε) (phys ε) (S ε) ∧
      IsStoredRayGeometry D (Y ε) (S ε) ∧ IsPrescribedAuxiliaryMetric D (Y ε) (g ε))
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
    (hV : AnalyticAt ℂ
      (fun p : (ℂ × K5Dir) × MPt => launchRayField (Y p.1.1) (g p.1.1) i p.1.2 p.2)
      (((0 : ℂ), launchRayAngle z₀), (0 : MPt)))
    {ρ : ℝ} {X : ℂ → P9Pt → ℂ → MPt} (hρ : 0 < ρ)
    (hX : ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀),
      IsLaunchStoredRay P (Y y.1) (g y.1) i y.2 ρ (X y.1 y.2)) :
    ∀ᶠ y : ℂ × P9Pt in 𝓝 ((0 : ℂ), z₀), ∀ (x : ℂ → MPt) (U : Set ℂ),
      IsLaunchOpticsRay P (Y y.1) (S y.1) (g y.1) i y.2 x U →
        Set.EqOn x (X y.1 y.2) (U ∩ Metric.ball (0 : ℂ) ρ) := by
  -- tendsto facts at `(0, z₀)`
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
  -- the launch label as a function of `((ε, x), q)` and its local surjectivity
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
  have hE1 := to7_launchLabelLocalInverse_param i hq₀ hW atMark
  have hm2 : Tendsto (fun y : (ℂ × MPt) × K5Dir => (y.1.1, (y.1.2, y.2)))
      (𝓝 (((0 : ℂ), (0 : MPt)), launchRayAngle z₀))
      (𝓝 ((0 : ℂ), ((0 : MPt), launchRayAngle z₀))) :=
    (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)).tendsto _
  have hE2 := hm2.eventually hf.eventually_analyticAt
  have hm3 : Tendsto (fun y : (ℂ × MPt) × K5Dir => ((y.1.1, y.2), y.1.2))
      (𝓝 (((0 : ℂ), (0 : MPt)), launchRayAngle z₀))
      (𝓝 (((0 : ℂ), launchRayAngle z₀), (0 : MPt))) :=
    ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd).tendsto _
  have hE3 := hm3.eventually hV.eventually_analyticAt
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
  have hE6 := hm4.eventually hK1.eventually_nhds
  have hGood := hE1.and (hE2.and (hE3.and (hE4.and (hE5.and hE6))))
  have hGv := hpxq'.eventually hGood.eventually_nhds
  filter_upwards [hfst.eventually hamp, hGv, hSv, hOn, hX] with v hA hGd hSurj hOnv hXv
  intro x U hopt
  obtain ⟨hN, hG, hAux⟩ := hA
  obtain ⟨-, -, hVa0, hx0b, hq, hK10⟩ := hGd.self_of_nhds
  have hslice0 : Tendsto (fun x' : MPt => (v.1, x')) (𝓝 (launchRayStart P (Y v.1) i v.2))
      (𝓝 (v.1, launchRayStart P (Y v.1) i v.2)) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have hK1x0 : ∀ᶠ x' in 𝓝 (launchRayStart P (Y v.1) i v.2), match S v.1 with
      | (_, O, φ, _, _, Q, _, _, _, _, _) =>
        IsSkyChartCompatible O φ (Q x') ∧
          ∀ a b u a' b' u', AtlasSame O φ (Q x' a b u) (Q x' a' b' u') →
            P1P1Same a b u a' b' u' := hslice0.eventually hK10
  have hx0ball : launchRayStart P (Y v.1) i v.2 ∈ Metric.ball (0 : MPt) D.pointRadius :=
    mem_ball_zero_iff.2 hx0b
  -- the stored field is Lipschitz near the start
  have hVs : AnalyticAt ℂ (fun x' : MPt => launchRayField (Y v.1) (g v.1) i (launchRayAngle v.2) x')
      (launchRayStart P (Y v.1) i v.2) :=
    AnalyticAt.comp
      (g := fun p : (ℂ × K5Dir) × MPt => launchRayField (Y p.1.1) (g p.1.1) i p.1.2 p.2)
      (f := fun x' : MPt => ((v.1, launchRayAngle v.2), x')) hVa0
      (analyticAt_const.prod analyticAt_id)
  obtain ⟨K, s, hs, hLip⟩ := hVs.hasStrictFDerivAt.exists_lipschitzOnWith
  -- unpack the optics ray
  rcases hS : S v.1 with ⟨U', O, φ, α, c, Q, G1, G2, G3, G4, G5⟩
  rw [hS] at hN hG hopt hK1x0
  have hLabel0 := tr3LabelAt (q := launchRayAngle v.2) hN hG i hx0ball hq hOnv
  obtain ⟨A, B, w, e₁, f₁, G, htsg, h0U, hconv, hx0, hode⟩ := hopt
  obtain ⟨-, -, hUo, hxd, hwd, -, htraj⟩ := htsg
  obtain ⟨hin0, hco0, -⟩ := htraj 0 h0U
  rw [hx0] at hin0 hco0
  have hP0 := hLabel0 (hK1x0.self_of_nhds).2 A B (w 0) hin0 hco0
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
  -- the ray equation near `0`
  have hderiv : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ U →
      HasDerivAt x (launchRayField (Y v.1) (g v.1) i (launchRayAngle v.2) (x t)) t := by
    filter_upwards [hGt, hSt, hPt] with t hGt' hSt' hPt' htU
    obtain ⟨hK2, hfa, -, hxb, -, hK1n⟩ := hGt'
    obtain ⟨ψ, hψ0, hψd, hinv⟩ := hK2
    obtain ⟨q', hq'b, hq'eq⟩ := hSt'
    have hslice : Tendsto (fun x' : MPt => (v.1, x')) (𝓝 (x t)) (𝓝 (v.1, x t)) :=
      (continuous_const.prodMk continuous_id).tendsto _
    have hK1x : ∀ᶠ x' in 𝓝 (x t), match S v.1 with
        | (_, O, φ, _, _, Q, _, _, _, _, _) =>
          IsSkyChartCompatible O φ (Q x') ∧
            ∀ a b u a' b' u', AtlasSame O φ (Q x' a b u) (Q x' a' b' u') →
              P1P1Same a b u a' b' u' := hslice.eventually hK1n
    rw [hS] at hK1x
    have hfa' : AnalyticAt ℂ (fun y : MPt × K5Dir => Y v.1 (.graph i) y)
        (x t, launchRayAngle v.2) :=
      AnalyticAt.comp (g := fun w' : ℂ × (MPt × K5Dir) => Y w'.1 (.graph i) w'.2)
        (f := fun y : MPt × K5Dir => (v.1, y)) hfa (analyticAt_const.prod analyticAt_id)
    obtain ⟨hin, hco, -⟩ := htraj t htU
    have hvel0 := tr3VelocityAt to5_skyKod_eq_graph_fderiv to5_velocity_eq_field (z := v.2) (x₁ := x t) (q := launchRayAngle v.2) hN hG hAux i
      (mem_ball_zero_iff.2 hxb) hq rfl hψd hψ0 hinv hfa' (hballq q' hq'b)
    have hvel := hvel0 hK1x A B (w t) (tr3Conv A B i.2 i.1 (w t)) hin hco hPt' hq'eq
      (deriv x t) fun k => hode t htU (Pi.single k 1)
    have hd := (hxd.differentiableAt (hUo.mem_nhds htU)).hasDerivAt
    rwa [hvel] at hd
  -- local uniqueness near `0`
  obtain ⟨hX0, hXd⟩ := hXv
  have hXc : ContinuousAt (X v.1 v.2) 0 := (hXd 0 (Metric.mem_ball_self hρ)).continuousAt
  have hsx : s ∈ 𝓝 (x 0) := by
    rw [hx0]
    exact hs
  have hsX : s ∈ 𝓝 (X v.1 v.2 0) := by
    rw [hX0]
    exact hs
  have hT : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ U ∧ t ∈ Metric.ball (0 : ℂ) ρ ∧ x t ∈ s ∧
      X v.1 v.2 t ∈ s ∧
      HasDerivAt x (launchRayField (Y v.1) (g v.1) i (launchRayAngle v.2) (x t)) t := by
    filter_upwards [hUo.mem_nhds h0U, Metric.ball_mem_nhds (0 : ℂ) hρ,
      hxc.preimage_mem_nhds hsx, hXc.preimage_mem_nhds hsX, hderiv] with t h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5 h1⟩
  obtain ⟨η, hη, hηT⟩ := Metric.eventually_nhds_iff_ball.1 hT
  have heq : Set.EqOn x (X v.1 v.2) (Metric.ball (0 : ℂ) η) :=
    to4_ray_eqOn_ball_of_flow hLip (fun t ht => ⟨(hηT t ht).2.2.1, (hηT t ht).2.2.2.2⟩)
      (fun t ht => ⟨(hηT t ht).2.2.2.1, hXd t (hηT t ht).2.1⟩) (hx0.trans hX0.symm)
  -- the identity theorem on the convex set `U ∩ ball 0 ρ`
  have hopen : IsOpen (U ∩ Metric.ball (0 : ℂ) ρ) := hUo.inter Metric.isOpen_ball
  have hxan : AnalyticOnNhd ℂ x (U ∩ Metric.ball (0 : ℂ) ρ) :=
    (hxd.mono Set.inter_subset_left).analyticOnNhd hopen
  have hXdo : DifferentiableOn ℂ (X v.1 v.2) (U ∩ Metric.ball (0 : ℂ) ρ) :=
    fun t ht => (hXd t ht.2).differentiableAt.differentiableWithinAt
  exact hxan.eqOn_of_preconnected_of_eventuallyEq (hXdo.analyticOnNhd hopen)
    (hconv.inter (convex_ball (0 : ℂ) ρ)).isPreconnected ⟨h0U, Metric.mem_ball_self hρ⟩
    (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℂ) hη) heq)

/-- The card `T_6_3_tr3_optics_ray_eq_on_stored_ray`. -/
theorem S_6_3_tr3_optics_ray_eq_on_stored_ray_v1
    (h1 : T_6_3_to4_ray_eq_on_ball_of_flow_type0)
    (h2 : T_6_3_to5_sky_kod_eq_graph_fderiv)
    (h3 : T_6_3_to5_velocity_eq_field)
    (h4 : T_6_3_to6_exists_preimage_near_type0)
    (h5 : T_6_3_to7_launch_label_local_inverse_param)
    (h6 : T_6_3_tr3_p1p1_same_conv) :
    T_6_3_tr3_optics_ray_eq_on_stored_ray := by
  unfold T_6_3_tr3_optics_ray_eq_on_stored_ray
  intro P D Y phys S g i hamp hpt z₀ hq₀ hstart hf hW atMark hOn hK1 hV ρ X hρ hX
  exact @tr3_opticsRay_eqOn_storedRay h1 h2 h3 h4 h5 h6 P D Y phys S g i hamp hpt z₀ hq₀ hstart hf hW atMark hOn hK1 hV ρ X hρ hX

end ProjectiveTwistorEinsteinGerms.Cards
