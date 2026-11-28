module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to5_sky_kod_eq_graph_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to5_k5_alpha_fderiv_jet1_comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

private theorem to5AtlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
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

private theorem to5AtlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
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

/-- 筋 (b)–(d): the Kodaira map of the normalized sky at a sky point lying in chart `i` on the
stored graph `j¹f_{i,x₀}(q)` is the `x`-derivative of the stored graph at the angle `q`. -/
private theorem to5_skyKod_eq_graph_fderiv (to5_k5Alpha_fderiv_jet1_comp : T_6_3_to5_k5_alpha_fderiv_jet1_comp) {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {phys S : RayTuple K5Chart}
    (hN : IsLaunchChartNormalization P D Y phys S) (hG : IsStoredRayGeometry D Y S)
    (i : K5Chart) {x₀ : MPt} (hx₀ : x₀ ∈ Metric.ball (0 : MPt) D.pointRadius)
    {ψ : MPt → K5Dir} {q : K5Dir} (hψ : DifferentiableAt ℂ ψ x₀) (hψ0 : ψ x₀ = q)
    (hq : ‖q‖ < D.directionRadius)
    (hinv : ∀ᶠ x in 𝓝 x₀, generationLaunchLabel Y i x (ψ x) = generationLaunchLabel Y i x₀ q)
    (hf : AnalyticAt ℂ (fun y : MPt × K5Dir => Y (.graph i) y) (x₀, q)) :
    match S with
    | (_, O, φ, α, _, Q, _, _, _, _, _) =>
      (∀ᶠ x in 𝓝 x₀, IsSkyChartCompatible O φ (Q x)) →
      (∀ a b u a' b' u', AtlasSame O φ (Q x₀ a b u) (Q x₀ a' b' u') →
        P1P1Same a b u a' b' u') →
      ∀ (A B : Bool) (w₀ : ℂ × ℂ), AtlasInChart O (Q x₀ A B w₀) i →
        atlasCoord φ (Q x₀ A B w₀) i = k5Jet1 (fun q' => Y (.graph i) (x₀, q')) q →
        ∀ u : MPt, skyKod φ α Q x₀ u A B w₀ i = fderiv ℂ (fun y : MPt => Y (.graph i) (y, q)) x₀ u := by
  subst hψ0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _⟩ := phys
  obtain ⟨U, O, φ, α, _, Q, _, _, _, _, _⟩ := S
  obtain ⟨hα, -, hball⟩ := hN
  obtain ⟨-, -, -, -, -, -, -, hAtlas, -⟩ := hG
  intro hcomp hinj A B w₀ hin hzc u
  have hψc : ∀ᶠ x in 𝓝 x₀, ‖ψ x‖ < D.directionRadius :=
    hψ.continuousAt.norm.tendsto.eventually (gt_mem_nhds hq)
  have hgraph : ∀ᶠ x in 𝓝 x₀, AtlasSame O φ (Q x i.2 i.1 (generationLaunchLabel Y i x₀ (ψ x₀)))
      (i, k5Jet1 (fun q' => Y (.graph i) (x, q')) (ψ x)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx₀, hψc, hinv] with x hxb hxq hxl
    obtain ⟨-, hsame, -, -, -, -, hmodel⟩ := (hball x hxb).2.2.2.2 i (ψ x) hxq
    rw [← hxl]
    exact ⟨hsame.1, hsame.2.trans hmodel⟩
  have hsame0 : AtlasSame O φ (Q x₀ A B w₀) (Q x₀ i.2 i.1 (generationLaunchLabel Y i x₀ (ψ x₀))) :=
    to5AtlasSame_trans hAtlas
      (show AtlasSame O φ (Q x₀ A B w₀) (i, k5Jet1 (fun q' => Y (.graph i) (x₀, q')) (ψ x₀)) from
        ⟨hin, hzc⟩)
      (to5AtlasSame_symm hAtlas hgraph.self_of_nhds)
  have hlab := hinj _ _ _ _ _ _ hsame0
  have hcoordEv : (fun x => atlasCoord φ (Q x A B w₀) i) =ᶠ[𝓝 x₀]
      fun x => k5Jet1 (fun q' => Y (.graph i) (x, q')) (ψ x) := by
    filter_upwards [hcomp, hgraph] with x hxc hxg
    exact (to5AtlasSame_trans hAtlas (hxc _ _ _ _ _ _ hlab) hxg).2
  have hmem : atlasCoord φ (Q x₀ A B w₀) i ∈ U i := by
    obtain ⟨-, hOU, -, -, hmaps, -, -, -⟩ := id hAtlas
    exact (hOU i _).2 (hmaps _ _ hin)
  unfold skyKod
  rw [hα i _ hmem, hcoordEv.fderiv_eq, hzc]
  exact to5_k5Alpha_fderiv_jet1_comp hf hψ u

/-- The card `T_6_3_to5_sky_kod_eq_graph_fderiv`. -/
theorem S_6_3_to5_sky_kod_eq_graph_fderiv_v1
    (h1 : T_6_3_to5_k5_alpha_fderiv_jet1_comp) :
    T_6_3_to5_sky_kod_eq_graph_fderiv := by
  unfold T_6_3_to5_sky_kod_eq_graph_fderiv
  intro P D Y phys S hN hG i x₀ hx₀ ψ q hψ hψ0 hq hinv hf
  exact @to5_skyKod_eq_graph_fderiv h1 P D Y phys S hN hG i x₀ hx₀ ψ q hψ hψ0 hq hinv hf

end ProjectiveTwistorEinsteinGerms.Cards
