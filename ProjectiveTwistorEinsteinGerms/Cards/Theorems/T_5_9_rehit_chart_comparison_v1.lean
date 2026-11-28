module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an17_optics_fields_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_swap_ray_defs_v1

/-!
# Block I-C Card C4a2: Single-Chart Rehit Comparison Clause (`T_5_9_rehit_chart_comparison_v1`)

Pure statement card (zero `T_*` / `C_*` imports).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

def T_5_9_rehit_chart_comparison_v1 : Prop :=
  ∀ {P : GenerationPresentation}
    (_hP : IsGenerationPresentation P)
    {N : ℕ}
    {Λ : ℂ}
    {C : GenerationStage N}
    {R : SourceStageReadout}
    {η_5b ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η_ov m ρ ρX ρ_jac ρE δ_sm R_sm ρ_ray : ℝ}
    {g_off : ℂ → MetricField}
    {toNormal : ℂ → MPt → MPt}
    {F : ℂ × Point → Matrix Index Index ℂ}
    {γ : ℂ × (Point × Point × ℂ) → Point}
    {I E4 : ℂ × MPt → MPt}
    {dens : ℂ × MPt → ℂ}
    {M : K5Chart → ℂ × P9Pt → P9Pt}
    {F_0 : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y_base : ℂ → StoredRayTuple ℂ}
    {L : FiniteSourceMetricLift}
    {A : FinitePhysicalRayFlow}
    (_hSel : IsSourceSelectedTractor Λ C R)
    (_hη_5b : 0 < η_5b)
    (_hR_hit : 0 < R_hit)
    (_h3RT : 3 * R_hit ≤ T_hit)
    (_hRρ : R_hit < ρ₀)
    (_hδ : 0 < δ)
    (_hRd : 1 < Rd)
    (_hr : 0 < r)
    (_hrE : r ≤ ρE / 100)
    (_hm : 0 < m)
    (_hδ₁ : 0 < δ₁)
    (_hR₁65 : R₁ ≤ 65 / 64)
    (_hρE : 0 < ρE)
    (_hρ_jacT : ρ_jac ≤ T_hit)
    (_hρX_eq : ρX = 600 * δ₁)
    (_hρX_jac : ρX ≤ ρ_jac)
    (_hδ₁R : δ₁ ≤ R_hit)
    (_h18R : 18 * δ₁ < R_hit / 5)
    (_h600T : 600 * δ₁ < T_hit)
    (_h5076T : 5076 * δ₁ ≤ T_hit)
    (_h5084E : 5084 * δ₁ < ρE)
    (_hcanonδ : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (_hρray : 0 < ρ_ray)
    (_hρray_lt : ρ_ray < min δ₁ (T_hit / 4))
    (_hδsm_lt : δ_sm < min δ (min δ₁ (r / 4)))
    (_hRsm_lt : R_sm < Rd)
    (_hChart : ∀ i, C.chart i ⊆ k5Tube δ_sm R_sm)
    (_hgA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => g_off v.1 v.2 a b)
      (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) ρ₀))
    (_htoNormalA : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2)
      (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρ₀))
    (_hFlat0 : ∀ x ∈ ball (0 : MPt) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x ∧ R.lift.density 0 x = 1)
    (_hF0 : ∀ x ∈ ball (0 : Point) R_hit, F (0, x) = 1)
    (_hγ0 : ∀ x ∈ ball (0 : Point) R_hit, ∀ v ∈ ball (0 : Point) 5, ∀ t ∈ ball (0 : ℂ) T_hit, γ (0, x, v, t) = x + t • v)
    (_hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b)
      (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) R_hit))
    (_hγA : AnalyticOnNhd ℂ γ (ball (0 : ℂ) η_5b ×ˢ flowDom R_hit 5 T_hit))
    (_hHitAt : ∀ ε ∈ ball (0 : ℂ) η_5b,
      IsHitFlowData (g_off ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit ∧
      IsHitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
        (hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart))
    (_hE4A : AnalyticOnNhd ℂ E4 (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (_hdensA : AnalyticOnNhd ℂ dens (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (_hE4Inv : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ y ∈ ball (0 : MPt) ρE,
      I (ε, E4 (ε, y)) = y ∧ E4 (ε, I (ε, y)) = y ∧ ‖E4 (ε, y)‖ ≤ 2 * ‖y‖ ∧ ‖dens (ε, y) ^ 2 - 1‖ < 1 / 2)
    (_hM0 : ∀ i, ∀ z ∈ k5Tube δ Rd, M i (0, z) = generationFlatToPhysical z)
    (_hLraw : L.toRawSourceOpticalLift = R.lift)
    (_hLmet : L.metric = g_off)
    (_hLtn : L.toNormal = toNormal)
    (_hAamb : A.ambientRadius = ρ₀)
    (_hAch : A.chartRadius = R_hit)
    (_hAvel : A.velocityBound = 5)
    (_hAtm : A.timeRadius = T_hit)
    (_hAfr : A.frame = fun ε x => F (ε, x))
    (_hAgeo : A.geodesic = fun ε x v t => γ (ε, x, v, t))
    (_hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0
      (an11Domains δ Rd r rg aff δ₁ R₁ η_ov m)
      (fun _ ε => an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun i _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) i z)⁻¹] *
          F_0 i ((ε, M i (ε, z)), u / an20ChartUnit (Y_base ε) i z) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) i z])
        (fun i j z => if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)) s)
    (_hPhysBounds : ∀ i, ∀ q ∈ ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁,
      ∀ t ∈ ball (0 : ℂ) ρ_jac,
        ‖γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t)‖ < ρ₀ ∧
        ‖γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t)‖ < ρE ∧
        ‖E4 (q.1, γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t))‖ < ρE ∧
        AnalyticAt ℂ (fun s => dens (q.1, E4 (q.1, γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, s)))) t ∧
        ‖dens (q.1, E4 (q.1, γ (q.1, hitBase (P.physicalChart i) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart i) q.2, t))) ^ 2 - 1‖ ≤ 1 / 2)
    (_hThk : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd),
      storedMoser (Y_base ε) i false z = M i (ε, z) ∧
      storedMoser (Y_base ε) i false z ∈ launchPhysicalTube δ₁ R₁ ∧
      Y_base ε (.moserMultiplier i false) z ≠ 0 ∧
      Y_base ε (.moserMultiplier i false) z * Y_base ε (.moserMultiplier i true) z = 1)
    (_hEvEq : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ x,
      storedEval (Y_base ε) true x = I (ε, x) ∧ storedEval (Y_base ε) false x = E4 (ε, x) ∧
      Y_base ε (.density false) x = dens (ε, x) ∧ Y_base ε (.density true) x = (dens (ε, x))⁻¹)
    (_hPtAll : ∀ ε ∈ ball (0 : ℂ) η_5b,
      let D := an11Domains δ Rd r rg aff δ₁ R₁ η_ov m
      let Y := an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun i _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) i z)⁻¹] *
          F_0 i ((ε, M i (ε, z)), u / an20ChartUnit (Y_base ε) i z) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) i z])
        (fun i j z => if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)
      let O₀ := fun i j => hitOverlap (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit (P.physicalChart i) (P.physicalChart j)
      let φ₀ := hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
      let c₀ := hitContactScale (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit P.physicalChart φ₀
      let Q₀ := skyFamily (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
      let normalized : RayTuple K5Chart :=
        (D.chart, launchConjugateOverlap Y D.chart O₀ φ₀, launchConjugateTransition Y φ₀,
          fun _ z' => k5AlphaCLM z', an49NormalizedMultiplier Y φ₀ c₀,
          an49MixSky D.pointRadius (launchPulledSky Y Q₀) (an49PulledSkyRep Y D.chart O₀ φ₀ Q₀),
          fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A ε)) D Y ∧
      IsPushedForwardSkies D Y (generationPhysicalRay P Λ L A ε) normalized)
    (_hFields : ∀ i, ∀ w ∈ k5Tube δ_sm R_sm,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i w ∧
      ‖ft2RayBase i w‖ + (2 * ρ_ray) * ‖ft2RayDir i w‖ < R_hit ∧
      (∀ t ∈ ball (0 : ℂ) ρ_ray,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 i v.2.1 v.2.2 b) (0, w, t)) ∧
        R.lift.rayPoint 0 i w t = ft2RayPoint i w t) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 i v.2) (0, w) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 i v.2 q) (0, w)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 i v.2) (0, w) ∧
      L.physicalHitTime 0 i w = 0 ∧
      L.chartToPhysical 0 i w = generationFlatToPhysical w ∧
      L.affineSlope 0 i w = generationHilbertFrameSign i)
    (_hPush : ∀ i, ∀ z ∈ C.chart i,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain i z ∧
      ‖ft2RayBase i z‖ < r / 4 ∧
      ∀ t ∈ ball (0 : ℂ) ρ_ray,
        let s := fun ε τ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε i z τ
        R.lift.rayPoint 0 i z t = ft2RayPoint i z t ∧
        s 0 t ∈ ball (0 : ℂ) T_hit ∧
        AnalyticAt ℂ (fun v : ℂ × ℂ => s v.1 v.2) (0, t) ∧
        ∀ a : Index,
          jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε i z t) a) =
            jetTrunc N (fun ε => γ (ε, hitBase (P.physicalChart i) (L.chartToPhysical ε i z),
              canonDir (fun x => F (ε, x)) (P.physicalChart i) (L.chartToPhysical ε i z), s ε t) a) ∧
          jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε i z τ)) t a) =
            jetTrunc N (fun ε => deriv (s ε) t *
              deriv (fun u => γ (ε, hitBase (P.physicalChart i) (L.chartToPhysical ε i z),
                canonDir (fun x => F (ε, x)) (P.physicalChart i) (L.chartToPhysical ε i z), u))
                (s ε t) a))
    (i : K5Chart)
    {z : P9Pt}
    (_hz : z ∈ C.chart i),
    let D := an11Domains δ Rd r rg aff δ₁ R₁ η_ov m
    let Y : ℂ → StoredRayTuple ℂ := fun ε => an17Optics (Y_base ε)
      (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
      (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
      (fun l _ z' u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z')⁻¹] *
        F_0 l ((ε, M l (ε, z')), u / an20ChartUnit (Y_base ε) l z') * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z'])
      (fun l k z' => if h : Y_base ε (.multiplier l k false) z' = 0 then 1 else Units.mk0 _ h)
    let O₀ : ℂ → K5Chart → K5Chart → Set P9Pt := fun ε l k =>
      hitOverlap (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit (P.physicalChart l) (P.physicalChart k)
    let φ₀ : ℂ → K5Chart → K5Chart → P9Pt → P9Pt := fun ε =>
      hitTransition (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
    let c₀ : ℂ → K5Chart → K5Chart → P9Pt → ℂ := fun ε =>
      hitContactScale (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit P.physicalChart (φ₀ ε)
    let Q₀ : ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt := fun ε =>
      skyFamily (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) T_hit R_hit P.physicalChart
    let normalized : ℂ → RayTuple K5Chart := fun ε =>
      (D.chart, launchConjugateOverlap (Y ε) D.chart (O₀ ε) (φ₀ ε), launchConjugateTransition (Y ε) (φ₀ ε),
        fun _ z' => k5AlphaCLM z', an49NormalizedMultiplier (Y ε) (φ₀ ε) (c₀ ε),
        an49MixSky D.pointRadius (launchPulledSky (Y ε) (Q₀ ε)) (an49PulledSkyRep (Y ε) D.chart (O₀ ε) (φ₀ ε) (Q₀ ε)),
        fun _ _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0)
    let timeChange := p59RehitTimeChange P (fun ε x => F (ε, x)) (fun ε x v t => γ (ε, x, v, t)) Y L R
    let angle := p59RehitAngle P (fun ε x => F (ε, x)) (fun ε x v t => γ (ε, x, v, t)) L R
    let storedZ := fun ε l z' => storedMoser (Y ε) l true (L.chartToPhysical ε l z')
    let normalizedPoint := fun ε l z' t => storedEval (Y ε) false (L.toNormal ε (L.rayPoint ε l z' t))
    let densityChange := fun ε l z' t => Y ε (.density false) (normalizedPoint ε l z' t) / L.density ε (L.rayPoint ε l z' t)
    let clockUnit := fun ε l z' => p59UnitOrOne (deriv (timeChange ε l z') (L.physicalHitTime ε l z'))
    let rootUnit := fun ε l z' => p59UnitOrOne (densityChange ε l z' (L.physicalHitTime ε l z'))
    let τ := L.physicalHitTime 0 i z
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ 0 ∈ U ∧ τ ∈ U ∧
      jetTrunc N (fun ε => timeChange ε i z (L.physicalHitTime ε i z)) = 0 ∧
      jetTrunc N (fun ε => (clockUnit ε i z : ℂ)) =
        jetTrunc N (fun ε => deriv (timeChange ε i z) (L.physicalHitTime ε i z)) ∧
      jetTrunc N (fun ε => (rootUnit ε i z : ℂ)) =
        jetTrunc N (fun ε => densityChange ε i z (L.physicalHitTime ε i z)) ∧
      ∀ t ∈ U,
        (∀ q : Fin 5, jetTrunc N (fun ε => match normalized ε with
          | (_, _, φ, _, _, Q, _, _, _, _, _) =>
            atlasCoord φ (Q (normalizedPoint ε i z t) i.2 i.1 (angle ε i z t)) i q) =
          jetTrunc N (fun ε => storedZ ε i z q)) ∧
        ∀ v : MPt,
          jetTrunc N (fun ε => metricPair (generationAuxMetric (Y ε) (L.metric ε) (normalizedPoint ε i z t))
            (deriv (normalizedPoint ε i z) t) v) =
          jetTrunc N (fun ε => match normalized ε with
            | (_, _, φ, α, _, Q, _, _, _, _, _) =>
              deriv (timeChange ε i z) t *
                skyKod φ α Q (normalizedPoint ε i z t) v i.2 i.1 (angle ε i z t) i)

end ProjectiveTwistorEinsteinGerms.Cards

end
