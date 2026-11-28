module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_rehit_transport_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an17_optics_fields_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_swap_ray_defs_v1

/-!
# Block I-C Card C4b: Rehit Frame-Change, Source Optical, and Velocity Ratio Factors (`T_5_9_rehit_overlap_factors_v1`)

Pure statement card (zero `T_*` / `C_*` imports).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

def T_5_9_rehit_overlap_factors_v1 : Prop :=
  (∀ {P : GenerationPresentation}
    {N : ℕ}
    {Λ : ℂ}
    {C : GenerationStage N}
    {R : SourceStageReadout}
    {η_5b ρ₀ R_hit T_hit δ Rd r rg aff δ₁ R₁ η_ov m ρ ρX ρ_jac ρE δ_sm R_sm rPt ρ_ray : ℝ}
    {g_off : ℂ → MetricField}
    {toNormal : ℂ → MPt → MPt}
    {F : ℂ × Point → Matrix Index Index ℂ}
    {γ : ℂ × (Point × Point × ℂ) → Point}
    {E4 : ℂ × MPt → MPt}
    {dens : ℂ × MPt → ℂ}
    {M : K5Chart → ℂ × P9Pt → P9Pt}
    {F_0 : K5Chart → (ℂ × P9Pt) × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {Y_base : ℂ → StoredRayTuple ℂ}
    {L : FiniteSourceMetricLift}
    (_hSrc : IsSourceStageReadout C R)
    (_hSel : IsSourceSelectedTractor Λ C R)
    (_hη_5b : 0 < η_5b)
    (_hRρ : R_hit < ρ₀)
    (_hm : 0 < m)
    (_hδ₁ : 0 < δ₁)
    (_hρ_jacT : ρ_jac ≤ T_hit)
    (_hρX_eq : ρX = 600 * δ₁)
    (_hρX_jac : ρX ≤ ρ_jac)
    (_hδ₁R : δ₁ ≤ R_hit)
    (_hrE : r ≤ ρE / 100)
    (_hcanonδ : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c)
    (_hρ₀rPt : ρ₀ ≤ rPt)
    (_hrPtR : rPt ≤ R.pointRadius)
    (_hρray : 0 < ρ_ray)
    (_hδsm_lt : δ_sm < min δ (min δ₁ (r / 4)))
    (_hRsm_lt : R_sm < Rd)
    (_hChart : ∀ l, C.chart l ⊆ k5Tube δ_sm R_sm)
    (_htoNormalA : AnalyticOnNhd ℂ (fun v : ℂ × MPt => toNormal v.1 v.2) (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρ₀))
    (_hFlat0 : ∀ x ∈ ball (0 : MPt) ρ₀, g_off 0 x = FixedTangent.metric ∧ toNormal 0 x = x ∧ R.lift.density 0 x = 1)
    (_hFA : ∀ a b : Index, AnalyticOnNhd ℂ (fun v : ℂ × Point => F v a b) (ball (0 : ℂ) η_5b ×ˢ ball (0 : Point) R_hit))
    (_hγA : AnalyticOnNhd ℂ γ (ball (0 : ℂ) η_5b ×ˢ flowDom R_hit 5 T_hit))
    (_hHitAt : ∀ ε ∈ ball (0 : ℂ) η_5b,
      IsHitFlowData (g_off ε) (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ₀ R_hit 5 T_hit)
    (_hE4A : AnalyticOnNhd ℂ E4 (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (_hdensA : AnalyticOnNhd ℂ dens (ball (0 : ℂ) η_5b ×ˢ ball (0 : MPt) ρE))
    (_hM0 : ∀ l, ∀ z ∈ k5Tube δ Rd, M l (0, z) = generationFlatToPhysical z)
    (_hLraw : L.toRawSourceOpticalLift = R.lift)
    (_hLtn : L.toNormal = toNormal)
    (_hAn : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0
      (an11Domains δ Rd r rg aff δ₁ R₁ η_ov m)
      (fun _ ε => an17Optics (Y_base ε)
        (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
        (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
        (fun l _ z u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l z)⁻¹] *
          F_0 l ((ε, M l (ε, z)), u / an20ChartUnit (Y_base ε) l z) * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l z])
        (fun i j z => if h : Y_base ε (.multiplier i j false) z = 0 then 1 else Units.mk0 _ h)) s)
    (_hPhysBounds : ∀ l, ∀ q ∈ ball (0 : ℂ) η_5b ×ˢ launchPhysicalTube δ₁ R₁,
      ∀ t ∈ ball (0 : ℂ) ρ_jac,
        ‖γ (q.1, hitBase (P.physicalChart l) q.2, canonDir (fun x => F (q.1, x)) (P.physicalChart l) q.2, t)‖ < ρE ∧
        ‖E4 (q.1, γ (q.1, hitBase (P.physicalChart l) q.2, canonDir (fun x => F (q.1, x)) (P.physicalChart l) q.2, t))‖ < ρE ∧
        AnalyticAt ℂ (fun s => dens (q.1, E4 (q.1, γ (q.1, hitBase (P.physicalChart l) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart l) q.2, s)))) t ∧
        ‖dens (q.1, E4 (q.1, γ (q.1, hitBase (P.physicalChart l) q.2,
          canonDir (fun x => F (q.1, x)) (P.physicalChart l) q.2, t))) ^ 2 - 1‖ ≤ 1 / 2)
    (_hThk : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ l, ∀ z ∈ thickening m (k5Tube δ Rd),
      storedMoser (Y_base ε) l false z = M l (ε, z) ∧
      storedMoser (Y_base ε) l false z ∈ launchPhysicalTube δ₁ R₁ ∧
      Y_base ε (.moserMultiplier l false) z ≠ 0 ∧
      Y_base ε (.moserMultiplier l false) z * Y_base ε (.moserMultiplier l true) z = 1)
    (_hEvEq : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ x,
      storedEval (Y_base ε) false x = E4 (ε, x) ∧ Y_base ε (.density false) x = dens (ε, x))
    (_hLeftMoser : ∀ ε ∈ ball (0 : ℂ) η_5b, ∀ l, ∀ y ∈ k5Tube δ Rd,
      storedMoser (Y_base ε) l true (storedMoser (Y_base ε) l false y) = y)
    (_hFields : ∀ l, ∀ y ∈ k5Tube δ_sm R_sm,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain l y ∧
      ‖ft2RayBase l y‖ + (2 * ρ_ray) * ‖ft2RayDir l y‖ < R_hit ∧
      (∀ t ∈ ball (0 : ℂ) ρ_ray,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 l v.2.1 v.2.2 b) (0, y, t)) ∧
        R.lift.rayPoint 0 l y t = ft2RayPoint l y t ∧
        ∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.fundamental v.1 l v.2.2 v.2.1 a' b') (0, y, t)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.physicalHitTime v.1 l v.2) (0, y) ∧
      (∀ q : Fin 5, AnalyticAt ℂ (fun v : ℂ × P9Pt => L.chartToPhysical v.1 l v.2 q) (0, y)) ∧
      AnalyticAt ℂ (fun v : ℂ × P9Pt => L.affineSlope v.1 l v.2) (0, y) ∧
      L.physicalHitTime 0 l y = 0 ∧
      L.chartToPhysical 0 l y = generationFlatToPhysical y ∧
      L.affineSlope 0 l y = generationHilbertFrameSign l)
    (_hPush : ∀ l, ∀ y ∈ C.chart l,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain l y ∧
      ‖ft2RayBase l y‖ < r / 4 ∧
      ∀ t ∈ ball (0 : ℂ) ρ_ray,
        let s := fun ε τ => p59PhysicalAffineParam R L.affineSlope L.physicalHitTime ε l y τ
        ∀ a : Index,
          jetTrunc N (fun ε => toNormal ε (R.lift.rayPoint ε l y t) a) =
            jetTrunc N (fun ε => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l y),
              canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l y), s ε t) a) ∧
          jetTrunc N (fun ε => deriv (fun τ => toNormal ε (R.lift.rayPoint ε l y τ)) t a) =
            jetTrunc N (fun ε => deriv (s ε) t *
              deriv (fun u => γ (ε, hitBase (P.physicalChart l) (L.chartToPhysical ε l y),
                canonDir (fun x => F (ε, x)) (P.physicalChart l) (L.chartToPhysical ε l y), u)) (s ε t) a))
    (l : K5Chart)
    {w : ℂ → P9Pt}
    (_hw_an : ∀ q, AnalyticAt ℂ (fun ε => w ε q) 0)
    (_hw_nhds : C.chart l ∈ 𝓝 (w 0)),
    let Y : ℂ → StoredRayTuple ℂ := fun ε => an17Optics (Y_base ε)
      (an20Ray P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) (Y_base ε) ρX)
      (an49HypHitTime P.physicalChart (fun x => F (ε, x)) (fun x v t => γ (ε, x, v, t)) ρ (Y_base ε))
      (fun l' _ z' u => !![(1 : ℂ), 0; 0, (an20ChartUnit (Y_base ε) l' z')⁻¹] *
        F_0 l' ((ε, M l' (ε, z')), u / an20ChartUnit (Y_base ε) l' z') * !![(1 : ℂ), 0; 0, an20ChartUnit (Y_base ε) l' z'])
      (fun i j z' => if h : Y_base ε (.multiplier i j false) z' = 0 then 1 else Units.mk0 _ h)
    let timeChange := p59RehitTimeChange P (fun ε x => F (ε, x)) (fun ε x v t => γ (ε, x, v, t)) Y L R
    let storedZ := fun ε l' z' => storedMoser (Y ε) l' true (L.chartToPhysical ε l' z')
    let normalizedPoint := fun ε l' z' t => storedEval (Y ε) false (L.toNormal ε (L.rayPoint ε l' z' t))
    let densityChange := fun ε l' z' t => Y ε (.density false) (normalizedPoint ε l' z' t) / L.density ε (L.rayPoint ε l' z' t)
    let clockUnit := fun ε l' z' => p59UnitOrOne (deriv (timeChange ε l' z') (L.physicalHitTime ε l' z'))
    let rootUnit := fun ε l' z' => p59UnitOrOne (densityChange ε l' z' (L.physicalHitTime ε l' z'))
    let frameChange := fun ε l' z' =>
      let t := L.physicalHitTime ε l' z'
      opticalJetChange (clockUnit ε l' z') (rootUnit ε l' z') (deriv (densityChange ε l' z') t) * L.fundamental ε l' t z'
    let s1 : JetAlgebra N := jetTrunc N (fun ε => sourceRayDensity R.lift ε l (w ε) 0)
    let s1i : JetAlgebra N := jetTrunc N (fun ε => (sourceRayDensity R.lift ε l (w ε) 0)⁻¹)
    let ds1 : JetAlgebra N := jetTrunc N (fun ε => deriv (sourceRayDensity R.lift ε l (w ε)) 0)
    let s2 : JetAlgebra N := jetTrunc N (fun ε => Y ε (.cauchy l 0) (storedZ ε l (w ε)))
    let s2i : JetAlgebra N := jetTrunc N (fun ε => (Y ε (.cauchy l 0) (storedZ ε l (w ε)))⁻¹)
    let ds2 : JetAlgebra N := jetTrunc N (fun ε => Y ε (.cauchy l 1) (storedZ ε l (w ε)))
    let α_star : JetAlgebra N := jetTrunc N (fun ε => sourceReadoutAffineOffset R ε l (w ε) (L.physicalHitTime ε l (w ε)))
    let C_l : JetAlgebra N := jetTrunc N (fun ε => an20ChartUnit (Y ε) l (storedZ ε l (w ε)) * L.affineSlope ε l (w ε))
    let C_li : JetAlgebra N := jetTrunc N (fun ε => (an20ChartUnit (Y ε) l (storedZ ε l (w ε)) * L.affineSlope ε l (w ε))⁻¹)
    (∀ a b : Fin 2, AnalyticAt ℂ (fun ε => frameChange ε l (w ε) a b) 0) ∧
    (frameChange 0 l (w 0)).det ≠ 0 ∧
    s1 * s1i = 1 ∧ s2 * s2i = 1 ∧ C_l * C_li = 1 ∧
    Matrix.of (fun a b : Fin 2 => jetTrunc N (fun ε => frameChange ε l (w ε) a b)) =
      !![s2, 0; ds2, s2i] * !![1, α_star; 0, C_li] * !![s1i, 0; -ds1, s1]) ∧
  (∀ {N : ℕ}
    {Λ : ℂ}
    {C : GenerationStage N}
    {R : SourceStageReadout}
    {ρ₀ R_hit δ_sm R_sm rPt ρ_ray : ℝ}
    (_hSrc : IsSourceStageReadout C R)
    (_hAnSrc : IsAnalyticSourceReadout C R)
    (_hRawOpt : IsRawFiniteOpticalReadout C R.pointRadius R.directionRadius R.lift R.rayDomain)
    (_hStrict : IsStrictSourceContactMultiplierV2 C R)
    (_hSel : IsSourceSelectedTractor Λ C R)
    (_hRρ : R_hit < ρ₀)
    (_hρ₀rPt : ρ₀ ≤ rPt)
    (_hrPtR : rPt ≤ R.pointRadius)
    (_hρray : 0 < ρ_ray)
    (_hChart : ∀ l, C.chart l ⊆ k5Tube δ_sm R_sm)
    (_hFlat0 : ∀ x ∈ ball (0 : MPt) ρ₀, R.lift.density 0 x = 1)
    (_hFields : ∀ l, ∀ y ∈ k5Tube δ_sm R_sm,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain l y ∧
      ‖ft2RayBase l y‖ + (2 * ρ_ray) * ‖ft2RayDir l y‖ < R_hit ∧
      ∀ t ∈ ball (0 : ℂ) ρ_ray,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 l v.2.1 v.2.2 b) (0, y, t)) ∧
        R.lift.rayPoint 0 l y t = ft2RayPoint l y t ∧
        ∀ a' b' : Fin 2, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.fundamental v.1 l v.2.2 v.2.1 a' b') (0, y, t))
    (_hOvData : ∀ i j, ∀ z ∈ C.overlap i j,
      R.lift.hitTime 0 i j z = ft2HitTime i j z ∧ ‖ft2HitTime i j z‖ < ρ_ray ∧ k5Transition i j z ∈ k5Tube δ_sm R_sm)
    {i j : K5Chart}
    {z : P9Pt}
    (_hz : z ∈ C.overlap i j)
    (_hC_chart_i : z ∈ C.chart i),
    let w_j : ℂ → P9Pt := fun ε => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z
    let c_src : ℂ → ℂ := fun ε => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z
    let s1i : JetAlgebra N := jetTrunc N (fun ε => sourceRayDensity R.lift ε i z 0)
    let s1ii : JetAlgebra N := jetTrunc N (fun ε => (sourceRayDensity R.lift ε i z 0)⁻¹)
    let ds1i : JetAlgebra N := jetTrunc N (fun ε => deriv (sourceRayDensity R.lift ε i z) 0)
    let s1j : JetAlgebra N := jetTrunc N (fun ε => sourceRayDensity R.lift ε j (w_j ε) 0)
    let s1ji : JetAlgebra N := jetTrunc N (fun ε => (sourceRayDensity R.lift ε j (w_j ε) 0)⁻¹)
    let ds1j : JetAlgebra N := jetTrunc N (fun ε => deriv (sourceRayDensity R.lift ε j (w_j ε)) 0)
    let α_τ : JetAlgebra N := jetTrunc N (fun ε => sourceReadoutAffineOffset R ε i z (R.lift.hitTime ε i j z))
    (∀ a b : Fin 2, AnalyticAt ℂ (fun ε => finiteSourceOpticalMatrix R.lift ε i j z a b) 0) ∧
    Matrix.of (fun a b : Fin 2 => jetTrunc N (fun ε => finiteSourceOpticalMatrix R.lift ε i j z a b)) =
      !![s1j, 0; ds1j, s1ji] * !![1, α_τ; 0, jetTrunc N c_src] * !![s1ii, 0; -ds1i, s1i]) ∧
  (∀ {N : ℕ}
    {Λ : ℂ}
    {C : GenerationStage N}
    {R : SourceStageReadout}
    {ρ₀ R_hit δ_sm R_sm rPt ρ_ray : ℝ}
    (_hC : IsFiniteContactStage C)
    (_hSrc : IsSourceStageReadout C R)
    (_hAnSrc : IsAnalyticSourceReadout C R)
    (_hRawOpt : IsRawFiniteOpticalReadout C R.pointRadius R.directionRadius R.lift R.rayDomain)
    (_hStrict : IsStrictSourceContactMultiplierV2 C R)
    (_hSel : IsSourceSelectedTractor Λ C R)
    (_hRρ : R_hit < ρ₀)
    (_hρ₀rPt : ρ₀ ≤ rPt)
    (_hrPtR : rPt ≤ R.pointRadius)
    (_hρray : 0 < ρ_ray)
    (_hRsm_dir : R_sm ≤ R.directionRadius)
    (_hChart : ∀ l, C.chart l ⊆ k5Tube δ_sm R_sm)
    (_hFields : ∀ l, ∀ y ∈ k5Tube δ_sm R_sm,
      ball (0 : ℂ) ρ_ray ⊆ R.rayDomain l y ∧
      ‖ft2RayBase l y‖ + (2 * ρ_ray) * ‖ft2RayDir l y‖ < R_hit ∧
      ∀ t ∈ ball (0 : ℂ) ρ_ray,
        (∀ b : Index, AnalyticAt ℂ (fun v : ℂ × P9Pt × ℂ => R.lift.rayPoint v.1 l v.2.1 v.2.2 b) (0, y, t)) ∧
        R.lift.rayPoint 0 l y t = ft2RayPoint l y t)
    (_hOvData : ∀ i j, ∀ z ∈ C.overlap i j,
      R.lift.hitTime 0 i j z = ft2HitTime i j z ∧ ‖ft2HitTime i j z‖ < ρ_ray ∧ k5Transition i j z ∈ k5Tube δ_sm R_sm)
    {i j : K5Chart}
    {z : P9Pt}
    (_hz : z ∈ C.overlap i j),
    let w_j : ℂ → P9Pt := fun ε => match R.lift.raw ε with | (_, _, φ, _, _, _, _, _, _, _, _) => φ i j z
    let c_src : ℂ → ℂ := fun ε => match R.lift.raw ε with | (_, _, _, _, c, _, _, _, _, _, _) => c i j z
    ∀ a : Index,
      jetTrunc N (fun ε => deriv (R.lift.rayPoint ε j (w_j ε)) 0 a) =
        jetTrunc N (fun ε => c_src ε * deriv (R.lift.rayPoint ε i z) (R.lift.hitTime ε i j z) a))

end ProjectiveTwistorEinsteinGerms.Cards

end
