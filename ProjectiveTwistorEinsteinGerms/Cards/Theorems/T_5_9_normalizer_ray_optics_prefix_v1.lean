module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1

/-!
# Proposition 5.9 Block I-D Helper Card D4c: Ray, Cauchy, Hit-Time, Optical, and Affine Prefix Propagation

Pure statement card (zero `T_*` / `C_*` imports) propagating the order-`(N, D)` spatial/normal jet
agreements of `L.metric` and the D4b components (`.moser _ false`, `.contact`, `.graph`,
`.graphDirectionInverse`, `.evaluation`, `.density`) through the remaining 5 `StoredRayComponent`
families of `IsFullFiniteSourceNormalizationV2`: `.cauchy`, `.hit`, `.hitTime`, `.optical`, and
`.affine`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- Block I-D Helper Card D4c: finite-jet propagation from metric/Moser/graph/evaluation/density
data through stored null rays, Cauchy states, hit maps, hit times, optical fundamental matrices,
and affine transport maps. -/
def T_5_9_normalizer_ray_optics_prefix_v1 : Prop :=
  ∀ (N d : ℕ), ∃ D : ℕ,
    ∀ (P : GenerationPresentation), IsGenerationPresentation P →
    ∀ (Λ : ℂ) (D₁ D₂ : GenerationDomains)
      (L₁ L₂ : FiniteSourceMetricLift) (A₁ A₂ : FinitePhysicalRayFlow)
      (normalized₁ normalized₂ : ℂ → RayTuple K5Chart)
      (Y₁ Y₂ : ℂ → StoredRayTuple ℂ),
      HasCommonSkyBuffer D₁ → HasCommonSkyBuffer D₂ →
      IsLaunchFiniteMetricTransport N P Λ D₁ L₁ A₁ →
      IsLaunchFiniteMetricTransport N P Λ D₂ L₂ A₂ →
      IsActualCentralStorage D₁ (Y₁ 0) (normalized₁ 0) →
      IsActualCentralStorage D₂ (Y₂ 0) (normalized₂ 0) →
      (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₁ (fun _ => Y₁) s) →
      (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D₂ (fun _ => Y₂) s) →
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₁ A₁ ε)) D₁ (Y₁ ε) ∧
        IsLaunchChartNormalization P D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (normalized₁ ε) ∧
        IsPrescribedAuxiliaryMetric D₁ (Y₁ ε) (L₁.metric ε) ∧
        IsStoredRayGeometry D₁ (Y₁ ε) (normalized₁ ε) ∧
        IsLaunchFreshStoredOptics P D₁ (Y₁ ε) (normalized₁ ε) (L₁.metric ε) ∧
        IsActualCentralStorage D₁ (Y₁ ε) (normalized₁ ε) ∧
        IsPushedForwardSkies D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (normalized₁ ε) ∧
        IsConjugateNormalizedOverlaps D₁ (Y₁ ε) (generationPhysicalRay P Λ L₁ A₁ ε) (normalized₁ ε) ∧
        CentralDirectionStorage (Y₁ ε) ∧
        CentralHitTimeStorage D₁ (Y₁ ε)) →
      (∀ᶠ ε in 𝓝 (0 : ℂ),
        IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L₂ A₂ ε)) D₂ (Y₂ ε) ∧
        IsLaunchChartNormalization P D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (normalized₂ ε) ∧
        IsPrescribedAuxiliaryMetric D₂ (Y₂ ε) (L₂.metric ε) ∧
        IsStoredRayGeometry D₂ (Y₂ ε) (normalized₂ ε) ∧
        IsLaunchFreshStoredOptics P D₂ (Y₂ ε) (normalized₂ ε) (L₂.metric ε) ∧
        IsActualCentralStorage D₂ (Y₂ ε) (normalized₂ ε) ∧
        IsPushedForwardSkies D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (normalized₂ ε) ∧
        IsConjugateNormalizedOverlaps D₂ (Y₂ ε) (generationPhysicalRay P Λ L₂ A₂ ε) (normalized₂ ε) ∧
        CentralDirectionStorage (Y₂ ε) ∧
        CentralHitTimeStorage D₂ (Y₂ ε)) →
      (∀ a b : Index,
        AnalyticAt ℂ (fun u : ℂ × Point => L₁.metric u.1 u.2 a b) (0, 0) ∧
        AnalyticAt ℂ (fun u : ℂ × Point => L₂.metric u.1 u.2 a b) (0, 0)) →
      (∀ᶠ x in 𝓝 (0 : Point), L₁.metric 0 x = FixedTangent.metric ∧ L₂.metric 0 x = FixedTangent.metric) →
      (∀ a b : Index, SpatialJetEqAtMarkV2 N D
        (fun x => jetTrunc N (fun ε => L₁.metric ε x a b))
        (fun x => jetTrunc N (fun ε => L₂.metric ε x a b))) →
      -- Inputs from D4b at order `(N, D)`
      (∃ δ R : ℝ, 0 < δ ∧ 1 < R ∧
        (∀ i, k5Tube δ R ⊆ D₁.chart i ∩ D₂.chart i) ∧
        ∀ i (q : Fin 5), ContactNormalJetEq N D (k5Tube δ R)
          (fun z => jetTrunc N (fun ε => Y₁ ε (.moser i false q) z))
          (fun z => jetTrunc N (fun ε => Y₂ ε (.moser i false q) z))) →
      (∀ i j, ∃ U : Set P9Pt, IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U ∧
        U ⊆ (normalized₁ 0).2.1 i j ∩ (normalized₂ 0).2.1 i j ∧
        ∀ q : Fin 5, ContactNormalJetEq N D U
          (fun z => jetTrunc N (fun ε => Y₁ ε (.contact i j q) z))
          (fun z => jetTrunc N (fun ε => Y₂ ε (.contact i j q) z))) →
      (∃ rε rPt R' : ℝ, 0 < rε ∧ 0 < rPt ∧ 1 < R' ∧
        rPt ≤ min D₁.pointRadius D₂.pointRadius ∧
        R' ≤ min D₁.directionRadius D₂.directionRadius ∧
        let U₆ : Set (Fin 6 → ℂ) :=
          {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt) ∧ ‖w 4‖ < R' ∧ ‖w 5‖ < R'}
        ∀ i, ∀ l ≤ N,
          (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
            Y₁ ε (.graph i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]) -
            Y₂ ε (.graph i) (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) l) ∈
            k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) U₆ (D + 1) ∧
          ∀ q' : Fin 2,
            (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
              Y₁ ε (.graphDirectionInverse i q') (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5]) -
              Y₂ ε (.graphDirectionInverse i q') (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx)), ![w 4, w 5])) l) ∈
              k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) U₆ (D + 1)) →
      (∀ (inv : Bool) (q : Index),
        SpatialJetEqAtMarkV2 N D
          (fun x => jetTrunc N (fun ε => Y₁ ε (.evaluation inv q) x))
          (fun x => jetTrunc N (fun ε => Y₂ ε (.evaluation inv q) x))) →
      (∀ inv : Bool,
        SpatialJetEqAtMarkV2 N D
          (fun x => jetTrunc N (fun ε => Y₁ ε (.density inv) x))
          (fun x => jetTrunc N (fun ε => Y₂ ε (.density inv) x))) →
      -- Outputs: `.cauchy`, `.hit`, `.hitTime`, `.optical`, `.affine` at order `(N, d)`
      (∃ δ' R'' : ℝ, 0 < δ' ∧ 1 < R'' ∧
        ∀ i (q : Fin 2), ContactNormalJetEq N d (k5Tube δ' R'')
          (fun z => jetTrunc N (fun ε => Y₁ ε (.cauchy i q) z))
          (fun z => jetTrunc N (fun ε => Y₂ ε (.cauchy i q) z))) ∧
      (∀ i j, ∃ U : Set P9Pt, IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U ∧
        (∀ q : Fin 5, ContactNormalJetEq N d U
          (fun z => jetTrunc N (fun ε => Y₁ ε (.hit i j q) z))
          (fun z => jetTrunc N (fun ε => Y₂ ε (.hit i j q) z))) ∧
        ContactNormalJetEq N d U
          (fun z => jetTrunc N (fun ε => Y₁ ε (.hitTime i j) z))
          (fun z => jetTrunc N (fun ε => Y₂ ε (.hitTime i j) z)) ∧
        ∀ (inv : Bool) (a b : Fin 2), ContactNormalJetEq N d U
          (fun z => jetTrunc N (fun ε => Y₁ ε (.optical i j inv a b) z))
          (fun z => jetTrunc N (fun ε => Y₂ ε (.optical i j inv a b) z))) ∧
      (∀ i j (q : Fin 6) (l : ℕ), l ≤ N → ∀ z : P9Pt, CompactModelSkyOverlap i j z →
        AnalyticAt ℂ (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.affine i j q) u)) l) (z, 0) ∧
        AnalyticAt ℂ (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.affine i j q) u)) l) (z, 0) ∧
        ∀ m ≤ d,
          iteratedFDeriv ℂ m (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.affine i j q) u)) l) (z, 0) =
            iteratedFDeriv ℂ m (fun u : P9Pt × ℂ => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.affine i j q) u)) l) (z, 0))

end ProjectiveTwistorEinsteinGerms.Cards

end
