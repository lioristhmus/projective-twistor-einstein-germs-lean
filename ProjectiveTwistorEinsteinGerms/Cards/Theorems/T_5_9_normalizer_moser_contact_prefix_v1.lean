module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1

/-!
# Proposition 5.9 Block I-D Helper Card D4b-1: Metric-Jet → Frame, Geodesic, Sky-Branch, Moser, and Contact-Overlap Prefix Propagation

Pure statement card (zero `T_*` / `C_*` imports) propagating order-`(N, D)` spatial jet agreement
of two finite-side metric lifts `L₁.metric, L₂.metric` at the mark `0` through:
1. forward Moser maps `.moser i false q` and multipliers `.moserMultiplier i inv` on `k5Tube δ R`,
   together with pulled-back inverse Moser `storedMoser (Y ε) i true (generationFlatToPhysical z)` on `k5Tube δ R`,
2. pointwise inverse Moser `.moser i true q` jets on `StoredSkyCore (.moser i true q)`,
3. contact overlaps `.contact i j q` and multipliers `.multiplier i j inv` on open neighborhoods of
   `CompactModelSkyOverlap i j`, and
4. material sky branches `(skyBranch (A.frame ε) (A.geodesic ε) A.timeRadius A.chartRadius x (P.physicalChart i) u).1`
   in `k5LocIdeal {0, 1, 2, 3}` on a uniform `(x, u)` box covering `‖u‖ ≤ 1`.

Zero Cartan `W` or nonlinear Einstein solver dependencies.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- Block I-D Helper Card D4b-1: finite spatial metric-jet agreement propagates through radial
frames, geodesics, material sky branches, Moser maps/inverses/multipliers, and interchart contact
maps/multipliers. -/
def T_5_9_normalizer_moser_contact_prefix_v1 : Prop :=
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
      -- (1) Forward Moser, Moser multipliers, and pulled-back inverse Moser on `k5Tube δ R`
      (∃ rε δ R : ℝ, 0 < rε ∧ 0 < δ ∧ 1 < R ∧
        (∀ i, k5Tube δ R ⊆ D₁.chart i ∩ D₂.chart i) ∧
        (∀ i (q : Fin 5), ContactNormalJetEq N d (k5Tube δ R)
          (fun z => jetTrunc N (fun ε => Y₁ ε (.moser i false q) z))
          (fun z => jetTrunc N (fun ε => Y₂ ε (.moser i false q) z))) ∧
        (∀ i (inv : Bool), ContactNormalJetEq N d (k5Tube δ R)
          (fun z => jetTrunc N (fun ε => Y₁ ε (.moserMultiplier i inv) z))
          (fun z => jetTrunc N (fun ε => Y₂ ε (.moserMultiplier i inv) z))) ∧
        (∀ i (q : Fin 5),
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₁ u.1) i true (generationFlatToPhysical u.2) q)
            (ball 0 rε ×ˢ k5Tube δ R) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × P9Pt => storedMoser (Y₂ u.1) i true (generationFlatToPhysical u.2) q)
            (ball 0 rε ×ˢ k5Tube δ R) ∧
          (∀ z ∈ k5Tube δ R,
            storedMoser (Y₁ 0) i true (generationFlatToPhysical z) q = z q ∧
            storedMoser (Y₂ 0) i true (generationFlatToPhysical z) q = z q) ∧
          ContactNormalJetEq N d (k5Tube δ R)
            (fun z => jetTrunc N (fun ε => storedMoser (Y₁ ε) i true (generationFlatToPhysical z) q))
            (fun z => jetTrunc N (fun ε => storedMoser (Y₂ ε) i true (generationFlatToPhysical z) q)))) ∧
      -- (2) Inverse Moser `.moser i true q` on `StoredSkyCore (.moser i true q)`
      (∀ i (q : Fin 5) (l : ℕ), l ≤ N → ∀ z : P9Pt, z ∈ StoredSkyCore (.moser i true q) →
        AnalyticAt ℂ (fun w : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.moser i true q) w)) l) z ∧
        AnalyticAt ℂ (fun w : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.moser i true q) w)) l) z ∧
        ∀ m ≤ d,
          iteratedFDeriv ℂ m (fun w : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₁ ε (.moser i true q) w)) l) z =
            iteratedFDeriv ℂ m (fun w : P9Pt => jetCoeff N (jetTrunc N (fun ε => Y₂ ε (.moser i true q) w)) l) z) ∧
      -- (3) Contact overlaps `.contact i j q` and multipliers `.multiplier i j inv`
      (∀ i j, ∃ U : Set P9Pt, IsOpen U ∧ {z | CompactModelSkyOverlap i j z} ⊆ U ∧
        U ⊆ (normalized₁ 0).2.1 i j ∩ (normalized₂ 0).2.1 i j ∧
        (∀ q : Fin 5, ContactNormalJetEq N d U
          (fun z => jetTrunc N (fun ε => Y₁ ε (.contact i j q) z))
          (fun z => jetTrunc N (fun ε => Y₂ ε (.contact i j q) z))) ∧
        (∀ inv : Bool, ContactNormalJetEq N d U
          (fun z => jetTrunc N (fun ε => Y₁ ε (.multiplier i j inv) z))
          (fun z => jetTrunc N (fun ε => Y₂ ε (.multiplier i j inv) z)))) ∧
      -- (4) Material sky branches on a uniform `(x, u)` box covering `‖u‖ ≤ 1`
      (∃ rε rPt_s R_z : ℝ, 0 < rε ∧ 0 < rPt_s ∧ 1 < R_z ∧
        let U₆ : Set (Fin 6 → ℂ) :=
          {w | (∀ k : Fin 4, ‖w (Fin.castAdd 2 k)‖ < rPt_s) ∧ ‖w 4‖ < R_z ∧ ‖w 5‖ < R_z}
        ∀ (i : K5Chart) (q : Fin 5),
          AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
            (skyBranch (A₁.frame u.1) (A₁.geodesic u.1) A₁.timeRadius A₁.chartRadius
              (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (u.2 4, u.2 5)).1 q)
            (ball 0 rε ×ˢ U₆) ∧
          AnalyticOnNhd ℂ (fun u : ℂ × (Fin 6 → ℂ) =>
            (skyBranch (A₂.frame u.1) (A₂.geodesic u.1) A₂.timeRadius A₂.chartRadius
              (fun idx => u.2 (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (u.2 4, u.2 5)).1 q)
            (ball 0 rε ×ˢ U₆) ∧
          (∀ w ∈ U₆,
            (skyBranch (A₁.frame 0) (A₁.geodesic 0) A₁.timeRadius A₁.chartRadius
              (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (w 4, w 5)).1 q =
            (skyBranch (A₂.frame 0) (A₂.geodesic 0) A₂.timeRadius A₂.chartRadius
              (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (w 4, w 5)).1 q) ∧
          (∀ w ∈ U₆, (∀ k : Fin 4, w (Fin.castAdd 2 k) = 0) →
            (skyBranch (A₁.frame 0) (A₁.geodesic 0) A₁.timeRadius A₁.chartRadius
              (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (w 4, w 5)).1 q =
            (![0, 0, 0, w 4, w 5] : P9Pt) q) ∧
          ∀ l ≤ N,
            (fun w : Fin 6 → ℂ => ampTaylorCoeff (fun ε =>
              (skyBranch (A₁.frame ε) (A₁.geodesic ε) A₁.timeRadius A₁.chartRadius
                (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (w 4, w 5)).1 q -
              (skyBranch (A₂.frame ε) (A₂.geodesic ε) A₂.timeRadius A₂.chartRadius
                (fun idx => w (Fin.castAdd 2 (finProdFinEquiv idx))) (P.physicalChart i) (w 4, w 5)).1 q) l) ∈
              k5LocIdeal ({0, 1, 2, 3} : Finset (Fin 6)) U₆ (d + 1))

end ProjectiveTwistorEinsteinGerms.Cards

end
