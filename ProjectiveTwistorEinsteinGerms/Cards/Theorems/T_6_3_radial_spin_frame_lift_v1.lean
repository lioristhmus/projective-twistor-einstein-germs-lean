module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1

/-!
# Card 2A (Priority 3, Plan A): Base-Identity-Initialized Radial `SL(2,ℂ) × SL(2,ℂ)` Spin Frame Lift and Binding (`T_6_3_radial_spin_frame_lift_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports).

Proves:
1. **General bounded analytic family spin-frame lift**: for any `ρ > 0`, `K : ℝ`, and any bounded
   analytic symmetric nondegenerate metric family `h : Q × Point → Matrix Index Index ℂ` on
   `U × ball 0 ρ` with `h (q, 0) = FixedTangent.metric`, constructs a uniform radius `0 < ρ' ≤ ρ`
   and jointly analytic `(Sp, Sm)` on `U × ball 0 ρ'` such that `Fq := spinInducedFrame (h q) Sp Sm`
   satisfies both `IsInitializedRadialSpinFrameOn` and `IsRadialFrameOn` on `ball 0 ρ'`.
2. **Unique binding to any `IsRadialFrameOn g R F` & `generationRayTupleWithFrame` domain equality**:
   for any analytic symmetric nondegenerate `g` on `ball 0 R` with `IsRadialFrameOn g R F`, yields
   `0 < rSpin ≤ R` and unique `(Sp, Sm)` satisfying `IsInitializedRadialSpinFrameOn g rSpin F Sp Sm`
   (`solderMatrix (g x) * spinTensorMatrix (Sp x) (Sm x) = F x`), with `RayTupleEqOnDomain r` for
   `generationRayTupleWithFrame` and exact invariance of `IsHitFlowData` and `IsHitTransition` on
   every `0 < r ≤ rSpin`.
3. **Explicit binding to `A.frame` (`IsFullFiniteSourceNormalizationV2`) and `W.frame`
   (`IsProp61AnalyticWitness`) + §6.3 storage invariance**:
   - (3a) For every `IsFullFiniteSourceNormalizationV2` witness `(L, A, normalized, Y)` at `(N, p)`
     and every small `ε`, binds `A.frame ε` uniquely to `(Sp, Sm)` on `ball 0 rSpin` with
     `RayTupleEqOnDomain r` (`0 < r ≤ rSpin`).
   - (3b) For every `IsProp61AnalyticWitness P a Tb Tin W` and every compact `K ⊆ a.base` (with
     `IsOpen a.base`), constructs a jointly analytic family `(Sp, Sm)` on an open neighborhood
     `Ω ⊇ K ×ˢ closedBall 0 Tb` times `ball 0 rSpin` strictly bound to `W.frame p ε` with
     `RayTupleEqOnDomain r` (`0 < r ≤ rSpin`).
   - (3c) Exact preservation of the §6.3 storage predicates (`IsLaunchChartNormalization`,
     `IsPushedForwardSkies`, `IsConjugateNormalizedOverlaps`, and `IsPrescribedMoser` for flows
     remaining in `canonChart r`) when `F` is replaced by `spinInducedFrame g Sp Sm` (`r ≤ rSpin`).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- Card 2A (`T_6_3_radial_spin_frame_lift_v1`): general family radial `SL(2,ℂ) × SL(2,ℂ)` spin
frame lift, unique binding to any `IsRadialFrameOn`, explicit binding to `A.frame` and `W.frame`,
and `generationRayTupleWithFrame` / §6.3 storage invariance under replacing `F` with
`spinInducedFrame g Sp Sm`. -/
def T_6_3_radial_spin_frame_lift_v1 : Prop :=
  -- (1) General bounded analytic family radial spin-frame lift
  (∀ ρ K : ℝ, 0 < ρ → ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧
    ∀ (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
      (U : Set Q) (h : Q × Point → Matrix Index Index ℂ),
      IsOpen U →
      (∀ a b, AnalyticOnNhd ℂ (fun p => h p a b) (U ×ˢ Metric.ball (0 : Point) ρ)) →
      (∀ p ∈ U ×ˢ Metric.ball (0 : Point) ρ,
        (∀ a b, h p a b = h p b a) ∧ (h p).det ≠ 0 ∧
        ∀ a b, ‖h p a b‖ ≤ K ∧ ‖(h p)⁻¹ a b‖ ≤ K) →
      (∀ q ∈ U, h (q, 0) = FixedTangent.metric) →
      ∃ (Sp Sm : Q × Point → SpinConnectionAlgebra.SpinMatrix),
        (∀ i j, AnalyticOnNhd ℂ (fun p => Sp p i j) (U ×ˢ Metric.ball (0 : Point) ρ')) ∧
        (∀ i j, AnalyticOnNhd ℂ (fun p => Sm p i j) (U ×ˢ Metric.ball (0 : Point) ρ')) ∧
        ∀ q ∈ U,
          let Fq := spinInducedFrame (fun x => h (q, x)) (fun x => Sp (q, x)) (fun x => Sm (q, x))
          IsInitializedRadialSpinFrameOn (fun x => h (q, x)) ρ' Fq
            (fun x => Sp (q, x)) (fun x => Sm (q, x)) ∧
          IsRadialFrameOn (fun x => h (q, x)) ρ' Fq) ∧
  -- (2) Unique binding to any `IsRadialFrameOn g R F` + `generationRayTupleWithFrame` equality
  (∀ (g : MetricField) (R : ℝ) (F : Point → Matrix Index Index ℂ),
    0 < R →
    (∀ x ∈ Metric.ball (0 : Point) R,
      (∀ a b, AnalyticAt ℂ (fun y => g y a b) x) ∧
      (∀ a b, g x a b = g x b a) ∧ (g x).det ≠ 0) →
    IsRadialFrameOn g R F →
    ∃ (rSpin : ℝ) (Sp Sm : Point → SpinConnectionAlgebra.SpinMatrix),
      0 < rSpin ∧ rSpin ≤ R ∧
      IsInitializedRadialSpinFrameOn g rSpin F Sp Sm ∧
      (∀ Sp' Sm' : Point → SpinConnectionAlgebra.SpinMatrix,
        IsInitializedRadialSpinFrameOn g rSpin F Sp' Sm' →
        ∀ x ∈ Metric.ball (0 : Point) rSpin, Sp' x = Sp x ∧ Sm' x = Sm x) ∧
      (∀ (P : GenerationPresentation) (Λ : ℂ) (γ : Point → Point → ℂ → Point)
        (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (r T : ℝ),
        0 < r → r ≤ rSpin →
        RayTupleEqOnDomain r
          (generationRayTupleWithFrame P Λ g (spinInducedFrame g Sp Sm) γ A r T)
          (generationRayTupleWithFrame P Λ g F γ A r T) ∧
        (∀ ρ₀ K : ℝ,
          IsHitFlowData g (spinInducedFrame g Sp Sm) γ ρ₀ r K T ↔ IsHitFlowData g F γ ρ₀ r K T) ∧
        (IsHitTransition (spinInducedFrame g Sp Sm) γ T r P.physicalChart
            (hitTransition (spinInducedFrame g Sp Sm) γ T r P.physicalChart) ↔
          IsHitTransition F γ T r P.physicalChart
            (hitTransition F γ T r P.physicalChart)))) ∧
  -- (3a) Explicit binding to `A.frame` in `IsFullFiniteSourceNormalizationV2`
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k} {F_norm : FiniteGenerationNormalization k},
    IsFullFiniteSourceNormalizationV2 P a E F_norm →
    ∀ N p, p ∈ F_norm.nearby →
      ∀ (L : FiniteSourceMetricLift) (A : FinitePhysicalRayFlow),
        IsFinitePhysicalRayTransport P (a.label p) (E.stage N p) (F_norm.domain N p) L A
          (E.readout N p) →
        ∀ᶠ ε in 𝓝 (0 : ℂ),
          ∃ (rSpin : ℝ) (Sp Sm : Point → SpinConnectionAlgebra.SpinMatrix),
            0 < rSpin ∧ rSpin ≤ A.chartRadius ∧
            IsInitializedRadialSpinFrameOn (L.metric ε) rSpin (A.frame ε) Sp Sm ∧
            ∀ r : ℝ, 0 < r → r ≤ rSpin →
              RayTupleEqOnDomain r
                (generationRayTupleWithFrame P (ε * a.label p) (L.metric ε)
                  (spinInducedFrame (L.metric ε) Sp Sm) (A.geodesic ε) (A.parallelTractor ε)
                  r A.timeRadius)
                (generationRayTupleWithFrame P (ε * a.label p) (L.metric ε)
                  (A.frame ε) (A.geodesic ε) (A.parallelTractor ε)
                  r A.timeRadius)) ∧
  -- (3b) Explicit family-uniform jointly analytic binding to `W.frame` in `IsProp61AnalyticWitness`
  (∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {Tb Tin : ℝ}
    {W : CartanGenerationWitness k},
    IsGenerationInput a →
    IsProp61AnalyticWitness P a Tb Tin W →
    ∀ K : Set (GenerationParam k), IsCompact K → K ⊆ a.base →
      ∃ (Ω : Set (GenerationParam k × ℂ)) (rSpin : ℝ)
        (Sp Sm : (GenerationParam k × ℂ) × Point → SpinConnectionAlgebra.SpinMatrix),
        IsOpen Ω ∧ K ×ˢ Metric.closedBall (0 : ℂ) Tb ⊆ Ω ∧
        Ω ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin ∧
        0 < rSpin ∧ rSpin ≤ W.chartRadius ∧
        (∀ i j, AnalyticOnNhd ℂ (fun v => Sp v i j) (Ω ×ˢ Metric.ball (0 : Point) rSpin)) ∧
        (∀ i j, AnalyticOnNhd ℂ (fun v => Sm v i j) (Ω ×ˢ Metric.ball (0 : Point) rSpin)) ∧
        ∀ p ε, (p, ε) ∈ Ω →
          IsInitializedRadialSpinFrameOn (W.metric p ε) rSpin (W.frame p ε)
            (fun x => Sp ((p, ε), x)) (fun x => Sm ((p, ε), x)) ∧
          ∀ r : ℝ, 0 < r → r ≤ rSpin →
            RayTupleEqOnDomain r
              (generationRayTupleWithFrame P (ε * a.label p) (W.metric p ε)
                (spinInducedFrame (W.metric p ε) (fun x => Sp ((p, ε), x)) (fun x => Sm ((p, ε), x)))
                (W.geodesic p ε) (W.parallelTractor p ε) r W.timeRadius)
              (generationRayTupleWithFrame P (ε * a.label p) (W.metric p ε)
                (W.frame p ε) (W.geodesic p ε) (W.parallelTractor p ε) r W.timeRadius)) ∧
  -- (3c) §6.3 storage predicate invariance under replacing `F` by `spinInducedFrame g Sp Sm`
  (∀ (P : GenerationPresentation) (Λ : ℂ) (g : MetricField)
    (F : Point → Matrix Index Index ℂ) (Sp Sm : Point → SpinConnectionAlgebra.SpinMatrix)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (rSpin r T : ℝ) (D : GenerationDomains) (Y : StoredRayTuple ℂ) (normalized : RayTuple K5Chart),
    IsInitializedRadialSpinFrameOn g rSpin F Sp Sm →
    0 < r → r ≤ rSpin →
    let physSpin := generationRayTupleWithFrame P Λ g (spinInducedFrame g Sp Sm) γ A r T
    let physF := generationRayTupleWithFrame P Λ g F γ A r T
    IsHitTransition F γ T r P.physicalChart (hitTransition F γ T r P.physicalChart) →
    (∀ x ∈ Metric.ball (0 : MPt) D.pointRadius, storedEval Y true x ∈ Metric.ball (0 : MPt) r) →
    (IsLaunchChartNormalization P D Y physSpin normalized ↔
      IsLaunchChartNormalization P D Y physF normalized) ∧
    (IsPushedForwardSkies D Y physSpin normalized ↔
      IsPushedForwardSkies D Y physF normalized) ∧
    (IsConjugateNormalizedOverlaps D Y physSpin normalized ↔
      IsConjugateNormalizedOverlaps D Y physF normalized) ∧
    ((∀ i, ∀ z ∈ D.chart i, storedMoser Y i false z ∈ canonChart r (P.physicalChart i)) →
      ∀ (flow : K5Chart → ℝ → P9Pt → P9Pt),
        (∀ i, ∀ z ∈ D.chart i, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          P.toPhysical i (flow i t z) ∈ canonChart r (P.physicalChart i)) →
        (∀ i, ∀ z ∈ D.chart i,
          generationRayForms physSpin i (storedMoser Y i false z) =
            generationRayForms physF i (storedMoser Y i false z) ∧
          ∀ t ∈ Set.Icc (0 : ℝ) 1,
            generationRayForms physSpin i (P.toPhysical i (flow i t z)) =
              generationRayForms physF i (P.toPhysical i (flow i t z)))))

end ProjectiveTwistorEinsteinGerms.Cards

end
