module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_zero_lift_defs_v1

/-!
# Family-Holomorphic Tools for Block I-A (Section 5, Card A2)

Statement card bundling the reusable several-complex-variables family tools shared across
Blocks I-A (S-1, Moser, S-4, S-5, S-6):
1. Precompact open neighborhood extraction `K ⊆ V ⊆ closure V ⊆ U` in `GenerationParam k`;
2. Uniform norm bound for continuous functions on compact products `K_p × K_x`;
3. Joint holomorphicity of directional partial derivatives `(p, z) ↦ fderiv ℂ (f p) z v`;
4. Joint `(p, w)`-holomorphicity of `P.repair (h p) i j w` (for `IsP59RepairPresentation P`)
   on the uniform overlap tube `V ×ˢ ft13OverlapTube δ'' r j i`;
5. Joint `(p, z)`-holomorphicity of `generationPointFromLog`, `generationPointComp`,
   `ft13ZeroLift`, and `ft12DefectOf`;
6. Joint `(p, ε, x)`-analyticity of `trialMetricOfGraph` and `ft5RawOfAux` on
   `V' ×ˢ (ball 0 η ×ˢ ball 0 rPt')`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set
open scoped Topology BigOperators

def T_5_9_family_holo_tools_v1 : Prop :=
  -- (1) Precompact open neighborhood in `GenerationParam k`
  (∀ {k : ℕ} {K U : Set (GenerationParam k)},
    IsCompact K → IsOpen U → K ⊆ U →
    ∃ V : Set (GenerationParam k),
      IsOpen V ∧ K ⊆ V ∧ closure V ⊆ U ∧ IsCompact (closure V)) ∧
  -- (2) Uniform bound on compact product
  (∀ {k : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K_p : Set (GenerationParam k)} {K_x : Set E} {W : Set (GenerationParam k × E)}
    {f : GenerationParam k × E → ℂ},
    IsCompact K_p → IsCompact K_x → K_p ×ˢ K_x ⊆ W → ContinuousOn f W →
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K_p, ∀ x ∈ K_x, ‖f (p, x)‖ ≤ M) ∧
  -- (3) Joint holomorphicity of fiberwise Fréchet directional derivative
  (∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Set E} {W : Set F} {f : E × F → ℂ},
    IsOpen U → IsOpen W → DifferentiableOn ℂ f (U ×ˢ W) →
    ∀ v : F, DifferentiableOn ℂ (fun q : E × F => fderiv ℂ (fun w => f (q.1, w)) q.2 v) (U ×ˢ W)) ∧
  -- (4) Joint `(p, w)`-holomorphicity of `P.repair (h p)` on a uniform overlap tube
  (∀ {k : ℕ} {P : GenerationPresentation}, IsP59RepairPresentation P →
    ∀ {V : Set (GenerationParam k)}, IsOpen V →
    ∀ {r s R₀ δ M : ℝ}, 1 < r → r < s → s < R₀ → 0 < δ → 0 ≤ M →
    ∀ {h : GenerationParam k → K5Chart → K5Chart → K5Chart → P9Pt → ℂ},
      (∀ i j l, DifferentiableOn ℂ
        (fun v : GenerationParam k × P9Pt => h v.1 i j l v.2)
        (V ×ˢ ft13TripleTube δ R₀ i j l)) →
      (∀ p ∈ V, ∀ i j l, ∀ w ∈ ft13TripleTube δ R₀ i j l, ‖h p i j l w‖ ≤ M) →
      (∀ p ∈ V, ft13IsK5CocycleOn δ R₀ (h p)) →
      ∃ δ'' : ℝ, 0 < δ'' ∧ δ'' ≤ δ ∧
        (∀ i j, DifferentiableOn ℂ
          (fun v : GenerationParam k × P9Pt => P.repair (h v.1) i j v.2)
          (V ×ˢ ft13OverlapTube δ'' r j i)) ∧
        ((∀ p ∈ V, ∀ i j l, h p i j l ∈ k5CubicGauge (ft13TripleTube δ R₀ i j l)) →
          let U := ft13OverlapTube δ'' r
          ∀ p ∈ V,
            (∀ i j, AnalyticOnNhd ℂ (P.repair (h p) i j) (U j i)) ∧
            (∀ i j, P.repair (h p) i j ∈ k5CubicGauge (U j i)) ∧
            (∀ i j l, ∀ z ∈ U i j, z ∈ U i l → k5Transition i j z ∈ U j l →
              P.repair (h p) j l (k5Transition i l z) +
                  k5Multiplier j l (k5Transition i j z) *
                    P.repair (h p) i j (k5Transition i j z) -
                P.repair (h p) i l (k5Transition i l z) =
                  h p i j l (k5Transition i l z)))) ∧
  -- (5) Joint `(p, z)`-holomorphicity of `generationPointFromLog`
  (∀ {k : ℕ} (M : ℕ) {i j : K5Chart} {V : Set (GenerationParam k)} {U_src U_tgt : Set P9Pt}
    {h : GenerationParam k → ℕ → P9Pt → ℂ},
    IsOpen V → IsOpen U_src → IsOpen U_tgt →
    U_src ⊆ k5Overlap i j → MapsTo (k5Transition i j) U_src U_tgt →
    (∀ m, 1 ≤ m → m ≤ M →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => h v.1 m v.2) (V ×ˢ U_tgt)) →
    ∀ (q : Fin 5) (l : ℕ), l ≤ M →
      DifferentiableOn ℂ
        (fun v : GenerationParam k × P9Pt =>
          jetCoeff M (generationPointFromLog M (h v.1) i j v.2 q) l)
        (V ×ˢ U_src)) ∧
  -- (6) Joint `(p, z)`-holomorphicity of `generationPointComp`
  (∀ {k : ℕ} (M : ℕ) {V : Set (GenerationParam k)} {U W : Set P9Pt}
    {f g : GenerationParam k → P9Pt → Fin 5 → JetAlgebra M},
    IsOpen V → IsOpen U → IsOpen W →
    (∀ d l, l ≤ M →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => jetCoeff M (g v.1 v.2 d) l) (V ×ˢ U)) →
    (∀ d l, l ≤ M →
      DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => jetCoeff M (f v.1 v.2 d) l) (V ×ˢ W)) →
    (∀ p ∈ V, ∀ z ∈ U, stagePointJetBody M (g p z) ∈ W) →
    ∀ (q : Fin 5) (l : ℕ), l ≤ M →
      DifferentiableOn ℂ
        (fun v : GenerationParam k × P9Pt =>
          jetCoeff M (generationPointComp M (f v.1) (g v.1) v.2 q) l)
        (V ×ˢ U)) ∧
  -- (7) Joint `(p, z)`-holomorphicity of `ft13ZeroLift` and `ft12DefectOf`
  (∀ {k N : ℕ} {P : GenerationPresentation}, IsGenerationPresentation P →
    ∀ {V : Set (GenerationParam k)} {δ R : ℝ}
      {prev : GenerationParam k → GenerationStage N},
      IsOpen V → 0 < δ → 1 < R →
      (∀ p ∈ V, IsFiniteContactStage (prev p)) →
      (∀ p ∈ V, ∀ i j, supplementTubeOverlap δ R i j ⊆ (prev p).overlap i j) →
      (∀ p ∈ V, ∀ i j, P.independent i j → ∀ z ∈ (prev p).overlap i j, ∀ q,
        (prev p).point i j z q = generationPointFromLog N ((prev p).logCoeff i j) i j z q) →
      (∀ i j m, m ≤ N →
        DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => (prev v.1).logCoeff i j m v.2)
          (V ×ˢ supplementTubeOverlap δ R j i)) →
      (∀ i j q l, l ≤ N →
        DifferentiableOn ℂ (fun v : GenerationParam k × P9Pt => jetCoeff N ((prev v.1).point i j v.2 q) l)
          (V ×ˢ supplementTubeOverlap δ R i j)) →
      (∀ i j q l, l ≤ N + 1 →
        DifferentiableOn ℂ
          (fun v : GenerationParam k × P9Pt =>
            jetCoeff (N + 1) ((ft13ZeroLift P (prev v.1)).point i j v.2 q) l)
          (V ×ˢ supplementTubeOverlap δ R i j)) ∧
      ∀ {δ' R' : ℝ}, 0 < δ' → 1 < R' →
        (∀ i j l, ft13TripleTube δ' R' i j l ⊆
          supplementTubeOverlap δ R l i ∩ supplementTubeOverlap δ R l j ∩
            (k5Transition l i) ⁻¹' (supplementTubeOverlap δ R i j)) →
        ∀ i j l,
          DifferentiableOn ℂ
            (fun v : GenerationParam k × P9Pt =>
              ft12DefectOf (ft13ZeroLift P (prev v.1)) i j l v.2)
            (V ×ˢ ft13TripleTube δ' R' i j l)) ∧
  -- (8) Joint `(p, ε, x)`-analyticity of `ft5RawOfAux` from jointly holomorphic graphs & density
  (∀ {k M : ℕ} {V V' : Set (GenerationParam k)} {rPt rPt' rDir η₀ : ℝ}
    {f : GenerationParam k → K5Chart → MPt → K5Dir → JetAlgebra M}
    {d : GenerationParam k → ℂ → MPt → ℂ},
    IsOpen V → IsOpen V' → IsCompact (closure V') → closure V' ⊆ V →
    0 < rPt' → rPt' < rPt → 1 < rDir → 0 < η₀ →
    (∀ l ≤ M,
      DifferentiableOn ℂ
        (fun v : GenerationParam k × MPt × K5Dir =>
          jetCoeff M (f v.1 (false, false) v.2.1 v.2.2) l)
        (V ×ˢ (Metric.ball (0 : MPt) rPt ×ˢ Metric.ball (0 : K5Dir) rDir))) →
    (∀ p ∈ V, ∀ x ∈ Metric.ball (0 : MPt) rPt, ∀ q : K5Dir,
      residue M (f p (false, false) x q) = ft2FlatScalar (false, false) x q) →
    AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => d v.1 v.2.1 v.2.2)
      (V ×ˢ (Metric.ball (0 : ℂ) η₀ ×ˢ Metric.ball (0 : MPt) rPt)) →
    (∀ p ∈ V, ∀ x ∈ Metric.ball (0 : MPt) rPt, d p 0 x = 1) →
    ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧
      (∀ p ∈ V', ∀ ε ∈ Metric.ball (0 : ℂ) η, ∀ x ∈ Metric.ball (0 : MPt) rPt',
        d p ε x ≠ 0 ∧
        (trialNineDirectionSystem (fun e => ft4GraphLift (f p) e (false, false)) (ε, x)).det ≠ 0 ∧
        (trialUnpack (trialNineDirectionCoefficients
          (fun e => ft4GraphLift (f p) e (false, false)) (ε, x))).det ≠ 0) ∧
      ∀ a₁ b₁ : Index,
        AnalyticOnNhd ℂ
          (fun v : GenerationParam k × ℂ × MPt =>
            ft5RawOfAux (fun e => ft4GraphLift (f v.1) e (false, false)) (d v.1)
              v.2.1 v.2.2 a₁ b₁)
          (V' ×ˢ (Metric.ball (0 : ℂ) η ×ˢ Metric.ball (0 : MPt) rPt')))

end ProjectiveTwistorEinsteinGerms.Cards
