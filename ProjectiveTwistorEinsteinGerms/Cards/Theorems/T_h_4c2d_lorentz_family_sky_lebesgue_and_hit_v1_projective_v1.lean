module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2b1b0: Compact Sky Locality, Lebesgue `opParent` Cover, and Hit/Miss Overlap Dichotomy
(`T_h_4c2d_lorentz_family_sky_lebesgue_and_hit_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`) factoring
out the 4 compact-sky `S² × S²` geometric/Lebesgue/overlap-dichotomy lemmas used by `s3-3b2b1b`:

1. `sky_ball_local`: contact-ball preimage locality on `Y = S² × S²`;
2. `lebesgue_opParent`: Lebesgue-number `opParent` overlap cover with uniform `(Ω_op, ρ_op, δ_op)`;
3. `miss_open`: open parameter neighborhood preserving non-overlap (`¬ Hit`);
4. `hit_witness`: paired `(b_R, b_L)` `opParent` witnesses from `Hit` and uniform continuity of `ψ`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2b1b0: compact-sky locality, Lebesgue `opParent` cover, miss openness, and
hit `opParent` witness lemmas on `Y = S² × S²`. -/
def T_h_4c2d_lorentz_family_sky_lebesgue_and_hit_v1_projective_v1 : Prop :=
  let Y := ({v : ℝ × ℂ // v.1 ^ 2 + ‖v.2‖ ^ 2 = 1}) × ({v : ℝ × ℂ // v.1 ^ 2 + ‖v.2‖ ^ 2 = 1})
  -- (1) Compact-sky ball locality
  (∀ {k : ℕ} {ι : Type}
      {O : GenerationParam k → ℂ → IndependentOperatorTuple ι} {L : GenerationParam k → ℂ → ℂ}
      (skyRep : Y → Bool × Bool × (ℂ × ℂ)) (skyPt : Bool → Bool → ℂ × ℂ → Y),
      (∀ s : Y, skyPt (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 = s) →
      (∀ a1 b1 z1 a2 b2 z2, P1P1Same a1 b1 z1 a2 b2 z2 → skyPt a1 b1 z1 = skyPt a2 b2 z2) →
      ∀ (p_c : H1PassiveParameterV1 k),
      IsIndependentOperatorObjectV2 (L p_c.1 p_c.2) (O p_c.1 p_c.2) →
      ∀ (K_c : ι → Set Y),
      (Set.univ ⊆ ⋃ i : ι, K_c i) →
      (∀ i s, s ∈ K_c i →
        AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i) →
      (∀ i s₀,
        AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s₀).1 (skyRep s₀).2.1 (skyRep s₀).2.2) i →
        (∀ᶠ x : H1PassiveParameterV1 k × Y in 𝓝 (p_c, s₀),
          AtlasInChart (O x.1.1 x.1.2).OY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i) ∧
        ContinuousAt (fun x : H1PassiveParameterV1 k × Y =>
          atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i)
          (p_c, s₀)) →
      IsCompact (Set.univ : Set Y) →
      ∀ (i : ι) (y₀ : Y),
      AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep y₀).1 (skyRep y₀).2.1 (skyRep y₀).2.2) i →
      ∀ (ρ_sky : ℝ), 0 < ρ_sky →
      let z₀ := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep y₀).1 (skyRep y₀).2.1 (skyRep y₀).2.2) i
      ∃ r_sky > 0, ∀ s : Y,
        AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i →
        atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∈
          Metric.closedBall z₀ r_sky →
        s ∈ Metric.ball y₀ ρ_sky) ∧
  -- (2) Lebesgue `opParent` cover with uniform `(Ω_op, ρ_op, δ_op)`
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (p_c : H1PassiveParameterV1 k),
      p_c ∈ F.param →
      ∀ (skyRep : Y → Bool × Bool × (ℂ × ℂ)) (K_c : ι → Set Y),
      (∀ i, IsClosed (K_c i)) → (Set.univ ⊆ ⋃ i : ι, K_c i) →
      (∀ i s, s ∈ K_c i →
        AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i ∧
        ∃ v : H3ModQ, P1P1Same (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2
          ((O p_c.1 p_c.2).modPatch i).1 ((O p_c.1 p_c.2).modPatch i).2 (v 0, v 1) ∧
          ((p_c, (0 : MPt)), v) ∈ F.base.labelledCore i) →
      (∀ i s₀,
        AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s₀).1 (skyRep s₀).2.1 (skyRep s₀).2.2) i →
        (∀ᶠ x : H1PassiveParameterV1 k × Y in 𝓝 (p_c, s₀),
          AtlasInChart (O x.1.1 x.1.2).OY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i) ∧
        ContinuousAt (fun x : H1PassiveParameterV1 k × Y =>
          atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 (skyRep x.2).1 (skyRep x.2).2.1 (skyRep x.2).2.2) i)
          (p_c, s₀)) →
      IsCompact (Set.univ : Set Y) →
      ∃ (Ω_op : Set (H1PassiveParameterV1 k)) (ρ_op δ_op : ℝ),
        IsOpen Ω_op ∧ p_c ∈ Ω_op ∧ 0 < ρ_op ∧ 0 < δ_op ∧
        ∀ (i₁ i₂ : ι) (s₁ s₂ : Y),
          s₁ ∈ K_c i₁ → s₂ ∈ K_c i₂ → dist s₁ s₂ < δ_op →
          ∃ b : β, (F.base.opParent b).i = i₁ ∧ (F.base.opParent b).j = i₂ ∧
            Ω_op ⊆ (F.base.opParent b).param ∧
            let z₁ := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₁).1 (skyRep s₁).2.1 (skyRep s₁).2.2) i₁
            Metric.ball z₁ ρ_op ⊆ (O p_c.1 p_c.2).OY i₁ i₂ ∧
            h2ConicTube (p9ToH2Pt z₁) ρ_op ⊆ (F.base.opParent b).U_i) ∧
  -- (3) Miss openness from relative-Hausdorffness overlap limit
  (∀ {k : ℕ} {ι : Type} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {Ω_u : Set (H1PassiveParameterV1 k)} (p_c : H1PassiveParameterV1 k)
      (skyRep : Y → Bool × Bool × (ℂ × ℂ)),
      (∀ (i₁ i₂ : ι) (K₁ K₂ W_ov : Set P9Pt),
        IsCompact K₁ → K₁ ⊆ (O p_c.1 p_c.2).UY i₁ →
        IsCompact K₂ → K₂ ⊆ (O p_c.1 p_c.2).UY i₂ → IsOpen W_ov →
        (∀ s : Y,
          AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i₁ →
          AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i₂ →
          atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i₁ ∈ K₁ →
          atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i₂ ∈ K₂ →
          atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2) i₁ ∈ W_ov) →
        ∃ Ω_ov : Set (H1PassiveParameterV1 k), IsOpen Ω_ov ∧ p_c ∈ Ω_ov ∧ Ω_ov ⊆ Ω_u ∧
          ∀ p ∈ Ω_ov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
            AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ →
            AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i₂ →
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ ∈ K₁ →
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₂ ∈ K₂ →
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ ∈ W_ov) →
      ∀ (i₁ i₂ : ι) (y₁ y₂ : P9Pt) (r₁ r₂ : ℝ),
      Metric.closedBall y₁ r₁ ⊆ (O p_c.1 p_c.2).UY i₁ →
      Metric.closedBall y₂ r₂ ⊆ (O p_c.1 p_c.2).UY i₂ →
      ∃ Ω_ms : Set (H1PassiveParameterV1 k), IsOpen Ω_ms ∧ p_c ∈ Ω_ms ∧
        ((¬ ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
            AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i₁ ∧
            AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i₂ ∧
            atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i₁ ∈ Metric.closedBall y₁ r₁ ∧
            atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) i₂ ∈ Metric.closedBall y₂ r₂) →
          ∀ p ∈ Ω_ms, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
            AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ →
            AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i₂ →
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ ∈ Metric.closedBall y₁ r₁ →
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₂ ∉ Metric.closedBall y₂ r₂)) ∧
  -- (4) Paired `(b_R, b_L)` `opParent` witnesses on `Hit`
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (p_c : H1PassiveParameterV1 k),
      IsIndependentOperatorObjectV2 (L p_c.1 p_c.2) (O p_c.1 p_c.2) →
      ∀ (skyRep : Y → Bool × Bool × (ℂ × ℂ)) (skyPt : Bool → Bool → ℂ × ℂ → Y),
      (∀ ab1 ab2 z, P1P1Same ab1 ab2 z (skyRep (skyPt ab1 ab2 z)).1
        (skyRep (skyPt ab1 ab2 z)).2.1 (skyRep (skyPt ab1 ab2 z)).2.2) →
      ∀ (K_1 K_2 : ι → Set Y) (ψ : Y → Y)
        (Ω_1 Ω_2 Ω_op1 Ω_op2 : Set (H1PassiveParameterV1 k)),
      Ω_1 ⊆ Ω_op1 → Ω_2 ⊆ Ω_op2 →
      ∀ (ρ_1 ρ_2 δ_1 δ_2 δ_u ρ_sky : ℝ),
      0 < δ_2 → 2 * ρ_sky ≤ δ_1 → 2 * ρ_sky ≤ δ_u →
      (∀ x ∈ (Set.univ : Set Y), ∀ y ∈ (Set.univ : Set Y), dist x y < δ_u → dist (ψ x) (ψ y) < δ_2 / 2) →
      (∀ i₁ i₂ s₁ s₂, s₁ ∈ K_1 i₁ → s₂ ∈ K_1 i₂ → dist s₁ s₂ < δ_1 →
        ∃ b : β, (F.base.opParent b).i = i₁ ∧ (F.base.opParent b).j = i₂ ∧
          Ω_op1 ⊆ (F.base.opParent b).param ∧
          let z₁ := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₁).1 (skyRep s₁).2.1 (skyRep s₁).2.2) i₁
          Metric.ball z₁ ρ_1 ⊆ (O p_c.1 p_c.2).OY i₁ i₂ ∧
          h2ConicTube (p9ToH2Pt z₁) ρ_1 ⊆ (F.base.opParent b).U_i) →
      (∀ i₁ i₂ s₁ s₂, s₁ ∈ K_2 i₁ → s₂ ∈ K_2 i₂ → dist s₁ s₂ < δ_2 →
        ∃ b : β, (F.base.opParent b).i = i₁ ∧ (F.base.opParent b).j = i₂ ∧
          Ω_op2 ⊆ (F.base.opParent b).param ∧
          let z₁ := atlasCoord (O (h4ConjParamV1 p_c).1 (h4ConjParamV1 p_c).2).phiY
            ((O (h4ConjParamV1 p_c).1 (h4ConjParamV1 p_c).2).Q 0 (skyRep s₁).1 (skyRep s₁).2.1 (skyRep s₁).2.2) i₁
          Metric.ball z₁ ρ_2 ⊆ (O (h4ConjParamV1 p_c).1 (h4ConjParamV1 p_c).2).OY i₁ i₂ ∧
          h2ConicTube (p9ToH2Pt z₁) ρ_2 ⊆ (F.base.opParent b).U_i) →
      ∀ (j₁ j₂ i₁ i₂ : ι) (s₁ s₂ t₁ t₂ : Y) (y₁ y₂ u₁ : P9Pt) (r_sq1 r_sq2 r_01 r_02 : ℝ),
      s₁ ∈ K_1 j₁ → s₂ ∈ K_1 j₂ → t₁ ∈ K_2 i₁ → t₂ ∈ K_2 i₂ →
      t₁ = ψ s₁ → t₂ = ψ s₂ →
      y₁ = atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s₁).1 (skyRep s₁).2.1 (skyRep s₁).2.2) j₁ →
      u₁ = atlasCoord (O (h4ConjParamV1 p_c).1 (h4ConjParamV1 p_c).2).phiY
        ((O (h4ConjParamV1 p_c).1 (h4ConjParamV1 p_c).2).Q 0 (skyRep t₁).1 (skyRep t₁).2.1 (skyRep t₁).2.2) i₁ →
      r_01 ≤ ρ_1 → r_02 ≤ ρ_2 →
      (∀ s', AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j₁ →
        atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j₁ ∈
          Metric.closedBall y₁ r_sq1 → s' ∈ Metric.ball s₁ ρ_sky) →
      (∀ s', AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j₂ →
        atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 (skyRep s').1 (skyRep s').2.1 (skyRep s').2.2) j₂ ∈
          Metric.closedBall y₂ r_sq2 → s' ∈ Metric.ball s₂ ρ_sky) →
      (∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) j₁ ∧
        AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) j₂ ∧
        atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) j₁ ∈ Metric.closedBall y₁ r_sq1 ∧
        atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z) j₂ ∈ Metric.closedBall y₂ r_sq2) →
      ∃ b_R b_L : β,
        (F.base.opParent b_R).i = j₁ ∧ (F.base.opParent b_R).j = j₂ ∧
        Ω_1 ⊆ (F.base.opParent b_R).param ∧
        Metric.ball y₁ r_01 ⊆ (O p_c.1 p_c.2).OY j₁ j₂ ∧
        h2ConicTube (p9ToH2Pt y₁) r_01 ⊆ (F.base.opParent b_R).U_i ∧
        (F.base.opParent b_L).i = i₁ ∧ (F.base.opParent b_L).j = i₂ ∧
        Ω_2 ⊆ (F.base.opParent b_L).param ∧
        h2ConicTube (p9ToH2Pt u₁) r_02 ⊆ (F.base.opParent b_L).U_i)

end ProjectiveTwistorEinsteinGerms.Cards

end
