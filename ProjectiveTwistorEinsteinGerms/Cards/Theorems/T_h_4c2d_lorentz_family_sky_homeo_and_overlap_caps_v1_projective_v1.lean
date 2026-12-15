module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_actual_hausdorff_open_germ_v1

/-!
# Appendix H.4 Block C2d S3.2b0: Compact Sky `S² × S²`, Moving Sky Continuity, Paired Sky
Homeomorphisms, Joint `cY` Analyticity, and Relative-Hausdorffness Overlap Limit
(`T_h_4c2d_lorentz_family_sky_homeo_and_overlap_caps_v1`)

Pure statement card (imports only D cards; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division by `Λ`;
zero legacy V2/order-0 predicates) providing the compact-sky and total-space separatedness
foundation for S3 Helper S3.2b:

1. Stereographic compactification `Y := S² × S²` of `ℙ¹ × ℙ¹` (`skyRep, skyPt`) in bijection with
   `P1P1Same`;
2. Closed `labelledCore` cover `K_chart, K_chart_bar` at `p₀` and `p₀bar`, moving sky continuity in
   `(p, s)`, and joint analyticity of `(O p).cY i j y` on `h1RelativeContactOverlapV1`;
3. Mutual-inverse continuous sky homeomorphisms `ψ_sky, ψ_sky_bar : Y → Y` (`ψ_sky_bar = ψ_sky`
   when `h4ConjParamV1 p₀ = p₀ ∧ J_aff_orig_bar = J_aff_orig`);
4. Relative-Hausdorffness sky overlap limit for compact contact sets inside the supplied
   exact old caps; the root-ball comparison uses two actual old central-sky coordinates.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.2b0: compact sky `S² × S²`, moving sky continuity, joint `cY` analyticity,
paired sky homeomorphisms, and relative-Hausdorffness sky overlap limit. -/
def T_h_4c2d_lorentz_family_sky_homeo_and_overlap_caps_v1_projective_v1 : Prop :=
  -- (A) Joint analyticity of `(O p).cY i j y` on `h1RelativeContactOverlapV1`
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (i j : ι),
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => (O p.1.1 p.1.2).cY i j p.2)
        (h1RelativeContactOverlapV1 F.param (fun s => opToCalibratedAffine (O s.1 s.2)) i j)) ∧
  -- (B) Compact sky `Y = S² × S²`, closed `labelledCore` covers, sky homeomorphisms, & overlap limit
  (∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ)
      (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
      (p₀ : H1PassiveParameterV1 k),
      let Ωbar_m : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_m
      let p₀bar : H1PassiveParameterV1 k := h4ConjParamV1 p₀
      let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => opToCalibratedAffine (O p.1 p.2)
      let CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
        fun p => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
      Ω_m ⊆ F.param → Ωbar_m ⊆ F.param →
      p₀ ∈ Ω_m → (p₀, (0 : MPt)) ∈ F.base.pointCore →
      (p₀bar, (0 : MPt)) ∈ F.base.pointCore →
      IsPairedCalibratedAffineRealFamilyV1 O Ω_m ρ_base J_aff_orig J_aff_orig_bar →
      IsPairedCalibratedAffineRealFamilyV1 O Ωbar_m ρ_base J_aff_orig_bar J_aff_orig →
      ∀ (Ω_g : Set (H1PassiveParameterV1 k))
        (r_g : Setoid (Sigma fun i : ι => ↥(h4c2dActualGermChartV1 O Ω_g i)))
        (W_g : Set (Quotient r_g)),
      let cap (p : H1PassiveParameterV1 k) (i : ι) : Set P9Pt :=
        {x | (p, x) ∈ h4c2dActualGermCapV1 O Ω_g r_g W_g i}
      (∀ p ∈ Ω_m ∪ Ωbar_m, (p, (0 : MPt)) ∈ F.base.pointCore →
        ∀ (i : ι) (b c : Bool) (w : ℂ × ℂ),
          let q := (O p.1 p.2).Q 0 b c w
          AtlasInChart (O p.1 p.2).OY q i →
          atlasCoord (O p.1 p.2).phiY q i ∈ cap p i) →
      (∀ (i j : ι) (p : H1PassiveParameterV1 k), p ∈ Ω_m ∪ Ωbar_m →
        ∀ (y₁ : P9Pt), y₁ ∈ cap p i →
        ∀ (y₂ : P9Pt), y₂ ∈ cap p j →
        (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
          (∀ m, ps m ∈ Ω_m ∪ Ωbar_m ∧ s m ∈ (O (ps m).1 (ps m).2).OY i j) ∧
          Filter.Tendsto ps Filter.atTop (nhds p) ∧
          Filter.Tendsto s Filter.atTop (nhds y₁) ∧
          Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i j (s m)) Filter.atTop (nhds y₂)) →
        y₁ ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y₁ = y₂) →
      let Y := ({v : ℝ × ℂ // v.1 ^ 2 + ‖v.2‖ ^ 2 = 1}) × ({v : ℝ × ℂ // v.1 ^ 2 + ‖v.2‖ ^ 2 = 1})
      ∃ (skyRep : Y → Bool × Bool × (ℂ × ℂ))
        (skyPt : Bool → Bool → ℂ × ℂ → Y)
        (K_chart K_chart_bar : ι → Set Y)
        (ψ_sky ψ_sky_bar : Y → Y),
        (IsCompact (Set.univ : Set Y) ∧ (Set.univ : Set Y).Nonempty) ∧
        (∀ s : Y, ‖(skyRep s).2.2.1‖ ≤ 1 ∧ ‖(skyRep s).2.2.2‖ ≤ 1) ∧
        (∀ ab1 ab2 z, P1P1Same ab1 ab2 z (skyRep (skyPt ab1 ab2 z)).1
          (skyRep (skyPt ab1 ab2 z)).2.1 (skyRep (skyPt ab1 ab2 z)).2.2) ∧
        (∀ s : Y, skyPt (skyRep s).1 (skyRep s).2.1 (skyRep s).2.2 = s) ∧
        (∀ ab1 ab2 z ab1' ab2' z', P1P1Same ab1 ab2 z ab1' ab2' z' → skyPt ab1 ab2 z = skyPt ab1' ab2' z') ∧
        (∀ i, IsClosed (K_chart i)) ∧ (Set.univ ⊆ ⋃ i : ι, K_chart i) ∧
        (∀ j, IsClosed (K_chart_bar j)) ∧ (Set.univ ⊆ ⋃ j : ι, K_chart_bar j) ∧
        (p₀bar = p₀ → K_chart_bar = K_chart) ∧
        (∀ i s, s ∈ K_chart i →
          let r := skyRep s
          AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 r.1 r.2.1 r.2.2) i ∧
          (∃ v : H3ModQ,
            P1P1Same r.1 r.2.1 r.2.2 ((O p₀.1 p₀.2).modPatch i).1 ((O p₀.1 p₀.2).modPatch i).2 (v 0, v 1) ∧
            ((p₀, (0 : MPt)), v) ∈ F.base.labelledCore i)) ∧
        (∀ j s, s ∈ K_chart_bar j →
          let r := skyRep s
          AtlasInChart (O p₀bar.1 p₀bar.2).OY ((O p₀bar.1 p₀bar.2).Q 0 r.1 r.2.1 r.2.2) j ∧
          (∃ v : H3ModQ,
            P1P1Same r.1 r.2.1 r.2.2 ((O p₀bar.1 p₀bar.2).modPatch j).1 ((O p₀bar.1 p₀bar.2).modPatch j).2 (v 0, v 1) ∧
            ((p₀bar, (0 : MPt)), v) ∈ F.base.labelledCore j)) ∧
        (∀ (p_c : H1PassiveParameterV1 k), (p_c, (0 : MPt)) ∈ F.base.pointCore → ∀ (i : ι) (s₀ : Y),
          let r₀ := skyRep s₀
          AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 r₀.1 r₀.2.1 r₀.2.2) i →
          (∀ᶠ x : H1PassiveParameterV1 k × Y in 𝓝 (p_c, s₀),
            let r := skyRep x.2
            AtlasInChart (O x.1.1 x.1.2).OY ((O x.1.1 x.1.2).Q 0 r.1 r.2.1 r.2.2) i) ∧
          ContinuousAt (fun x : H1PassiveParameterV1 k × Y =>
            let r := skyRep x.2
            atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 r.1 r.2.1 r.2.2) i) (p_c, s₀)) ∧
        Continuous ψ_sky ∧ Continuous ψ_sky_bar ∧
        (∀ s : Y, ψ_sky_bar (ψ_sky s) = s ∧ ψ_sky (ψ_sky_bar s) = s) ∧
        (p₀bar = p₀ → J_aff_orig_bar = J_aff_orig → ψ_sky_bar = ψ_sky) ∧
        (∀ s : Y,
          let r := skyRep s; let rt := skyRep (ψ_sky s)
          AtlasMapsTo (Cf p₀).O (Cf p₀).phi (CfBar p₀).O (CfBar p₀).phi
            (J_aff_orig p₀).Vsrc (J_aff_orig p₀).f
            ((O p₀.1 p₀.2).Q 0 r.1 r.2.1 r.2.2)
            (conjAtlasPt ((O p₀bar.1 p₀bar.2).Q 0 rt.1 rt.2.1 rt.2.2))) ∧
        (∀ s : Y,
          let r := skyRep s; let rt := skyRep (ψ_sky_bar s)
          AtlasMapsTo (Cf p₀bar).O (Cf p₀bar).phi (CfBar p₀bar).O (CfBar p₀bar).phi
            (J_aff_orig_bar p₀bar).Vsrc (J_aff_orig_bar p₀bar).f
            ((O p₀bar.1 p₀bar.2).Q 0 r.1 r.2.1 r.2.2)
            (conjAtlasPt ((O p₀.1 p₀.2).Q 0 rt.1 rt.2.1 rt.2.2))) ∧
        (∀ (p_c : H1PassiveParameterV1 k),
          p_c ∈ Ω_m ∪ Ωbar_m → (p_c, (0 : MPt)) ∈ F.base.pointCore →
          ∀ (i₁ i₂ : ι) (K₁ K₂ W_ov : Set P9Pt),
            IsCompact K₁ → K₁ ⊆ cap p_c i₁ →
            IsCompact K₂ → K₂ ⊆ cap p_c i₂ →
            IsOpen W_ov →
            (∀ s : Y,
              let r := skyRep s
              AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 r.1 r.2.1 r.2.2) i₁ →
              AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 r.1 r.2.1 r.2.2) i₂ →
              atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 r.1 r.2.1 r.2.2) i₁ ∈ K₁ →
              atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 r.1 r.2.1 r.2.2) i₂ ∈ K₂ →
              atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 r.1 r.2.1 r.2.2) i₁ ∈ W_ov) →
            ∃ Ω_ov : Set (H1PassiveParameterV1 k),
              IsOpen Ω_ov ∧ p_c ∈ Ω_ov ∧ Ω_ov ⊆ Ω_m ∪ Ωbar_m ∧
              ∀ p ∈ Ω_ov, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
                AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ →
                AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) i₂ →
                atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ ∈ K₁ →
                atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₂ ∈ K₂ →
                atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) i₁ ∈ W_ov) ∧
        (∀ (p_c : H1PassiveParameterV1 k),
          p_c ∈ Ω_m ∪ Ωbar_m → (p_c, (0 : MPt)) ∈ F.base.pointCore →
          ∀ (i : ι) (s₀ : Y),
            let r₀ := skyRep s₀
            let y₀ := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 r₀.1 r₀.2.1 r₀.2.2) i
            AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 r₀.1 r₀.2.1 r₀.2.2) i →
            (∃ v : H3ModQ,
              P1P1Same r₀.1 r₀.2.1 r₀.2.2 ((O p_c.1 p_c.2).modPatch i).1 ((O p_c.1 p_c.2).modPatch i).2 (v 0, v 1) ∧
              ((p_c, (0 : MPt)), v) ∈ F.base.labelledCore i) →
            ∃ (c : α) (Ω_rt : Set (H1PassiveParameterV1 k)) (r_rt : ℝ),
              F.base.rootAtlas.index c = i ∧
              IsOpen Ω_rt ∧ p_c ∈ Ω_rt ∧ Ω_rt ⊆ Ω_m ∪ Ωbar_m ∧ 0 < r_rt ∧
              ∀ p ∈ Ω_rt, (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧
                ∀ q : H3ModQ,
                  AtlasInChart (O p.1 p.2).OY
                    ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 (q 0, q 1)) i →
                  atlasCoord (O p.1 p.2).phiY
                    ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 (q 0, q 1)) i ∈
                    Metric.ball y₀ r_rt →
                  q ∈ F.base.rootAtlas.V c))

end ProjectiveTwistorEinsteinGerms.Cards

end
