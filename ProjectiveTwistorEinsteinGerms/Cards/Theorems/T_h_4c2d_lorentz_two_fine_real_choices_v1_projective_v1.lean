module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_fine_real_chart_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- H.1, H.4 and G.5. The graph condition at the original labelled
central skies gives one positive tolerance before either refinement is
chosen. Any two paired rooted operator refinements with this precision,
using the same family and cone flat, have a normalized comparison on a
common neighborhood of each overlap point and on its conjugate. This
includes the module and square equations and all active core pairs.
No mixed operator parents or preselected comparison units are required. -/
def T_h_4c2d_lorentz_two_fine_real_choices_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
      [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
      {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
      {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
      {sites : Set (H1PassivePointV1 k)}
      (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
      (K Ω₀ : Set (H1PassiveParameterV1 k)),
      IsOpen Ω₀ → Ω₀ ⊆ F.param → IsCompact K → K ⊆ Ω₀ →
      (∀ (i j : ι) (p : H1PassiveParameterV1 k) (v₁ v₂ : H3ModQ), p ∈ Ω₀ →
        ((p, (0 : MPt)), v₁) ∈ F.base.labelledCore i →
        ((p, (0 : MPt)), v₂) ∈ F.base.labelledCore j →
        let Q := O p.1 p.2
        let y₁ := atlasCoord Q.phiY (Q.Q 0 (Q.modPatch i).1 (Q.modPatch i).2 (v₁ 0,v₁ 1)) i
        let y₂ := atlasCoord Q.phiY (Q.Q 0 (Q.modPatch j).1 (Q.modPatch j).2 (v₂ 0,v₂ 1)) j
        (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
          (∀ m, ps m ∈ Ω₀ ∧ s m ∈ (O (ps m).1 (ps m).2).OY i j) ∧
          Filter.Tendsto ps Filter.atTop (nhds p) ∧
          Filter.Tendsto s Filter.atTop (nhds y₁) ∧
          Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i j (s m)) Filter.atTop (nhds y₂)) →
        y₁ ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y₁ = y₂) →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
          (Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)) {n₁ n₂ : ℕ}
          (A A' : H4FineRealChartV1 (k := k) (ι := ι) n₁)
          (B B' : H4FineRealChartV1 (k := k) (ι := ι) n₂),
          IsH4FineRealSideV1Projective F f₁ K Ω₀ ε Ω₁ A A' →
          IsH4FineRealSideV1Projective F f₁ K Ω₀ ε (h4ConjParamV1 ⁻¹' Ω₁) A' A →
          IsH4FineRealSideV1Projective F f₁ K Ω₀ ε Ω₂ B B' →
          IsH4FineRealSideV1Projective F f₁ K Ω₀ ε (h4ConjParamV1 ⁻¹' Ω₂) B' B →
          ∀ p₀ ∈ Ω₁ ∩ Ω₂, HasH4RealComparisonNearV1 O Ω₁ Ω₂ A A' B B' p₀

end ProjectiveTwistorEinsteinGerms.Cards

end
