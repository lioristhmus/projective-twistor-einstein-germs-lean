module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_material_sky_flow

/-!
# Original physical family, Moser-flow, and material sky-branch definitions (Section 6.2, version 2)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1226–1277.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- One physical family, indexed by its original input and fixed presentation. -/
abbrev ConstructedPhysicalFamily :=
  (P : GenerationPresentation) → (k : ℕ) → (a : GenerationInput k) →
    IsGenerationInput a → CartanGenerationWitness k

/-- The constructed short rays and their initialized tractor transport retain
joint holomorphy on the same open flow domain. -/
def IsOriginalPhysicalFamily (Wfn : ConstructedPhysicalFamily) (Tb Tin : ℝ) : Prop :=
  ∀ P k (a : GenerationInput k) (ha : IsGenerationInput a),
    let W := Wfn P k a ha
    W.Tb = Tb ∧ W.Tin = Tin ∧ IsCartanGenerationWitness P a W ∧
    (∀ t : ℝ, 1 < t → t < Tin → IsCartanGenerationWitness P a {W with Tb := t}) ∧
    AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
      W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2)
      ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ flowDom W.chartRadius W.velocityBound W.timeRadius) ∧
    ∀ l m, AnalyticOnNhd ℂ (fun q : (GenerationParam k × ℂ) × (Point × Point × ℂ) =>
      W.parallelTractor q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2 l m)
      ((a.base ×ˢ Metric.ball (0 : ℂ) Tin) ×ˢ flowDom W.chartRadius W.velocityBound W.timeRadius)

/-- The prescribed real-time Moser flow at the parameter `p` on the chart domain `V`, for the
physical Hilbert forms of `W` at `p`, with the Moser maps `M i (p, ·)` and the multipliers
`μ i (p, ·)`. -/
def AN9MoserFlowAt {k : ℕ} (P : GenerationPresentation) (W : CartanGenerationWitness k)
    (p : GenerationParam k × ℂ) (V : Set P9Pt)
    (M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt)
    (μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ) : Prop :=
  ∃ (flow field : K5Chart → ℝ → P9Pt → P9Pt),
    ∀ i, ∀ z ∈ V,
      flow i 0 z = z ∧ P.toPhysical i (flow i 1 z) = M i (p, z) ∧
      (∀ v : P9Pt, generationHilbertFrameSign i *
        generationRayForms (W.ray p.1 p.2) i (M i (p, z))
          (fderiv ℂ (fun w => M i (p, w)) z v) = μ i (p, z) * k5AlphaCLM z v) ∧
      μ i (p, z) ≠ 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let u := flow i t z
        let physicalForm := fun w =>
          (generationHilbertFrameSign i • generationRayForms (W.ray p.1 p.2) i
            (P.toPhysical i w)).comp (fderiv ℂ (P.toPhysical i) w)
        let form := fun w => k5AlphaCLM w + (t : ℂ) • (physicalForm w - k5AlphaCLM w)
        P.fromPhysical i (P.toPhysical i u) = u ∧
        HasDerivAt (fun s => flow i s z) (field i t u) t ∧
        form u (field i t u) = 0 ∧
        ∀ v : P9Pt, form u v = 0 →
          formDeriv form u (field i t u) v = -(physicalForm u - k5AlphaCLM u) v

/-- **Moser supply** for original physical families. -/
def AN9MoserSupply (Tb Tin : ℝ) : Prop :=
  ∀ Wfn : ConstructedPhysicalFamily, IsOriginalPhysicalFamily Wfn Tb Tin →
    ∀ (P : GenerationPresentation), IsGenerationPresentation P →
      ∀ (k : ℕ) (a : GenerationInput k) (ha : IsGenerationInput a),
        ∃ (Ω : Set (GenerationParam k × ℂ)) (nR dR : ℝ)
          (M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt)
          (μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ),
          IsOpen Ω ∧ a.retained ×ˢ Metric.closedBall (0 : ℂ) Tb ⊆ Ω ∧
          Ω ⊆ a.base ×ˢ Metric.ball (0 : ℂ) Tin ∧ 0 < nR ∧ 1 < dR ∧
          (∀ i, AnalyticOnNhd ℂ (M i) (Ω ×ˢ k5Tube nR dR)) ∧
          (∀ i, AnalyticOnNhd ℂ (μ i) (Ω ×ˢ k5Tube nR dR)) ∧
          (∀ i, ∀ p ∈ Ω, ∀ z ∈ k5Tube nR dR ∩ k5Sky,
            M i (p, z) = generationFlatToPhysical z ∧
            fderiv ℂ (fun w => M i (p, w)) z = fderiv ℂ generationFlatToPhysical z) ∧
          ∀ p ∈ Ω, AN9MoserFlowAt P (Wfn P k a ha) p (k5Tube nR dR) M μ

/-- The frame of a witness as a family over `E = GenerationParam k × ℂ`. -/
def an9Frame {k : ℕ} (W : CartanGenerationWitness k) :
    (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ :=
  fun py => W.frame py.1.1 py.1.2 py.2

/-- The geodesics of a witness as a family over `E = GenerationParam k × ℂ`. -/
def an9Geodesic {k : ℕ} (W : CartanGenerationWitness k) :
    (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point :=
  fun q => W.geodesic q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2

end ProjectiveTwistorEinsteinGerms.Cards
