module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_family_uniform_defs_v1

/-!
# Family-Uniform Moser Graph Supply (Block I-A, Card A4)

Statement card asserting the family-uniform Moser scalar graph extension and whole-sky eikonal
vanishing on a precompact open subset `V' ⊆ closure V' ⊆ V`:
given `IsP59RepairPresentation P`, `IsFamilyUniformStageData` at stage `N` on `V`, and a nested
family-uniform contact atlas `S_next` at stage `N + 1` on `V` retaining lower-order independent
logarithms, produces uniform radii `(δ', r', r_pt, r_dir, ρ₀)` and a jointly `(p, x, q)`-holomorphic
cutoff Moser graph family `g_fin` satisfying `IsFamilyUniformGraphData` on `V'` together with
stage-`N` graph restriction on `ball 0 r_pt ×ˢ ball 0 r_dir`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Metric Set
open scoped Topology

def T_5_9_family_moser_graph_v1 : Prop :=
  ∀ {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {V V' : Set (GenerationParam k)} {δ R rPt rDir η δ_c r_c : ℝ}
    {S_prev : GenerationParam k → GenerationStage N × SourceStageReadout}
    {S_next : GenerationParam k → GenerationStage (N + 1)},
    IsP59RepairPresentation P →
    IsOpen V' → IsCompact (closure V') → closure V' ⊆ V →
    IsFamilyUniformStageData P a V δ R rPt rDir η S_prev →
    IsFamilyUniformContactData P V δ_c r_c S_next →
    δ_c ≤ δ → r_c ≤ R →
    (∀ p ∈ V, ∀ i j, P.independent i j → ∀ z ∈ (S_next p).overlap j i, ∀ t ≤ N,
      (S_next p).logCoeff i j t z = (S_prev p).1.logCoeff i j t z) →
    ∃ (δ' r' : ℝ)
      (g_fin : GenerationParam k → K5Chart → MPt → K5Dir → JetAlgebra (N + 1))
      (r_pt r_dir ρ₀ : ℝ),
      0 < δ' ∧ δ' ≤ δ_c ∧ 1 < r' ∧ r' ≤ r_c ∧ r_pt ≤ rPt ∧ r_dir = r' ∧
      let S' : GenerationParam k → GenerationStage (N + 1) := fun p =>
        { S_next p with
          chart := fun _ => k5Tube δ' r'
          overlap := supplementTubeOverlap δ' r'
          graph := g_fin p }
      IsFamilyUniformGraphData P V' δ' r' r_pt r_dir ρ₀ S' ∧
      ∀ p ∈ V', ∀ x ∈ Metric.ball (0 : MPt) r_pt, ∀ i : K5Chart, ∀ q ∈ Metric.ball (0 : K5Dir) r_dir,
        restriction N (g_fin p i x q) = (S_prev p).1.graph i x q

end ProjectiveTwistorEinsteinGerms.Cards
