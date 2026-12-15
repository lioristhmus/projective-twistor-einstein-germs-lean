module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- H.1 on the supplied representative after a common finite refinement.
Use its actual fourfold domains at height one, module frames, relative roots
and base factors on open parents in the total parameter and point space.
One radius retains the full point core. Every slice on the intersection
works for the original operators, including nearby points and parameters.
No data of a new comparison or of a new choice of mark occur here. -/
def T_9_12_common_parent_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    (P₄ Pfr Pr Pb : Set (H1PassivePointV1 k)),
    let Q := fun s : H1PassivePointV1 k => O s.1.1 s.1.2
    let active := fun s (b c : Bool) (z : ℂ × ℂ) i =>
      AtlasInChart (Q s).OY ((Q s).Q s.2 b c z) i
    let parent := fun P => IsOpen P ∧ F.base.pointCore ⊆ P
    parent P₄ → parent Pfr → parent Pr → parent Pb →
    (∀ s ∈ P₄, ∀ b c z i j l m,
      active s b c z i → active s b c z j → active s b c z l → active s b c z m →
      f1ContactToPhase (atlasCoord (Q s).phiY ((Q s).Q s.2 b c z) i) 1 ∈
        (Q s).O4Op i j l m) →
    (∀ s ∈ Pfr, ∀ i z, (z,1) ∈ (Q s).modDom s.2 i →
      AnalyticAt ℂ (fun u : H1PassivePointV1 k × (ℂ × ℂ) =>
        (Q u.1).skyFrame u.1.2 i u.2) (s,z)) →
    (∀ s ∈ Pr, ∀ b c z i j, active s b c z i → active s b c z j →
      AnalyticAt ℂ (fun u : H1PassivePointV1 k × (ℂ × ℂ) =>
        (Q u.1).rootTrans i j u.1.2 b c u.2) (s,z) ∧
      (Q s).rootTrans i j s.2 b c z ≠ 0 ∧
      (Q s).rootTrans i j s.2 b c z ^ 2 = (Q s).rootSquareId i j s.2 b c z ∧
      (Q s).totalCanonCocycle i j s.2 b c z =
        (Q s).rootSquareId i j s.2 b c z * (Q s).baseCanonFactor i j s.2) →
    (∀ s ∈ Pr, ∀ b c z i j l,
      active s b c z i → active s b c z j → active s b c z l →
      (Q s).rootTrans i j s.2 b c z * (Q s).rootTrans j l s.2 b c z =
        (Q s).rootTrans i l s.2 b c z) →
    (∀ s ∈ Pr, ∀ i j (σ τ : P1P1Chart) (z : ℂ × ℂ),
      (σ.1 ≠ τ.1 → z.1 ≠ 0) → (σ.2 ≠ τ.2 → z.2 ≠ 0) →
      active s σ.1 σ.2 z i → active s σ.1 σ.2 z j →
      (Q s).rootTrans i j s.2 σ.1 σ.2 z =
        (Q s).rootTrans i j s.2 τ.1 τ.2 (p1p1Coord σ τ z) ∧
      (Q s).rootSquareId i j s.2 σ.1 σ.2 z =
        (Q s).rootSquareId i j s.2 τ.1 τ.2 (p1p1Coord σ τ z)) →
    (∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧
      ∀ s ∈ Pr, ∀ b c (z : ℂ × ℂ) i j, ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
        active s b c z i → active s b c z j →
        lo ≤ ‖(Q s).rootTrans i j s.2 b c z‖ ∧ ‖(Q s).rootTrans i j s.2 b c z‖ ≤ hi) →
    (∀ s ∈ Pb, ∀ i j, AnalyticAt ℂ (fun u => (Q u).baseCanonFactor i j u.2) s ∧
      (Q s).baseCanonFactor i j s.2 ≠ 0 ∧
      ∀ l, (Q s).baseCanonFactor i j s.2 * (Q s).baseCanonFactor j l s.2 =
        (Q s).baseCanonFactor i l s.2) →
    let P := F.skyParent ∩ P₄ ∩ Pfr ∩ Pr ∩ Pb
    let good := fun s : H1PassivePointV1 k =>
      ∀ᶠ u in 𝓝 s, ∃ Y : Set MPt, u.2 ∈ Y ∧ Thm912OperatorParentV1 (O u.1.1 u.1.2) Y
    IsOpen P ∧ F.base.pointCore ⊆ P ∧
    (∀ p : H1PassiveParameterV1 k, Thm912OperatorParentV1 (O p.1 p.2) {x | (p,x) ∈ P}) ∧
    (∀ s ∈ P, good s) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ F.base.pointCore, Metric.ball s δ ⊆ P) ∧
    (∀ s ∈ F.base.pointCore, good s) ∧
    (∀ s ∈ sites, good s) ∧
    (∀ p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R, good (p,0)) ∧
    ∀ c s q, (s,q) ∈ F.base.rootCore c → good s

end ProjectiveTwistorEinsteinGerms.Cards
end
