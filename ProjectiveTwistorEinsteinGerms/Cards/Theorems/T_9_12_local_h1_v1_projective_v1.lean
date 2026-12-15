module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_original_moving_parent_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- H.1 and H.4 on the chosen finite presentation of the original input.
At a point of the compact core in one of the four bounded sky charts,
test only labels whose activity approaches that point. Test the supplied
data locally in the total space, on actual overlaps in every valid
coordinate read. Only the bounded chart read needs a local bound for the
root and its inverse. The base factors live on the point space itself.
This supplies a single open parent for the whole core, with the original
operators on every slice, before any new comparison is constructed. -/
def T_9_12_local_h1_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites),
    let Q := fun s : H1PassivePointV1 k => O s.1.1 s.1.2
    let active := fun s (τ : P1P1Chart) (z : ℂ × ℂ) i =>
      AtlasInChart (Q s).OY ((Q s).Q s.2 τ.1 τ.2 z) i
    let disc := Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1
    let reads := fun (σ : P1P1Chart) (w : ℂ × ℂ) (τ : P1P1Chart) (z : ℂ × ℂ) =>
      (τ.1 ≠ σ.1 → z.1 ≠ 0) ∧ (τ.2 ≠ σ.2 → z.2 ≠ 0) ∧ p1p1Coord τ σ z = w
    let seen := fun σ i => {u : H1PassivePointV1 k × (ℂ × ℂ) |
      u.2 ∈ disc ∧ ∃ τ z, reads σ u.2 τ z ∧ active u.1 τ z i}
    let test := fun σ (u : H1PassivePointV1 k × (ℂ × ℂ)) i j l m (M : ℝ) =>
      ∀ τ z, reads σ u.2 τ z →
      active u.1 τ z i → active u.1 τ z j → active u.1 τ z l → active u.1 τ z m →
      let s := u.1
      let G := Q s
      let r := G.rootTrans i j s.2 τ.1 τ.2 z
      f1ContactToPhase (atlasCoord G.phiY (G.Q s.2 τ.1 τ.2 z) i) 1 ∈ G.O4Op i j l m ∧
      ((z,1) ∈ G.modDom s.2 i → τ = G.modPatch i →
        AnalyticAt ℂ (fun v : H1PassivePointV1 k × (ℂ × ℂ) =>
          (Q v.1).skyFrame v.1.2 i v.2) (s,z)) ∧
      AnalyticAt ℂ (fun v : H1PassivePointV1 k × (ℂ × ℂ) =>
        (Q v.1).rootTrans i j v.1.2 τ.1 τ.2 v.2) (s,z) ∧
      r ≠ 0 ∧ r ^ 2 = G.rootSquareId i j s.2 τ.1 τ.2 z ∧
      G.totalCanonCocycle i j s.2 τ.1 τ.2 z =
        G.rootSquareId i j s.2 τ.1 τ.2 z * G.baseCanonFactor i j s.2 ∧
      r * G.rootTrans j l s.2 τ.1 τ.2 z = G.rootTrans i l s.2 τ.1 τ.2 z ∧
      (∀ ν : P1P1Chart, (τ.1 ≠ ν.1 → z.1 ≠ 0) → (τ.2 ≠ ν.2 → z.2 ≠ 0) →
        r = G.rootTrans i j s.2 ν.1 ν.2 (p1p1Coord τ ν z) ∧
        G.rootSquareId i j s.2 τ.1 τ.2 z =
          G.rootSquareId i j s.2 ν.1 ν.2 (p1p1Coord τ ν z)) ∧
      (τ = σ → ‖r‖ ≤ M ∧ ‖r‖⁻¹ ≤ M)
    let base := fun s i j => AnalyticAt ℂ (fun v => (Q v).baseCanonFactor i j v.2) s ∧
      (Q s).baseCanonFactor i j s.2 ≠ 0 ∧
      ∀ l, (Q s).baseCanonFactor i j s.2 * (Q s).baseCanonFactor j l s.2 =
        (Q s).baseCanonFactor i l s.2
    (∀ σ, ∀ y ∈ F.base.pointCore ×ˢ disc, ∀ i j l m,
      y ∈ closure (seen σ i) → y ∈ closure (seen σ j) →
      y ∈ closure (seen σ l) → y ∈ closure (seen σ m) →
      ∃ M : ℝ, ∀ᶠ u in 𝓝 y, u.2 ∈ disc → test σ u i j l m M) →
    (∀ s ∈ F.base.pointCore, ∀ i j, ∀ᶠ v in 𝓝 s, base v i j) →
    let good := fun s : H1PassivePointV1 k =>
      ∀ᶠ u in 𝓝 s, ∃ Y : Set MPt, u.2 ∈ Y ∧ Thm912OperatorParentV1 (O u.1.1 u.1.2) Y
    ∃ P : Set (H1PassivePointV1 k), IsOpen P ∧ F.base.pointCore ⊆ P ∧ P ⊆ F.skyParent ∧
      (∀ p : H1PassiveParameterV1 k, Thm912OperatorParentV1 (O p.1 p.2) {x | (p,x) ∈ P}) ∧
      (∀ s ∈ P, good s) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ F.base.pointCore, Metric.ball s δ ⊆ P) ∧
      (∀ s ∈ F.base.pointCore, good s) ∧
      (∀ s ∈ sites, good s) ∧
      (∀ p ∈ a.retained ×ˢ Metric.closedBall (0 : ℂ) R, good (p,0)) ∧
      ∀ c s q, (s,q) ∈ F.base.rootCore c → good s

end ProjectiveTwistorEinsteinGerms.Cards
end
