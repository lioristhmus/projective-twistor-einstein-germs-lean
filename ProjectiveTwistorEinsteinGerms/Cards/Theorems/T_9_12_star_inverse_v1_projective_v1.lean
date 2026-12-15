module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_bounded_independent_family_relative_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_recharted_associators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_actual_leg_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 7000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.4 and J.6 at the marked sky. For any previously reserved
neighbourhood and the two arms of each chosen pair there, keep their
actual old inverse and both quantizers. Reserve the two cancellation
tests before taking a common finite star refinement. The new stars
still lie in the neighbourhoods for the original higher overlaps. -/
def T_9_12_star_inverse_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α γ Tag : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ] [Fintype Tag]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites),
    let P := H1PassiveParameterV1 k
    let Q := fun p : P => O p.1 p.2
    let z := fun p : P => (p,(0 : MPt))
    let X := P × SkySpinPoint
    let Sky : Set X := (a.retained ×ˢ Metric.closedBall (0 : ℂ) R) ×ˢ univ
    ∀ (label : Tag → α) (core parent : Tag → Set X) (read : Tag → X → Prop)
      (Δ : Tag → Set P) (D₀ D₁ D₂ D₃ : Tag → Set F1PhasePt)
      (G H : Tag → P → F1PhasePt → F1PhasePt) (A K : Tag → P → F1ZSym → F1ZSym),
    let idx := fun i => F.base.rootAtlas.index (label i)
    let old := fun i p (q : H3ModQ) =>
      let σ := (Q p).modPatch (idx i)
      (p,skySpinChart σ.1 σ.2 (q 0,q 1))
    let ray := fun i p (q : H3ModQ) => f1ContactToPhase (h912LegCoordV1 (Q p) (idx i) (q 0,q 1))
    let active := fun x : ↥Sky => {i : Tag // x.val ∈ core i}
    (∀ i, h912InverseEdgeV1 (Δ i) (D₀ i) (D₁ i) (D₂ i) (D₃ i) (G i) (H i) (A i) (K i)) →
    (∀ (x : ↥Sky) (i : Tag), x.val ∈ core i →
      ∃ q, (z x.val.1,q) ∈ F.base.rootCore (label i) ∧ old i x.val.1 q = x.val ∧
        x.val.1 ∈ Δ i ∧ ray i x.val.1 q 1 ∈ D₃ i) →
    (∀ (reserve : ↥Sky → (n : Fin 5) → (Fin n.val → Tag) → Set X),
      (∀ (x : ↥Sky) (n : Fin 5) (ts : Fin n.val → Tag), (∀ j, x.val ∈ core (ts j)) → reserve x n ts ∈ 𝓝 x.val) →
      ∃ (l : ℕ) (W₀ : Fin l → Set X) (tag : Fin l → Tag) (pt center : Fin l → ↥Sky),
        Sky ⊆ ⋃ b, W₀ b ∧
        ∀ b,
          let x := center b
          let star := h4ClosedStar W₀ b
          IsOpen (W₀ b) ∧ (pt b).val ∈ W₀ b ∩ core (tag b) ∧ IsCompact star ∧
          (∀ t, (star ∩ core t).Nonempty → x.val ∈ core t) ∧
          (∀ d, (closure (W₀ b) ∩ closure (W₀ d)).Nonempty →
            x.val ∈ core (tag d) ∧ closure (W₀ d) ⊆ star) ∧
          (∀ t, x.val ∈ core t → read t x.val ∧ star ⊆ parent t) ∧
          ∀ (n : Fin 5) (ts : Fin n.val → Tag), (∀ j, x.val ∈ core (ts j)) → star ⊆ reserve x n ts) →
    let Φ := fun i j => h912OldPhaseV1 Q (idx i) (idx j)
    let φ := fun i j => h912OldOpV1 Q (idx i) (idx j)
    let op := fun i j => h912RechartOpV1 (K i) (φ i j) (A j)
    let cone := fun i (Z : Set F1PhasePt) (y : X) =>
      ∃ q, old i y.1 q = y ∧ ∀ t : ℂ, t ≠ 0 → ray i y.1 q t ∈ Z
    let arm := fun i j (Ψ : P → F1PhasePt → F1PhasePt) (ψ : P → F1ZSym → F1ZSym)
        (Λ : Set P) (D Z N : Set F1PhasePt) =>
      ∃ J M X, IsOpen D ∧ f1IsConic D ∧ D ⊆ M ∧
        (∀ p ∈ Λ, ∀ u ∈ D, G i p u ∈ Z ∧ Ψ p u ∈ J ∧ G j p (Ψ p u) ∈ N ∧
          h912RechartPhaseV1 (H i) Ψ (G j) p (G i p u) = G j p (Ψ p u)) ∧
        h912RechartedEdgeV1 Λ X J M Z N (H i) Ψ (G j) (H j) (K i) ψ (A j) (K j)
    let Key := Σ x : ↥Sky, active x × active x
    ∀ (U : ↥Sky → Set X) (B B₁ B₂ : Key → Set P)
      (V W L M D D' Z₁ N₁ Z₂ N₂ : Key → Set F1PhasePt)
      (ψ : Key → P → F1ZSym → F1ZSym),
    (∀ x, U x ∈ 𝓝 x.val) →
    (∀ a : Key, let i := a.2.1.val
                let j := a.2.2.val
                h912InverseEdgeV1 (B a) (V a) (W a) (L a) (M a) (Φ i j) (Φ j i) (φ i j) (ψ a) ∧
                arm i j (Φ i j) (φ i j) (B₁ a) (D a) (Z₁ a) (N₁ a) ∧
                arm j i (Φ j i) (ψ a) (B₂ a) (D' a) (Z₂ a) (N₂ a) ∧
                ∀ y ∈ U a.1, y.1 ∈ B a ∧ y.1 ∈ B₁ a ∧ y.1 ∈ B₂ a ∧
                  cone i (D a ∩ M a) y ∧ cone j (D' a ∩ L a) y) →
    let hit := fun i (Z : Set F1PhasePt) (y : X) =>
      ∃ q, old i y.1 q = y ∧ ∀ t : ℂ, t ≠ 0 → G i y.1 (ray i y.1 q t) ∈ Z
    let both := fun (a : Key) (U' : Set X) =>
      let i := a.2.1.val
      let j := a.2.2.val
      let Xi := Z₁ a ∩ N₂ a
      let Xj := N₁ a ∩ Z₂ a
      let f := op i j
      let g := h912RechartOpV1 (K j) (ψ a) (A i)
      ∃ (Ω : Set P) (Zi Zj : Set F1PhasePt),
        IsOpen Ω ∧ Ω ⊆ B₁ a ∩ B₂ a ∧ Ω ⊆ B a ∧ Ω ⊆ Δ i ∧ Ω ⊆ Δ j ∧
        IsOpen Xi ∧ f1IsConic Xi ∧ IsOpen Xj ∧ f1IsConic Xj ∧
        IsOpen Zi ∧ f1IsConic Zi ∧ Zi ⊆ Xi ∧ Zi ⊆ D₂ i ∧
        IsOpen Zj ∧ f1IsConic Zj ∧ Zj ⊆ Xj ∧ Zj ⊆ D₂ j ∧
        (∀ y ∈ U', y.1 ∈ Ω ∧ hit i Zi y ∧ hit j Zj y ∧
          ∃ q, old i y.1 q = y ∧ ∀ t : ℂ, t ≠ 0 →
            let u := ray i y.1 q t
            let v := Φ i j y.1 u
            u ∈ D a ∩ M a ∧ v ∈ D' a ∩ L a ∧ Φ j i y.1 v = u ∧
              G i y.1 u ∈ Zi ∧ G j y.1 v ∈ Zj) ∧
        ∀ Γ : Set P, IsOpen Γ → Γ ⊆ Ω → ∀ m : ℤ,
          (∀ P' : P → F1ZSym, f4FamilyIsAnalytic m Γ Xi P' →
            h912SymbolEquationV1 m Γ Zi (fun p => f p (g p (P' p))) P') ∧
          ∀ Q' : P → F1ZSym, f4FamilyIsAnalytic m Γ Xj Q' →
            h912SymbolEquationV1 m Γ Zj (fun p => g p (f p (Q' p))) Q'
    ∃ U' : ↥Sky → Set X,
      (∀ x, IsOpen (U' x) ∧ x.val ∈ U' x ∧ U' x ⊆ U x ∧
        ∀ i j : active x, ∃ R, IsOpen R ∧ U' x ⊆ R ∧ R ⊆ U x ∧ both ⟨x,i,j⟩ R) ∧
      ∃ (l : ℕ) (W₀ : Fin l → Set X) (tag : Fin l → Tag) (pt center : Fin l → ↥Sky),
        Sky ⊆ ⋃ b, W₀ b ∧
        ∀ b,
          let x := center b
          let star := h4ClosedStar W₀ b
          IsOpen (W₀ b) ∧ (pt b).val ∈ W₀ b ∩ core (tag b) ∧ IsCompact star ∧
          (∀ t, (star ∩ core t).Nonempty → x.val ∈ core t) ∧
          (∀ d, (closure (W₀ b) ∩ closure (W₀ d)).Nonempty →
            x.val ∈ core (tag d) ∧ closure (W₀ d) ⊆ star) ∧
          (∀ t, x.val ∈ core t → read t x.val ∧ star ⊆ parent t) ∧ star ⊆ U' x

end ProjectiveTwistorEinsteinGerms.Cards
end
