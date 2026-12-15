module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_moving_module_chart_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

/-- H.4, J.6. Pull the original root patches back along any continuous
marking at the centre. For finitely many readings at each sky point,
the inverse image boxes give one common open product inside any prescribed
neighbourhood. Every point of that product lifts in each prescribed window.
A tagged refinement available for arbitrary neighbourhoods then keeps
these readings on the entire closed stars, with its original local laws.
For a moving family, shrink near a closed locus so every subset meeting
that locus projects into a single tile of the same open cover. -/
def T_9_12_readout_reserve_v1_projective_v1 : Prop :=
  (∀ {k : ℕ} {ι V E U C α γ : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype γ]
    {a : GenerationInput k} {Tin R : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := γ) a Tin R D L O sites)
    {P : Type} [TopologicalSpace P] (z : P → H1PassivePointV1 k) (p : P) (c : α),
    let patch := fun s => (O (z s).1.1 (z s).1.2).modPatch (F.base.rootAtlas.index c)
    ContinuousAt z p → z p ∈ F.base.rootAtlas.X c →
      ∀ᶠ s in 𝓝 p, patch s = patch p) ∧
  (∀ {P : Type} [TopologicalSpace P],
    let X := P × SkySpinPoint
    ∀ (K : Set X) (I : ↥K → Type) [∀ x, Finite (I x)]
      (patch : ∀ x, I x → P → Bool × Bool)
      (χ : ∀ x, I x → P → H3ModQ → H3ModQ)
      (Δ' : ∀ x, I x → Set P) (Z' Y : ∀ x, I x → Set H3ModQ)
      (w₀ : ∀ x, I x → H3ModQ),
    let old := fun x (i : I x) p (q : H3ModQ) =>
      skySpinChart (patch x i p).1 (patch x i p).2 (q 0,q 1)
    let box := fun x (i : I x) (Δ : Set P) (V : Set H3ModQ) =>
      IsOpen Δ ∧ x.val.1 ∈ Δ ∧ Δ ⊆ Δ' x i ∧ IsOpen V ∧
        χ x i x.val.1 (w₀ x i) ∈ V ∧ V ⊆ Y x i ∧ ∀ p ∈ Δ, V ⊆ χ x i p '' Z' x i
    (∀ (x : ↥K) (i : I x), ∀ᶠ p in 𝓝 x.val.1, patch x i p = patch x i x.val.1) →
    (∀ x i, old x i x.val.1 (χ x i x.val.1 (w₀ x i)) = x.val.2) →
    (∀ x i, ∃ Δ V, box x i Δ V) →
    let valid := fun (x : ↥K) (y : X) => ∀ i : I x,
      patch x i y.1 = patch x i x.val.1 ∧ y.1 ∈ Δ' x i ∧
      ∃ w ∈ Z' x i, χ x i y.1 w ∈ Y x i ∧ old x i y.1 (χ x i y.1 w) = y.2
    ∀ N : ↥K → Set X, (∀ x, N x ∈ 𝓝 x.val) →
    ∃ (A : ↥K → Set P) (B : ↥K → Set SkySpinPoint),
      let U₀ := fun x => A x ×ˢ B x
      (∀ x, U₀ x ∈ 𝓝 x.val) ∧
      (∀ x, IsOpen (A x) ∧ IsOpen (B x) ∧ U₀ x ⊆ N x ∧
        (∀ i, ∃ Δ V, box x i Δ V ∧ A x ⊆ Δ ∧ B x ⊆ old x i x.val.1 '' V) ∧
        ∀ y ∈ U₀ x, valid x y) ∧
      ∀ {Tag : Type} (core parent : Tag → Set X) (read : Tag → X → Prop)
        (law : ↥K → Set X → Prop),
      let tiles := fun (D U : ↥K → Set X) (l : ℕ) (W : Fin l → Set X)
          (tag : Fin l → Tag) (pt center : Fin l → ↥K) =>
        (∀ x, IsOpen (U x) ∧ x.val ∈ U x ∧ U x ⊆ D x ∧ law x (U x)) ∧
        K ⊆ ⋃ b, W b ∧
        ∀ b, let x := center b
             let star := h4ClosedStar W b
             IsOpen (W b) ∧ (pt b).val ∈ W b ∩ core (tag b) ∧ IsCompact star ∧
             (∀ t, (star ∩ core t).Nonempty → x.val ∈ core t) ∧
             (∀ d, (closure (W b) ∩ closure (W d)).Nonempty →
               x.val ∈ core (tag d) ∧ closure (W d) ⊆ star) ∧
             (∀ t, x.val ∈ core t → read t x.val ∧ star ⊆ parent t) ∧ star ⊆ U x
      (∀ D : ↥K → Set X, (∀ x, D x ∈ 𝓝 x.val) → ∃ U l W tag pt center, tiles D U l W tag pt center) →
      ∃ U l W tag pt center, tiles U₀ U l W tag pt center ∧
        ∀ b, ∀ y ∈ h4ClosedStar W b, valid (center b) y) ∧
  ∀ {S X J : Type} [TopologicalSpace S] [TopologicalSpace X]
    (π : S → X) (Z B : Set S) (K : Set X) (W : J → Set X),
    Continuous π → IsClosed Z → MapsTo π (B ∩ Z) K →
    K ⊆ ⋃ b, W b → (∀ b, IsOpen (W b)) →
    ∀ Pv : ↥B → Set S, (∀ y, Pv y ∈ 𝓝 y.val) →
    ∃ V : ↥B → Set S, ∀ y, IsOpen (V y) ∧ y.val ∈ V y ∧ V y ⊆ Pv y ∧
      ∀ A ⊆ V y, (A ∩ Z).Nonempty → y.val ∈ Z ∧ ∃ b, MapsTo π A (W b)

end ProjectiveTwistorEinsteinGerms.Cards
end
