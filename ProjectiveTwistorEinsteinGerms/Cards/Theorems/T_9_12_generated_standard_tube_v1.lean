module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_operator_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter Metric
open scoped Topology Matrix

/-- H.1 and J.6 on a chosen old angular patch. A family of contact
charts reading the old sky at the marked parameter admits a single
quantization on a common standard tube. Its inverse acts on a common
inner cone and on the full varying image in each fibre. Both the
angular ball and the tube are independent of the parameter. At the
mark this gives the phase and operator inputs for changing the
chosen module straightening, with the old angular coordinate fixed. -/
def T_9_12_generated_standard_tube_v1 : Prop :=
  ∀ {k : ℕ} {ι : Type} (O : IndependentOperatorTuple ι) (x : MPt)
    (i : ι) (w : ℂ × ℂ) (V : Set H3ModQ)
    (B : Set (H1PassiveParameterV1 k)) (μ₀ : H1PassiveParameterV1 k) (r : ℝ)
    (Φ ΦInv : H1PassiveParameterV1 k → P9Pt → P9Pt)
    (c : H1PassiveParameterV1 k → P9Pt → ℂ),
    let E := H1PassiveParameterV1 k
    let q₀ : H3ModQ := ![w.1,w.2]
    let Z := fun q : H3ModQ => (![0,q 0,0,0,q 1] : P9Pt)
    let σ := O.modPatch i
    let y := fun q : H3ModQ => atlasCoord O.phiY (O.Q x σ.1 σ.2 (q 0,q 1)) i
    let ψ := fun μ => f1ContactSymplect (Φ μ) (c μ)
    let χ := fun μ => f1ContactSymplect (ΦInv μ) (fun z => (c μ (ΦInv μ z))⁻¹)
    IsOpen B → μ₀ ∈ B → 0 < r →
    AnalyticOnNhd ℂ (fun u : E × P9Pt => Φ u.1 u.2) (B ×ˢ ball (Z q₀) r) →
    AnalyticOnNhd ℂ (fun u : E × P9Pt => ΦInv u.1 u.2) (B ×ˢ ball (Φ μ₀ (Z q₀)) r) →
    AnalyticOnNhd ℂ (fun u : E × P9Pt => c u.1 u.2) (B ×ˢ ball (Z q₀) r) →
    c μ₀ (Z q₀) ≠ 0 →
    (∀ μ ∈ B, ∀ u ∈ ball (Z q₀) r, ∀ v,
      p81ContactForm (Φ μ u) (fderiv ℂ (Φ μ) u v) = c μ u * p81ContactForm u v) →
    (∀ᶠ u : E × P9Pt in 𝓝 (μ₀,Z q₀), ΦInv u.1 (Φ u.1 u.2) = u.2) →
    (∀ᶠ u : E × P9Pt in 𝓝 (μ₀,Φ μ₀ (Z q₀)), Φ u.1 (ΦInv u.1 u.2) = u.2) →
    IsOpen (O.UOp i) → f1IsConic (O.UOp i) → IsOpen V → q₀ ∈ V →
    (∀ᶠ q in 𝓝 q₀, Φ μ₀ (Z q) = y q) →
    (∀ t : ℂ, t ≠ 0 → f1ContactToPhase (y q₀) t ∈ O.UOp i) →
    ∃ (Ω : Set E) (ρ a b : ℝ) (N L W : Set F1PhasePt)
      (kQ kInv : E → F1ZSym → F1ZSym),
      let V' := ball q₀ ρ
      let T := h3Tube V' a b
      IsOpen Ω ∧ μ₀ ∈ Ω ∧ Ω ⊆ B ∧
      0 < ρ ∧ IsOpen V' ∧ IsPreconnected V' ∧ q₀ ∈ V' ∧ V' ⊆ V ∧
      0 < a ∧ 0 < b ∧ N ⊆ O.UOp i ∧
      h912InverseEdgeV1 Ω N T L W ψ χ kQ kInv ∧
      AnalyticOnNhd ℂ (fun u : E × F1PhasePt => ψ u.1 u.2) (Ω ×ˢ T) ∧
      AnalyticOnNhd ℂ (fun u : E × F1PhasePt => χ u.1 u.2) (Ω ×ˢ N) ∧
      (∀ μ ∈ Ω, ∀ z ∈ N, ψ μ (χ μ z) = z) ∧
      (∀ (D : Set E) (X Y : Set F1PhasePt),
        IsOpen D → D ⊆ Ω → IsOpen X → f1IsConic X → X ⊆ T →
        IsOpen Y → f1IsConic Y → Y ⊆ N → (∀ μ ∈ D, MapsTo (χ μ) Y X) →
        H4JointAnalyticOpTransportV1 D X Y kInv) ∧
      (∀ t : ℂ, t ≠ 0 → h1ChosenStraighteningAxisV1 q₀ t ∈ W ∧
        f1ContactToPhase (y q₀) t ∈ L) ∧
      (∀ q ∈ V', Φ μ₀ (Z q) = y q) ∧
      (∀ p ∈ T ∩ h3Lambda0Set, ∃ t : ℂ, t ≠ 0 ∧
        ψ μ₀ p = f1ContactToPhase (y (h3BaseQ p)) t) ∧
      ∀ μ ∈ Ω,
        AnalyticOnNhd ℂ (ψ μ) T ∧
        (∀ p ∈ T, ∀ t : ℂ, t ≠ 0 → ψ μ (p.1,t • p.2) = ((ψ μ p).1,t • (ψ μ p).2)) ∧
        h1ChosenStraighteningLiouvilleV1 (ψ μ) T ∧
        (∀ q ∈ V', c μ (Z q) ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 →
          ψ μ (h1ChosenStraighteningAxisV1 q t) =
            f1ContactToPhase (Φ μ (Z q)) ((c μ (Z q))⁻¹ * t)) ∧
        f1IsSheafLocalOpMap (O.UOp i) T (kQ μ) (ψ μ) ∧
        ∃ K : H1ChosenStraighteningPhaseInverseV1 V' a b (ψ μ),
          K.inv = χ μ ∧ K.U = ψ μ '' T ∧ L ⊆ K.U ∧ K.U ⊆ N ∧ K.U ⊆ O.UOp i ∧
          ∃ I : H1ChosenStraighteningOperatorInverseV1 K (kQ μ), I.inv = kInv μ

end ProjectiveTwistorEinsteinGerms.Cards
end
