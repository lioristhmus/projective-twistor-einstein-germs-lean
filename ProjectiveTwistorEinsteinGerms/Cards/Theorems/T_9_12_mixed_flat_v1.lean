module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Metric
open scoped Matrix

/-- H.1 and H.4. Quantize the strict exchange and its inverse on a
standard tube whose phase image lies in the prescribed open cone.
The same operators act on every admissible restriction. All nearby
axes are retained at every nonzero height. For the other edge of
the comparison, a joint analytic contact family with nonvanishing
multiplier lifts to Liouville maps over its contact domain. -/
def T_9_12_mixed_flat_v1 : Prop :=
  (∀ {k : ℕ} (s₀ : H1PassiveParameterV1 k) (q₀ : H3ModQ),
    ‖q₀ 0‖ ≤ 1 → ‖q₀ 1‖ ≤ 1 →
    let E := H1PassiveParameterV1 k
    let Z := fun q : H3ModQ => (![0,q 0,0,0,q 1] : P9Pt)
    let A := fun q : H3ModQ => (![0,0,q 0,0,q 1] : P9Pt)
    let pt := fun q => f1ContactToPhase (A q)
    let J := fun x : P9Pt => ![x 0 + x 1 * x 2, -x 2, x 1, x 3, x 4]
    let L := fun x : P9Pt => ![x 0 + x 1 * x 2, x 2, -x 1, x 3, x 4]
    let ψ := fun _ : E => f1ContactSymplect J (fun _ => 1)
    let ξ := fun _ : E => f1ContactSymplect L (fun _ => 1)
    ∀ U : Set F1PhasePt, IsOpen U → f1IsConic U → pt q₀ 1 ∈ U →
    ∃ (Δ : Set E) (ρ a b : ℝ) (N L₀ W : Set F1PhasePt)
        (kQ kInv : E → F1ZSym → F1ZSym),
      let V := ball q₀ ρ
      let T := h3Tube V a b
      IsOpen Δ ∧ s₀ ∈ Δ ∧
      0 < ρ ∧ IsOpen V ∧ IsPreconnected V ∧ q₀ ∈ V ∧ 0 < a ∧ 0 < b ∧ N ⊆ U ∧
      h912InverseEdgeV1 Δ N T L₀ W ψ ξ kQ kInv ∧
      AnalyticOnNhd ℂ (fun u : E × F1PhasePt => ψ u.1 u.2) (Δ ×ˢ T) ∧
      AnalyticOnNhd ℂ (fun u : E × F1PhasePt => ξ u.1 u.2) (Δ ×ˢ N) ∧
      (∀ p ∈ Δ, ∀ x ∈ N, ψ p (ξ p x) = x) ∧
      h1ChosenStraighteningAxisV1 q₀ 1 ∈ W ∧
      (∃ (D : Set E) (r : ℝ), IsOpen D ∧ s₀ ∈ D ∧ 0 < r ∧
        ∀ p ∈ D, h1ChosenStraighteningLiouvilleV1 (ψ p)
          {x ∈ f1ConicSector | f1PhaseToContact x ∈ ball (Z q₀) r}) ∧
      W = T ∧ (∀ p ∈ Δ, L₀ = ψ p '' T) ∧
      (∀ p ∈ Δ, h1ChosenStraighteningLiouvilleV1 (ψ p) T ∧
        h1ChosenStraighteningLiouvilleV1 (ξ p) N) ∧
      ∀ q ∈ V, ∀ t : ℂ, t ≠ 0 →
        h1ChosenStraighteningAxisV1 q t ∈ W ∧ pt q t ∈ L₀ ∧
        ∀ p ∈ Δ, ψ p (h1ChosenStraighteningAxisV1 q t) = pt q t ∧
          ξ p (pt q t) = h1ChosenStraighteningAxisV1 q t) ∧
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (N : Set E) (Z : Set P9Pt) (Tgt : Set F1PhasePt)
    (f : E → P9Pt → P9Pt) (c : E → P9Pt → ℂ),
    AnalyticOnNhd ℂ (fun t : E × P9Pt => f t.1 t.2) (N ×ˢ Z) →
    AnalyticOnNhd ℂ (fun t : E × P9Pt => c t.1 t.2) (N ×ˢ Z) →
    (∀ s ∈ N, ∀ z ∈ Z, c s z ≠ 0 ∧ ∀ v : P9Pt,
      p81ContactForm (f s z) (fderiv ℂ (f s) z v) = c s z * p81ContactForm z v) →
    (∀ u ∈ Tgt, u.2 0 ≠ 0 ∧ f1PhaseToContact u ∈ Z) →
    ∀ s ∈ N, h1ChosenStraighteningLiouvilleV1 (f1ContactSymplect (f s) (c s)) Tgt

end ProjectiveTwistorEinsteinGerms.Cards
end
