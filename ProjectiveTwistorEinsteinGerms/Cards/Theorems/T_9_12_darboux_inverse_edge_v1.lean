module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_12_local_operator_edges_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- H.2 for a joint contact chart from the old coordinates to a Darboux
slice. One pair of operators works for every smaller open parameter set
and every admissible conic restriction. Its pullback kQ goes from the slice
to the old chart and kInv goes back. Both joint phase maps are analytic.
All nonzero scales of the chosen point and its image are retained. -/
def T_9_12_darboux_inverse_edge_v1 : Prop :=
  ∀ {k : ℕ} (Ω_μ : Set (H1PassiveParameterV1 k)) (μ₀ : H1PassiveParameterV1 k)
      (y₀' : P9Pt) (r₀ : ℝ)
      (Φ ΦInv : H1PassiveParameterV1 k → P9Pt → P9Pt)
      (c : H1PassiveParameterV1 k → P9Pt → ℂ),
      IsOpen Ω_μ → μ₀ ∈ Ω_μ → 0 < r₀ →
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => Φ p.1 p.2)
        (Ω_μ ×ˢ Metric.ball y₀' r₀) →
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => ΦInv p.1 p.2)
        (Ω_μ ×ˢ Metric.ball (Φ μ₀ y₀') r₀) →
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => c p.1 p.2)
        (Ω_μ ×ˢ Metric.ball y₀' r₀) →
      c μ₀ y₀' ≠ 0 →
      (∀ μ ∈ Ω_μ, ∀ y ∈ Metric.ball y₀' r₀, ∀ v : P9Pt,
        p81ContactForm (Φ μ y) (fderiv ℂ (Φ μ) y v) = c μ y * p81ContactForm y v) →
      (∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ₀, y₀'), ΦInv p.1 (Φ p.1 p.2) = p.2) →
      (∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ₀, Φ μ₀ y₀'), Φ p.1 (ΦInv p.1 p.2) = p.2) →
      ∃ (Ω' : Set (H1PassiveParameterV1 k)) (r_in r_src_in : ℝ)
        (U_src U_tgt U_rev U_inv : Set F1PhasePt)
        (kQ kInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
        let Φ_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
          fun μ => f1ContactSymplect (Φ μ) (c μ)
        let ΦInv_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
          fun μ => f1ContactSymplect (ΦInv μ) (fun z => (c μ (ΦInv μ z))⁻¹)
        IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω_μ ∧
        0 < r_in ∧ r_in ≤ r₀ ∧ 0 < r_src_in ∧ r_src_in ≤ r₀ ∧
        U_src ⊆ h2ConicTube (p9ToH2Pt (Φ μ₀ y₀')) r₀ ∧
        U_tgt ⊆ h2ConicTube (p9ToH2Pt y₀') r₀ ∧
        h2ConicTube (p9ToH2Pt (Φ μ₀ y₀')) r_src_in ⊆ U_rev ∧
        h2ConicTube (p9ToH2Pt y₀') r_in ⊆ U_inv ∧
        h912InverseEdgeV1 Ω' U_src U_tgt U_rev U_inv Φ_sym ΦInv_sym kQ kInv ∧
        (∀ μ ∈ Ω', ∀ z ∈ U_rev, Φ_sym μ (ΦInv_sym μ z) = z) ∧
        AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt => Φ_sym u.1 u.2) (Ω' ×ˢ U_tgt) ∧
        AnalyticOnNhd ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt => ΦInv_sym u.1 u.2) (Ω' ×ˢ U_rev) ∧
        (∀ q ∈ U_tgt, q.2 0 ≠ 0 ∧ f1PhaseToContact q ∈ Metric.ball y₀' r₀ ∧
          f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q) ∧
        ∀ d : ℂ, d ≠ 0 →
          f1ContactToPhase y₀' d ∈ U_inv ∧
          f1ContactToPhase (Φ μ₀ y₀') d ∈ U_rev ∧
          ∀ p ∈ Ω',
            let z := f1ContactToPhase (Φ p y₀') ((c p y₀')⁻¹ * d)
            Φ_sym p (f1ContactToPhase y₀' d) = z ∧ z ∈ U_rev ∧
            ΦInv_sym p z = f1ContactToPhase y₀' d

end ProjectiveTwistorEinsteinGerms.Cards
end
