module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- Analytic and coordinate tools for the central Lorentz sky geometry. -/
def T_h_4c2d_lorentz_family_central_b2_analytic_tools_v1 : Prop :=
  -- (1) Conic `h3Tube` shrinking for continuous homogeneous maps
  (∀ {k : ℕ}
    {Ω_in : Set (H1PassiveParameterV1 k)} {p₀ : H1PassiveParameterV1 k}
    {V_in : Set H3ModQ} {q₀ : H3ModQ} {rZ_in rTh_in : ℝ}
    {f : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt} {W : Set F1PhasePt},
    IsOpen Ω_in → p₀ ∈ Ω_in →
    IsOpen V_in → q₀ ∈ V_in → 0 < rZ_in → 0 < rTh_in →
    IsOpen W → f1IsConic W →
    ContinuousAt (fun x : H1PassiveParameterV1 k × F1PhasePt => f x.1 x.2)
      (p₀, (![0, q₀ 0, q₀ 1], ![1, 0, 0])) →
    (∀ p ∈ Ω_in, ∀ pt ∈ h3Tube V_in rZ_in rTh_in, ∀ c : ℂ, c ≠ 0 →
      f p (pt.1, c • pt.2) = ((f p pt).1, c • (f p pt).2)) →
    f p₀ (![0, q₀ 0, q₀ 1], ![1, 0, 0]) ∈ W →
    ∃ (Ω_s : Set (H1PassiveParameterV1 k)) (r_q r_z r_th : ℝ),
      IsOpen Ω_s ∧ p₀ ∈ Ω_s ∧ Ω_s ⊆ Ω_in ∧
      0 < r_q ∧ Metric.ball q₀ r_q ⊆ V_in ∧ 0 < r_z ∧ r_z ≤ rZ_in ∧ 0 < r_th ∧ r_th ≤ rTh_in ∧
      ∀ p ∈ Ω_s, Set.MapsTo (f p) (h3Tube (Metric.ball q₀ r_q) r_z r_th) W) ∧
  -- (2) Schwarz-reflection analyticity and `f1ContactSymplect` analyticity / homogeneity / 1-form
  ((∀ {k : ℕ} {Ω : Set (H1PassiveParameterV1 k)} {u₀ : P9Pt} {r : ℝ}
      {Φ_bar : H1PassiveParameterV1 k → P9Pt → P9Pt},
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => Φ_bar x.1 x.2)
        ((h4ConjParamV1 ⁻¹' Ω) ×ˢ Metric.ball u₀ r) →
      AnalyticOnNhd ℂ
        (fun x : H1PassiveParameterV1 k × P9Pt => conjVec (Φ_bar (h4ConjParamV1 x.1) (conjVec x.2)))
        (Ω ×ˢ Metric.ball (conjVec u₀) r)) ∧
    (∀ {k : ℕ} {Ω : Set (H1PassiveParameterV1 k)} {y₀ : P9Pt} {r : ℝ}
      {Φ : H1PassiveParameterV1 k → P9Pt → P9Pt} {c : H1PassiveParameterV1 k → P9Pt → ℂ},
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => Φ x.1 x.2) (Ω ×ˢ Metric.ball y₀ r) →
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => c x.1 x.2) (Ω ×ˢ Metric.ball y₀ r) →
      (∀ p ∈ Ω, ∀ y ∈ Metric.ball y₀ r, c p y ≠ 0) →
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => f1ContactSymplect (Φ x.1) (c x.1) x.2)
        (Ω ×ˢ h2ConicTube (p9ToH2Pt y₀) r)) ∧
    (∀ {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ} (q : F1PhasePt) (t : ℂ), t ≠ 0 →
      f1ContactSymplect Φ c (q.1, t • q.2) = ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2)) ∧
    (∀ {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ} {y₀ : P9Pt} {r : ℝ},
      DifferentiableOn ℂ Φ (Metric.ball y₀ r) →
      DifferentiableOn ℂ c (Metric.ball y₀ r) →
      (∀ y ∈ Metric.ball y₀ r, c y ≠ 0) →
      (∀ y ∈ Metric.ball y₀ r, ∀ v : P9Pt, p81ContactForm (Φ y) (fderiv ℂ Φ y v) = c y * p81ContactForm y v) →
      ∀ q ∈ h2ConicTube (p9ToH2Pt y₀) r, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (f1ContactSymplect Φ c q).2 a * (fderiv ℂ (f1ContactSymplect Φ c) q v).1 a =
          ∑ a : Fin 3, q.2 a * v.1 a)) ∧
  -- (3) Constant coordinate-symbol `f4FamilyIsAnalytic`
  (∀ {k : ℕ} (Ω : Set (H1PassiveParameterV1 k)) (U : Set F1PhasePt),
    IsOpen Ω → IsOpen U → f1IsConic U →
    ∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω U (fun _ : H1PassiveParameterV1 k => f1ZCoordY l)) ∧
  -- (4) Shrinking `H1ChosenStraighteningV1`
  (∀ {ι : Type} {O : IndependentOperatorTuple ι}
    {i : ι} {q0 : ℂ × ℂ} {V0 V : Set H3ModQ} {rZ0 rTh0 rZ rTh : ℝ}
    {phi_st : F1PhasePt → F1PhasePt} {straight : F1ZSym → F1ZSym} {iso isoInv : OpModSec → OpModSec},
    H1ChosenStraighteningV1 O 0 i q0 V0 rZ0 rTh0 phi_st straight iso isoInv →
    IsOpen V → IsPreconnected V → (![q0.1, q0.2] : H3ModQ) ∈ V →
    V ⊆ V0 → 0 < rZ → rZ ≤ rZ0 → 0 < rTh → rTh ≤ rTh0 →
    H1ChosenStraighteningV1 O 0 i q0 V rZ rTh phi_st straight iso isoInv) ∧
  (∀ (y : P9Pt) (t : ℂ), t ≠ 0 → f1PhaseToContact (f1ContactToPhase y t) = y) ∧
  (∀ {V : Set H3ModQ} {q : H3ModQ} {rZ rTh : ℝ} {t : ℂ},
    q ∈ V → 0 < rZ → 0 < rTh → t ≠ 0 →
    ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh)

end ProjectiveTwistorEinsteinGerms.Cards

end
