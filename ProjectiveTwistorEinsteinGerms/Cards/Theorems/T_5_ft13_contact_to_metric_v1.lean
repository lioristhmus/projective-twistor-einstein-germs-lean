module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_contact_to_metric_defs_v1

/-!
# Contact-to-Metric Class Identification (M2 Milestone, FT13)

Statement card bundling:
1. `ft13_homTaylorPoly_spec`
2. `ft13_contact_to_metric_of_primitives`
3. `FT14ContactToMetricSpec` (discharged directly from `ft13_contact_to_metric_of_c1_series`)
4. `ft14_symbol_obstruction_of_mk`
5. `ft14_symbol_record_of_mk`
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Set Filter
open scoped NNReal Topology BigOperators

def T_5_ft13_contact_to_metric_v1 : Prop :=
  -- (1) ft13_homTaylorPoly_spec
  (∀ {f : MPt → ℂ}, AnalyticAt ℂ f 0 → ∀ (d : ℕ),
    ctmHomTaylorPoly f d ∈ d5Hom d ∧
    (∀ x : MPt, MvPolynomial.eval x (ctmHomTaylorPoly f d) =
      ampTaylorCoeff (fun t : ℂ => f (t • x)) d) ∧
    (∀ x k : MPt, MvPolynomial.eval x (wRayD k (ctmHomTaylorPoly f (d + 1))) =
      ampTaylorCoeff (fun t : ℂ => fderiv ℂ f (t • x) k) d)) ∧
  -- (2) ft13_contact_to_metric_of_primitives
  (∀ {N m : ℕ}
    (trial next : GenerationStage (N + 1))
    {r_pt r_dir r₁ : ℝ}, 0 < r_pt → 1 < r_dir → 1 < r₁ → r₁ ≤ r_dir →
    (∀ i, JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => trial.graph i p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir)) →
    (∀ i, JetHolomorphicOn (N + 1) (fun p : MPt × K5Dir => next.graph i p.1 p.2)
      (ball (0 : MPt) r_pt ×ˢ ball (0 : K5Dir) r_dir)) →
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (trial.graph (false, false) x q) = ft2FlatScalar (false, false) x q) →
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ q : K5Dir,
      residue (N + 1) (next.graph (false, false) x q) = ft2FlatScalar (false, false) x q) →
    (∀ x ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      restriction N (next.graph (false, false) x q) = restriction N (trial.graph (false, false) x q)) →
    (∀ y ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun p : MPt × K5Dir => ft4GraphLift trial.graph ε (false, false) p.1 p.2)
        (trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false)) ε y)⁻¹ y q) = 0) →
    (∀ y ∈ ball (0 : MPt) r_pt, ∀ q ∈ ball (0 : K5Dir) r_dir,
      jetTrunc (N + 1) (fun ε => ft14LightStageEik
        (fun p : MPt × K5Dir => ft4GraphLift next.graph ε (false, false) p.1 p.2)
        (trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false)) ε y)⁻¹ y q) = 0) →
    ∀ (h : d5SymTF (m + 2)) (u00 u10 u01 : K5Dir → D5Poly),
    (∀ q ∈ ball (0 : K5Dir) r₁,
      u00 q ∈ d5Hom (m + 3) ∧ u10 q ∈ d5Hom (m + 3) ∧ u01 q ∈ d5Hom (m + 3)) →
    (∀ e : Index →₀ ℕ,
      AnalyticOnNhd ℂ (fun q => (u00 q).coeff e) (ball (0 : K5Dir) r₁) ∧
      AnalyticOnNhd ℂ (fun q => (u10 q).coeff e) (ball (0 : K5Dir) r₁) ∧
      AnalyticOnNhd ℂ (fun q => (u01 q).coeff e) (ball (0 : K5Dir) r₁)) →
    (∀ q ∈ ball (0 : K5Dir) r₁,
      let k := ft2RayDir (false, false) ![0, 0, q 0, 0, q 1]
      wRayD k (u00 q) = (1 / 2 : ℂ) • wTensorValue h.1 k) →
    (∀ x : MPt, ∀ ϱ ζ : ℂ, ‖ϱ‖ < r₁ → r₁⁻¹ < ‖ζ‖ → ‖ζ‖ < r₁ →
      ζ * (ampTaylorCoeff (fun t : ℂ =>
            jetCoeff (N + 1) (next.graph (true, false) (t • x) ![ϱ, ζ⁻¹]) (N + 1) -
              jetCoeff (N + 1) (trial.graph (true, false) (t • x) ![ϱ, ζ⁻¹]) (N + 1)) (m + 3) -
          MvPolynomial.eval x (u10 ![ϱ, ζ⁻¹])) =
        ampTaylorCoeff (fun t : ℂ =>
            jetCoeff (N + 1) (next.graph (false, false) (t • x) ![ϱ, ζ]) (N + 1) -
              jetCoeff (N + 1) (trial.graph (false, false) (t • x) ![ϱ, ζ]) (N + 1)) (m + 3) -
          MvPolynomial.eval x (u00 ![ϱ, ζ])) →
    (∀ x : MPt, ∀ ϱ ζ : ℂ, r₁⁻¹ < ‖ϱ‖ → ‖ϱ‖ < r₁ → ‖ζ‖ < r₁ →
      ϱ * (ampTaylorCoeff (fun t : ℂ =>
            jetCoeff (N + 1) (next.graph (false, true) (t • x) ![ϱ⁻¹, ζ]) (N + 1) -
              jetCoeff (N + 1) (trial.graph (false, true) (t • x) ![ϱ⁻¹, ζ]) (N + 1)) (m + 3) -
          MvPolynomial.eval x (u01 ![ϱ⁻¹, ζ])) =
        ampTaylorCoeff (fun t : ℂ =>
            jetCoeff (N + 1) (next.graph (false, false) (t • x) ![ϱ, ζ]) (N + 1) -
              jetCoeff (N + 1) (trial.graph (false, false) (t • x) ![ϱ, ζ]) (N + 1)) (m + 3) -
          MvPolynomial.eval x (u00 ![ϱ, ζ])) →
    let A_t := trialMetricOfGraph (fun e => ft4GraphLift trial.graph e (false, false))
    let A_n := trialMetricOfGraph (fun e => ft4GraphLift next.graph e (false, false))
    let δA : MPt → Matrix Index Index ℂ := fun x a b =>
      ampTaylorCoeff (fun ε => A_n ε x a b - A_t ε x a b) (N + 1)
    let δA_poly : D5Tensor := fun a b => ctmHomTaylorPoly (fun x => δA x a b) (m + 2)
    ∃ hmem : δA_poly ∈ d5SymTF (m + 2),
      (Submodule.Quotient.mk ⟨δA_poly, hmem⟩ : D5C (m + 2)) = Submodule.Quotient.mk h) ∧
  -- (3) FT14ContactToMetricSpec (= ft13_contact_to_metric_of_c1_series)
  FT14ContactToMetricSpec ∧
  -- (4) ft14_symbol_obstruction_of_mk
  (∀ {m : ℕ} (h : d5SymTF (m + 2)) {c : D5C (m + 2)} {q : D5Q (m + 2)},
    (Submodule.Quotient.mk h : D5C (m + 2)) = c →
    d5Obstruction (m + 2) c = q →
    ∃ hP_sch : d5SchoutenTF h.1 ∈ d5SymTF (m + 2 - 2),
      (Submodule.Quotient.mk ⟨d5SchoutenTF h.1, hP_sch⟩ : D5Q (m + 2)) = q) ∧
  -- (5) ft14_symbol_record_of_mk
  (∀ {m : ℕ} {T : D5Tensor} {c : D5C (m + 2)} (hmem : T ∈ d5SymTF (m + 2)),
    (Submodule.Quotient.mk ⟨T, hmem⟩ : D5C (m + 2)) = c →
    d5RecordFun m T = d5Record (m + 2) c)

end ProjectiveTwistorEinsteinGerms.Cards
