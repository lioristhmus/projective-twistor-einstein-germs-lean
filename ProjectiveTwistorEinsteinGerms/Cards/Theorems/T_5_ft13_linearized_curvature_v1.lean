module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_lin_curv_defs_v1

/-!
# Linearized Curvature, Conformal Shifts, Linearized Record, and Contracted Bianchi (FT13)

Statement card bundling the 9 theorems from `FT13LinearizedCurvature`:
1. `ft13_linearized_curvature_shift`
2. `ft13_conformal_metric_shift`
3. `ft13_pure_conformal_curvature_shift`
4. `ft13_quadratic_conformal_shift`
5. `ft13_linearized_riemannJet_shift`
6. `ft13_linearized_record_shift`
7. `ft13_conformal_record_invariance`
8. `ft13_actual_contracted_bianchi`
9. `ft13_contracted_bianchi_const_trace`
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature Amplitude
open ActualMetricCovariantSlotCommutator ActualFullRiemannJets
open Metric Matrix Set Filter
open scoped Topology BigOperators

def T_5_ft13_linearized_curvature_v1 : Prop :=
  -- (1) ft13_linearized_curvature_shift
  (∀ {U : Set MPt}, IsOpen U → ∀ {N : ℕ} {g₁ g₂ : ℂ → MetricField},
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, x)) →
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, x)) →
    (∀ x ∈ U, g₁ 0 x = FixedTangent.metric) →
    (∀ x ∈ U, ∀ a b, jetTrunc N (fun ε => g₂ ε x a b) = jetTrunc N (fun ε => g₁ ε x a b)) →
    let h : MetricField := fun x a b => ampTaylorCoeff (fun ε => g₂ ε x a b - g₁ ε x a b) (N + 1)
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun y => h y a b) x) ∧
    (∀ x ∈ U, ∀ a b c d,
      jetTrunc N (fun ε => curvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c d) =
        jetTrunc N (fun ε => curvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c d) ∧
      ampTaylorCoeff (fun ε =>
        curvature (g₂ ε) (ordinaryMetricInverse (g₂ ε)) x a b c d -
          curvature (g₁ ε) (ordinaryMetricInverse (g₁ ε)) x a b c d) (N + 1) =
        CoordinateCurvature.linear (metricSecond h x) a b c d) ∧
    (∀ x ∈ U, ∀ b c,
      jetTrunc N (fun ε => generationRicci (g₂ ε) x b c) =
        jetTrunc N (fun ε => generationRicci (g₁ ε) x b c) ∧
      ampTaylorCoeff (fun ε => generationRicci (g₂ ε) x b c - generationRicci (g₁ ε) x b c) (N + 1) =
        ft13LinRicci h x b c) ∧
    (∀ x ∈ U,
      jetTrunc N (fun ε => generationEinsteinTrace (g₂ ε) x) =
        jetTrunc N (fun ε => generationEinsteinTrace (g₁ ε) x) ∧
      ampTaylorCoeff (fun ε => generationEinsteinTrace (g₂ ε) x - generationEinsteinTrace (g₁ ε) x) (N + 1) =
        ft13LinEinsteinTrace h x) ∧
    (∀ x ∈ U, ∀ b c,
      jetTrunc N (fun ε => generationTraceFreeSchouten (g₂ ε) x b c) =
        jetTrunc N (fun ε => generationTraceFreeSchouten (g₁ ε) x b c) ∧
      ampTaylorCoeff (fun ε =>
        generationTraceFreeSchouten (g₂ ε) x b c - generationTraceFreeSchouten (g₁ ε) x b c) (N + 1) =
        ft13LinSchoutenTF h x b c) ∧
    ((0 : MPt) ∈ U → ∀ (m : ℕ) (h_poly : D5Tensor),
      (∀ a b x, MvPolynomial.eval x (h_poly a b) = ampTaylorCoeff (fun t : ℂ => h (t • x) a b) (m + 2)) →
      ∀ b c x, ampTaylorCoeff (fun t : ℂ => ft13LinSchoutenTF h (t • x) b c) m =
        MvPolynomial.eval x (d5SchoutenTF h_poly b c))) ∧
  -- (2) ft13_conformal_metric_shift
  (∀ {U : Set MPt} {N : ℕ} {d₁ d₂ : ℂ → MPt → ℂ} {A₁ A₂ : ℂ → MetricField},
    (∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₁ p.1 p.2) (0, x)) →
    (∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₂ p.1 p.2) (0, x)) →
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => A₁ p.1 p.2 a b) (0, x)) →
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => A₂ p.1 p.2 a b) (0, x)) →
    (∀ x ∈ U, d₁ 0 x = 1) →
    (∀ x ∈ U, A₁ 0 x = FixedTangent.metric) →
    (∀ x ∈ U, jetTrunc N (fun ε => d₂ ε x) = jetTrunc N (fun ε => d₁ ε x)) →
    (∀ x ∈ U, ∀ a b, jetTrunc N (fun ε => A₂ ε x a b) = jetTrunc N (fun ε => A₁ ε x a b)) →
    let g₁ : ℂ → MetricField := fun ε x => (d₁ ε x ^ 2)⁻¹ • A₁ ε x
    let g₂ : ℂ → MetricField := fun ε x => (d₂ ε x ^ 2)⁻¹ • A₂ ε x
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, x)) ∧
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, x)) ∧
    (∀ x ∈ U, g₁ 0 x = FixedTangent.metric) ∧
    (∀ x ∈ U, ∀ a b, jetTrunc N (fun ε => g₂ ε x a b) = jetTrunc N (fun ε => g₁ ε x a b)) ∧
    (∀ x ∈ U, ∀ a b, ampTaylorCoeff (fun ε => g₂ ε x a b - g₁ ε x a b) (N + 1) =
      ampTaylorCoeff (fun ε => A₂ ε x a b - A₁ ε x a b) (N + 1) -
        2 * ampTaylorCoeff (fun ε => d₂ ε x - d₁ ε x) (N + 1) * FixedTangent.metric a b)) ∧
  -- (3) ft13_pure_conformal_curvature_shift
  (∀ {U : Set MPt}, IsOpen U → ∀ {N : ℕ} {d₁ : ℂ → MPt → ℂ} {f : MPt → ℂ} {A : ℂ → MetricField},
    (∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₁ p.1 p.2) (0, x)) →
    (∀ x ∈ U, AnalyticAt ℂ f x) →
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 a b) (0, x)) →
    (∀ x ∈ U, d₁ 0 x = 1) →
    (∀ x ∈ U, A 0 x = FixedTangent.metric) →
    let d₂ : ℂ → MPt → ℂ := fun ε x => d₁ ε x + ε ^ (N + 1) * f x
    let g₁ : ℂ → MetricField := fun ε x => (d₁ ε x ^ 2)⁻¹ • A ε x
    let g₂ : ℂ → MetricField := fun ε x => (d₂ ε x ^ 2)⁻¹ • A ε x
    (∀ x ∈ U, ∀ b c,
      jetTrunc N (fun ε => generationTraceFreeSchouten (g₂ ε) x b c) =
        jetTrunc N (fun ε => generationTraceFreeSchouten (g₁ ε) x b c) ∧
      ampTaylorCoeff (fun ε =>
        generationTraceFreeSchouten (g₂ ε) x b c - generationTraceFreeSchouten (g₁ ε) x b c) (N + 1) =
        coordPartial b (coordPartial c f) x -
          (1 / 4 : ℂ) * (∑ a : Index, ∑ d : Index,
            FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x) *
            FixedTangent.metric b c) ∧
    (∀ x ∈ U,
      jetTrunc N (fun ε => generationEinsteinTrace (g₂ ε) x) =
        jetTrunc N (fun ε => generationEinsteinTrace (g₁ ε) x) ∧
      ampTaylorCoeff (fun ε =>
        generationEinsteinTrace (g₂ ε) x - generationEinsteinTrace (g₁ ε) x) (N + 1) =
        (3 / 2 : ℂ) * ∑ a : Index, ∑ d : Index,
          FixedTangent.metricInverse a d * coordPartial a (coordPartial d f) x)) ∧
  -- (4) ft13_quadratic_conformal_shift
  (∀ {U : Set MPt}, IsOpen U → ∀ {N : ℕ} {d₁ : ℂ → MPt → ℂ} {A : ℂ → MetricField} (c : ℂ),
    (∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₁ p.1 p.2) (0, x)) →
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => A p.1 p.2 a b) (0, x)) →
    (∀ x ∈ U, d₁ 0 x = 1) →
    (∀ x ∈ U, A 0 x = FixedTangent.metric) →
    let d₂ : ℂ → MPt → ℂ := fun ε x => d₁ ε x + ε ^ (N + 1) * (c * metricPair FixedTangent.metric x x)
    let g₁ : ℂ → MetricField := fun ε x => (d₁ ε x ^ 2)⁻¹ • A ε x
    let g₂ : ℂ → MetricField := fun ε x => (d₂ ε x ^ 2)⁻¹ • A ε x
    (∀ x ∈ U, ∀ b c₁,
      jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g₂ ε) x b c₁) =
        jetTrunc (N + 1) (fun ε => generationTraceFreeSchouten (g₁ ε) x b c₁)) ∧
    (∀ x ∈ U,
      jetTrunc N (fun ε => generationEinsteinTrace (g₂ ε) x) =
        jetTrunc N (fun ε => generationEinsteinTrace (g₁ ε) x) ∧
      ampTaylorCoeff (fun ε =>
        generationEinsteinTrace (g₂ ε) x - generationEinsteinTrace (g₁ ε) x) (N + 1) = 12 * c)) ∧
  -- (5) ft13_linearized_riemannJet_shift
  (∀ {U : Set MPt}, IsOpen U → ∀ {N : ℕ} {g₁ g₂ : ℂ → MetricField},
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, x)) →
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, x)) →
    (∀ x ∈ U, g₁ 0 x = FixedTangent.metric) →
    (∀ x ∈ U, ∀ a b, jetTrunc N (fun ε => g₂ ε x a b) = jetTrunc N (fun ε => g₁ ε x a b)) →
    let h : MetricField := fun x a b => ampTaylorCoeff (fun ε => g₂ ε x a b - g₁ ε x a b) (N + 1)
    ∀ (r : ℕ) (x : MPt), x ∈ U → ∀ (v : CoordinateCovariantJets.Slots r → Index),
      riemannJet (g₁ 0) r x v = 0 ∧
      jetTrunc N (fun ε => riemannJet (g₂ ε) r x v) =
        jetTrunc N (fun ε => riemannJet (g₁ ε) r x v) ∧
      ampTaylorCoeff (fun ε => riemannJet (g₂ ε) r x v - riemannJet (g₁ ε) r x v) (N + 1) =
        ft13IterCoordPartial (List.ofFn (fun i : Fin r => v (.inl i)))
          (fun y => CoordinateCurvature.linear (metricSecond h y)
            (v (.inr 0)) (v (.inr 1)) (v (.inr 2)) (v (.inr 3))) x) ∧
  -- (6) ft13_linearized_record_shift
  (∀ {U : Set MPt}, IsOpen U → (0 : MPt) ∈ U → ∀ {N : ℕ} {g₁ g₂ : ℂ → MetricField},
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₁ p.1 p.2 a b) (0, x)) →
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g₂ p.1 p.2 a b) (0, x)) →
    (∀ x ∈ U, g₁ 0 x = FixedTangent.metric) →
    (∀ x ∈ U, ∀ a b, jetTrunc N (fun ε => g₂ ε x a b) = jetTrunc N (fun ε => g₁ ε x a b)) →
    ∀ (Λ₁ Λ₂ : ℂ → ℂ) (r : ℕ) (h_poly : D5Tensor),
    (∀ a b x, MvPolynomial.eval x (h_poly a b) =
      ampTaylorCoeff (fun t : ℂ => ampTaylorCoeff (fun ε => g₂ ε (t • x) a b - g₁ ε (t • x) a b) (N + 1)) (r + 2)) →
    ∀ a₁ j : ℕ,
      (jetTrunc N (fun ε => residuePlusComp r (germPlusRecord (Λ₂ ε) (g₂ ε) r) a₁ j) =
        jetTrunc N (fun ε => residuePlusComp r (germPlusRecord (Λ₁ ε) (g₁ ε) r) a₁ j) ∧
       ampTaylorCoeff (fun ε =>
        residuePlusComp r (germPlusRecord (Λ₂ ε) (g₂ ε) r) a₁ j -
          residuePlusComp r (germPlusRecord (Λ₁ ε) (g₁ ε) r) a₁ j) (N + 1) =
        residuePlusComp r (d5RecordFun r h_poly).1 a₁ j) ∧
      (jetTrunc N (fun ε => residueMinusComp r (germMinusRecord (Λ₂ ε) (g₂ ε) r) a₁ j) =
        jetTrunc N (fun ε => residueMinusComp r (germMinusRecord (Λ₁ ε) (g₁ ε) r) a₁ j) ∧
       ampTaylorCoeff (fun ε =>
        residueMinusComp r (germMinusRecord (Λ₂ ε) (g₂ ε) r) a₁ j -
          residueMinusComp r (germMinusRecord (Λ₁ ε) (g₁ ε) r) a₁ j) (N + 1) =
        residueMinusComp r (d5RecordFun r h_poly).2 a₁ j)) ∧
  -- (7) ft13_conformal_record_invariance
  (∀ {U : Set MPt}, IsOpen U → (0 : MPt) ∈ U → ∀ {N : ℕ}
    {d₁ d₂ : ℂ → MPt → ℂ} {A₁ A₂ : ℂ → MetricField},
    (∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₁ p.1 p.2) (0, x)) →
    (∀ x ∈ U, AnalyticAt ℂ (fun p : ℂ × MPt => d₂ p.1 p.2) (0, x)) →
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => A₁ p.1 p.2 a b) (0, x)) →
    (∀ x ∈ U, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => A₂ p.1 p.2 a b) (0, x)) →
    (∀ x ∈ U, d₁ 0 x = 1) →
    (∀ x ∈ U, A₁ 0 x = FixedTangent.metric) →
    (∀ x ∈ U, jetTrunc N (fun ε => d₂ ε x) = jetTrunc N (fun ε => d₁ ε x)) →
    (∀ x ∈ U, ∀ a b, jetTrunc N (fun ε => A₂ ε x a b) = jetTrunc N (fun ε => A₁ ε x a b)) →
    ∀ (Λ₁ Λ₂ : ℂ → ℂ) (r : ℕ) (hA_poly : D5Tensor) (hd_poly : D5Poly),
    (∀ a b x, MvPolynomial.eval x (hA_poly a b) =
      ampTaylorCoeff (fun t : ℂ => ampTaylorCoeff (fun ε => A₂ ε (t • x) a b - A₁ ε (t • x) a b) (N + 1)) (r + 2)) →
    (∀ x, MvPolynomial.eval x hd_poly =
      ampTaylorCoeff (fun t : ℂ => ampTaylorCoeff (fun ε => d₂ ε (t • x) - d₁ ε (t • x)) (N + 1)) (r + 2)) →
    let g₁ : ℂ → MetricField := fun ε x => (d₁ ε x ^ 2)⁻¹ • A₁ ε x
    let g₂ : ℂ → MetricField := fun ε x => (d₂ ε x ^ 2)⁻¹ • A₂ ε x
    ∀ a₁ j : ℕ,
      (jetTrunc N (fun ε => residuePlusComp r (germPlusRecord (Λ₂ ε) (g₂ ε) r) a₁ j) =
        jetTrunc N (fun ε => residuePlusComp r (germPlusRecord (Λ₁ ε) (g₁ ε) r) a₁ j) ∧
       ampTaylorCoeff (fun ε =>
        residuePlusComp r (germPlusRecord (Λ₂ ε) (g₂ ε) r) a₁ j -
          residuePlusComp r (germPlusRecord (Λ₁ ε) (g₁ ε) r) a₁ j) (N + 1) =
        residuePlusComp r (d5RecordFun r hA_poly).1 a₁ j) ∧
      (jetTrunc N (fun ε => residueMinusComp r (germMinusRecord (Λ₂ ε) (g₂ ε) r) a₁ j) =
        jetTrunc N (fun ε => residueMinusComp r (germMinusRecord (Λ₁ ε) (g₁ ε) r) a₁ j) ∧
       ampTaylorCoeff (fun ε =>
        residueMinusComp r (germMinusRecord (Λ₂ ε) (g₂ ε) r) a₁ j -
          residueMinusComp r (germMinusRecord (Λ₁ ε) (g₁ ε) r) a₁ j) (N + 1) =
        residueMinusComp r (d5RecordFun r hA_poly).2 a₁ j)) ∧
  -- (8) ft13_actual_contracted_bianchi
  (∀ (G : MetricField) (x : Point),
    (∀ i j, AnalyticAt ℂ (fun y => G y i j) x) → (G x).det ≠ 0 →
    (∀ᶠ y in 𝓝 x, ∀ i j, G y i j = G y j i) → ∀ (c : Index),
    coordPartial c (generationEinsteinTrace G) x =
      2 * ∑ a : Index, ∑ d : Index, ordinaryMetricInverse G x a d *
        (coordPartial a (fun y => generationTraceFreeSchouten G y c d) x -
          (∑ m : Index, connection G (ordinaryMetricInverse G) x a c m *
            generationTraceFreeSchouten G x m d) -
          (∑ m : Index, connection G (ordinaryMetricInverse G) x a d m *
            generationTraceFreeSchouten G x c m))) ∧
  -- (9) ft13_contracted_bianchi_const_trace
  (∀ {r : ℝ}, 0 < r → ∀ {N : ℕ} {g : ℂ → MetricField},
    (∀ x ∈ ball (0 : MPt) r, ∀ a b, AnalyticAt ℂ (fun p : ℂ × MPt => g p.1 p.2 a b) (0, x)) →
    (∀ x ∈ ball (0 : MPt) r, g 0 x = FixedTangent.metric) →
    (∀ x ∈ ball (0 : MPt) r, ∀ᶠ p : ℂ × MPt in 𝓝 (0, x), ∀ a b, g p.1 p.2 a b = g p.1 p.2 b a) →
    (∀ x ∈ ball (0 : MPt) r, ∀ b c : Index,
      jetTrunc N (fun ε => generationTraceFreeSchouten (g ε) x b c) = 0) →
    ∀ x ∈ ball (0 : MPt) r,
      jetTrunc N (fun ε => generationEinsteinTrace (g ε) x) =
        jetTrunc N (fun ε => generationEinsteinTrace (g ε) 0))

end ProjectiveTwistorEinsteinGerms.Cards
