module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft13_hessian_defect_defs_v1

/-!
# Optical Defect Linearity, Jet-Shift Cancellation/Invariance, and Global Kernel (FT13)

Statement card bundling the 3 `FT12DefectLinear` lemmas (`ft12_defect_density_add`,
`ft12_defect_density_smul`, `ft12_tf_etaMul`) and all 20 theorems from
`FT13DefectAndConstant` (v037).
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter
open scoped Topology BigOperators

def T_5_ft13_defect_and_constant_v1 : Prop :=
  -- (1) ft12_defect_density_add
  (∀ (L : RawSourceOpticalLift) (d₁ d₂ : ℂ → MPt → ℂ) (ε : ℂ) (i j : K5Chart) (z : P9Pt),
    (∀ l w, DifferentiableAt ℂ (fun t => d₁ ε (L.rayPoint ε l w t)) 0) →
    (∀ l w, DifferentiableAt ℂ (fun t => d₂ ε (L.rayPoint ε l w t)) 0) →
    finiteSourceOpticalDefect { L with density := fun e x => d₁ e x + d₂ e x } ε i j z =
      finiteSourceOpticalDefect { L with density := d₁ } ε i j z +
        finiteSourceOpticalDefect { L with density := d₂ } ε i j z) ∧
  -- (2) ft12_defect_density_smul
  (∀ (L : RawSourceOpticalLift) (g : ℂ → ℂ) (d : ℂ → MPt → ℂ) (ε : ℂ) (i j : K5Chart) (z : P9Pt),
    (∀ l w, DifferentiableAt ℂ (fun t => d ε (L.rayPoint ε l w t)) 0) →
    finiteSourceOpticalDefect { L with density := fun e x => g e * d e x } ε i j z =
      g ε • finiteSourceOpticalDefect { L with density := d } ε i j z) ∧
  -- (3) ft12_tf_etaMul
  (∀ (f : D5Poly), d5TF (d5EtaMul f) = 0) ∧
  -- (4) ft13_highestGenerator_mul
  (∀ (N : ℕ) (a : JetAlgebra (N + 1)),
    highestGenerator N * a = residue (N + 1) a • highestGenerator N) ∧
  -- (5) ft13_jetTrunc_id
  (∀ (M : ℕ), jetTrunc M (fun ε : ℂ => ε) = parameter M) ∧
  -- (6) ft13_jetTrunc_pow
  (∀ (M n : ℕ), jetTrunc M (fun ε : ℂ => ε ^ n) = parameter M ^ n) ∧
  -- (7) ft13_jetTrunc_pow_highest
  (∀ (N : ℕ), jetTrunc (N + 1) (fun ε : ℂ => ε ^ (N + 1)) = highestGenerator N) ∧
  -- (8) ft13_jetTrunc_mul_highest
  (∀ (N : ℕ) (f : ℂ → ℂ), AnalyticAt ℂ f 0 →
    jetTrunc (N + 1) (fun ε => ε ^ (N + 1) * f ε) = f 0 • highestGenerator N) ∧
  -- (9) ft13_defect_density_add_at
  (∀ (L : RawSourceOpticalLift) (d₁ d₂ : ℂ → MPt → ℂ) (ε : ℂ) (i j : K5Chart) (z : P9Pt),
    DifferentiableAt ℂ (fun t => d₁ ε (L.rayPoint ε i z t)) 0 →
    DifferentiableAt ℂ (fun t => d₂ ε (L.rayPoint ε i z t)) 0 →
    (match L.raw ε with
      | (_, _, φ, _, _, _, _, _, _, _, _) =>
        DifferentiableAt ℂ (fun t => d₁ ε (L.rayPoint ε j (φ i j z) t)) 0) →
    (match L.raw ε with
      | (_, _, φ, _, _, _, _, _, _, _, _) =>
        DifferentiableAt ℂ (fun t => d₂ ε (L.rayPoint ε j (φ i j z) t)) 0) →
    finiteSourceOpticalDefect { L with density := fun e x => d₁ e x + d₂ e x } ε i j z =
      finiteSourceOpticalDefect { L with density := d₁ } ε i j z +
        finiteSourceOpticalDefect { L with density := d₂ } ε i j z) ∧
  -- (10) ft13_defect_density_smul_at
  (∀ (L : RawSourceOpticalLift) (g : ℂ → ℂ) (d : ℂ → MPt → ℂ) (ε : ℂ) (i j : K5Chart) (z : P9Pt),
    DifferentiableAt ℂ (fun t => d ε (L.rayPoint ε i z t)) 0 →
    (match L.raw ε with
      | (_, _, φ, _, _, _, _, _, _, _, _) =>
        DifferentiableAt ℂ (fun t => d ε (L.rayPoint ε j (φ i j z) t)) 0) →
    finiteSourceOpticalDefect { L with density := fun e x => g e * d e x } ε i j z =
      g ε • finiteSourceOpticalDefect { L with density := d } ε i j z) ∧
  -- (11) ft13_defect_jetTrunc_add
  (∀ (M : ℕ) (L : RawSourceOpticalLift) (d₁ d₂ : ℂ → MPt → ℂ) (i j : K5Chart) (z : P9Pt) (q : Fin 2),
    (∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => d₁ ε (L.rayPoint ε i z t)) 0 ∧
      DifferentiableAt ℂ (fun t => d₂ ε (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => d₁ ε (L.rayPoint ε j (φ i j z) t)) 0) ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => d₂ ε (L.rayPoint ε j (φ i j z) t)) 0)) →
    AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect { L with density := d₁ } ε i j z q) 0 →
    AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect { L with density := d₂ } ε i j z q) 0 →
    jetTrunc M (fun ε =>
        finiteSourceOpticalDefect { L with density := fun e x => d₁ e x + d₂ e x } ε i j z q) =
      jetTrunc M (fun ε => finiteSourceOpticalDefect { L with density := d₁ } ε i j z q) +
        jetTrunc M (fun ε => finiteSourceOpticalDefect { L with density := d₂ } ε i j z q)) ∧
  -- (12) ft13_defect_jetTrunc_mul_pow
  (∀ (N : ℕ) (L : RawSourceOpticalLift) (f : MPt → ℂ) (i j : K5Chart) (z : P9Pt) (q : Fin 2),
    (∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => f (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => f (L.rayPoint ε j (φ i j z) t)) 0)) →
    AnalyticAt ℂ
      (fun ε => finiteSourceOpticalDefect { L with density := fun _ x => f x } ε i j z q) 0 →
    jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect
        { L with density := fun e x => e ^ (N + 1) * f x } ε i j z q) =
      finiteSourceOpticalDefect { L with density := fun _ x => f x } 0 i j z q •
        highestGenerator N) ∧
  -- (13) ft13_defect_jetTrunc_shift
  (∀ (N : ℕ) (L : RawSourceOpticalLift) (f : MPt → ℂ) (i j : K5Chart) (z : P9Pt) (q : Fin 2),
    (∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => L.density ε (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => L.density ε (L.rayPoint ε j (φ i j z) t)) 0)) →
    (∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => f (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => f (L.rayPoint ε j (φ i j z) t)) 0)) →
    AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect L ε i j z q) 0 →
    AnalyticAt ℂ
      (fun ε => finiteSourceOpticalDefect { L with density := fun _ x => f x } ε i j z q) 0 →
    jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect
        { L with density := fun e x => L.density e x + e ^ (N + 1) * f x } ε i j z q) =
      jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect L ε i j z q) +
        finiteSourceOpticalDefect { L with density := fun _ x => f x } 0 i j z q •
          highestGenerator N) ∧
  -- (14) ft13_defect_jetTrunc_cancel
  (∀ (N : ℕ) (L : RawSourceOpticalLift) (f : MPt → ℂ) (i j : K5Chart) (z : P9Pt) (q : Fin 2) (c : ℂ),
    (∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => L.density ε (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => L.density ε (L.rayPoint ε j (φ i j z) t)) 0)) →
    (∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => f (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => f (L.rayPoint ε j (φ i j z) t)) 0)) →
    AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect L ε i j z q) 0 →
    AnalyticAt ℂ
      (fun ε => finiteSourceOpticalDefect { L with density := fun _ x => f x } ε i j z q) 0 →
    jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect L ε i j z q) = c • highestGenerator N →
    finiteSourceOpticalDefect { L with density := fun _ x => f x } 0 i j z q = -c →
    jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect
        { L with density := fun e x => L.density e x + e ^ (N + 1) * f x } ε i j z q) = 0) ∧
  -- (15) ft13_defect_jetTrunc_invariant
  (∀ (N : ℕ) (L : RawSourceOpticalLift) (f : MPt → ℂ) (i j : K5Chart) (z : P9Pt) (q : Fin 2),
    (∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => L.density ε (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => L.density ε (L.rayPoint ε j (φ i j z) t)) 0)) →
    (∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableAt ℂ (fun t => f (L.rayPoint ε i z t)) 0 ∧
      (match L.raw ε with
        | (_, _, φ, _, _, _, _, _, _, _, _) =>
          DifferentiableAt ℂ (fun t => f (L.rayPoint ε j (φ i j z) t)) 0)) →
    AnalyticAt ℂ (fun ε => finiteSourceOpticalDefect L ε i j z q) 0 →
    AnalyticAt ℂ
      (fun ε => finiteSourceOpticalDefect { L with density := fun _ x => f x } ε i j z q) 0 →
    finiteSourceOpticalDefect { L with density := fun _ x => f x } 0 i j z q = 0 →
    jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect
        { L with density := fun e x => L.density e x + e ^ (N + 1) * f x } ε i j z q) =
      jetTrunc (N + 1) (fun ε => finiteSourceOpticalDefect L ε i j z q)) ∧
  -- (16) ft13_flat_defect_affine_zero
  (∀ (L : RawSourceOpticalLift) (f : MPt → ℂ) (i j : K5Chart) (z : P9Pt) (A B : ℂ),
    L.fundamental 0 i (L.hitTime 0 i j z) z = !![1, L.hitTime 0 i j z; 0, 1] →
    (fun t => f (L.rayPoint 0 i z t)) =ᶠ[𝓝 0] (fun t => A + B * t) →
    (fun t => f (L.rayPoint 0 i z t)) =ᶠ[𝓝 (L.hitTime 0 i j z)] (fun t => A + B * t) →
    DifferentiableAt ℂ f (L.rayPoint 0 i z (L.hitTime 0 i j z)) →
    DifferentiableAt ℂ (L.rayPoint 0 i z) (L.hitTime 0 i j z) →
    (match L.raw 0 with
      | (_, _, φ, _, _, _, _, _, _, _, _) =>
        L.rayPoint 0 j (φ i j z) 0 = L.rayPoint 0 i z (L.hitTime 0 i j z)) →
    (match L.raw 0 with
      | (_, _, φ, _, _, _, _, _, _, _, _) =>
        DifferentiableAt ℂ (L.rayPoint 0 j (φ i j z)) 0) →
    (match L.raw 0 with
      | (_, _, φ, _, c, _, _, _, _, _, _) =>
        deriv (L.rayPoint 0 j (φ i j z)) 0 =
          c i j z • deriv (L.rayPoint 0 i z) (L.hitTime 0 i j z)) →
    ∀ q : Fin 2, finiteSourceOpticalDefect { L with density := fun _ x => f x } 0 i j z q = 0) ∧
  -- (17) ft13_flat_defect_globalKernel_zero
  (∀ (L : RawSourceOpticalLift) (c₀ : ℂ) (c₁ : Index → ℂ) (c₂ : ℂ) (i j : K5Chart) (z : P9Pt) (x₀ k : MPt),
    metricPair FixedTangent.metric k k = 0 →
    L.fundamental 0 i (L.hitTime 0 i j z) z = !![1, L.hitTime 0 i j z; 0, 1] →
    L.rayPoint 0 i z =ᶠ[𝓝 0] (fun t => x₀ + t • k) →
    L.rayPoint 0 i z =ᶠ[𝓝 (L.hitTime 0 i j z)] (fun t => x₀ + t • k) →
    (match L.raw 0 with
      | (_, _, φ, _, _, _, _, _, _, _, _) =>
        L.rayPoint 0 j (φ i j z) 0 = L.rayPoint 0 i z (L.hitTime 0 i j z)) →
    (match L.raw 0 with
      | (_, _, φ, _, _, _, _, _, _, _, _) =>
        DifferentiableAt ℂ (L.rayPoint 0 j (φ i j z)) 0) →
    (match L.raw 0 with
      | (_, _, φ, _, c, _, _, _, _, _, _) =>
        deriv (L.rayPoint 0 j (φ i j z)) 0 =
          c i j z • deriv (L.rayPoint 0 i z) (L.hitTime 0 i j z)) →
    ∀ q : Fin 2, finiteSourceOpticalDefect
      { L with density := fun _ x =>
          c₀ + (∑ a : Index, c₁ a * x a) + c₂ * metricPair FixedTangent.metric x x } 0 i j z q = 0) ∧
  -- (18) ft13_eval_etaQuadPoly
  (∀ (x : MPt), MvPolynomial.eval x ft13EtaQuadPoly = metricPair FixedTangent.metric x x) ∧
  -- (19) ft13_etaQuadPoly_hom
  (ft13EtaQuadPoly ∈ d5Hom 2) ∧
  -- (20) ft13_pderiv_etaQuadPoly
  (∀ (c : Index), d5PD c ft13EtaQuadPoly =
    (2 : ℂ) • ∑ b : Index, MvPolynomial.C (FixedTangent.metric c b) * MvPolynomial.X b) ∧
  -- (21) ft13_hess_etaQuadPoly
  (d5Hess ft13EtaQuadPoly = d5EtaMul 2) ∧
  -- (22) ft13_hess0_etaQuadPoly
  (d5Hess0 ft13EtaQuadPoly = 0) ∧
  -- (23) ft13_lap_etaQuadPoly
  (d5Lap ft13EtaQuadPoly = 8)

end ProjectiveTwistorEinsteinGerms.Cards
