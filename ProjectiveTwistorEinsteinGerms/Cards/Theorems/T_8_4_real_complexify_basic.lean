module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_lorentz_reality

/-!
# Proposition 8.4, Block RB1–RB3: Hermitian signature, real-analytic complexification,
real-slice identity theorem, and real restriction

Establishes:
1. `physFrameMatrix` and `physFrameInvMatrix` are mutual inverses;
2. `minkowskiMatrix` has determinant `-1`, quadratic form `v₀² - v₁² - v₂² - v₃²`,
   and equals the pullback of `FixedTangent.metric` to `PhysicalFrame.frame`;
3. `sigmaMatrix` becomes entrywise conjugation in `PhysicalFrame`, so `IsLorentzRealGerm g`
   is equivalent to `toPhysMetric g (conjVec y) = conjMat (toPhysMetric g y)` near `0`;
4. every real-analytic function `f : (Fin N → ℝ) → ℝ` at `0` extends to a complex-analytic
   function `F : (Fin N → ℂ) → ℂ` at `0` with `F (conjVec z) = star (F z)` and
   `F (ofRealVec u) = (f u : ℂ)` near `0`;
5. real-slice identity theorem: two complex-analytic germs on `ℂ^N` agreeing on `ℝ^N`
   near `0` are eventually equal on `ℂ^N`;
6. every conjugation-equivariant complex-analytic germ on `ℂ^N` restricts on `ℝ^N` to a
   real-valued real-analytic germ.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped BigOperators Topology Matrix

def T_8_4_real_complexify_basic : Prop :=
  (physFrameMatrix * physFrameInvMatrix = 1 ∧ physFrameInvMatrix * physFrameMatrix = 1) ∧
  (minkowskiMatrix.det = -1 ∧
    (∀ v : RealPoint,
      (∑ i : Fin 4, ∑ j : Fin 4, minkowskiMatrix i j * v i * v j) =
        v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2) ∧
    (physFrameMatrixᵀ * FixedTangent.metric * physFrameMatrix =
      fun i j => (minkowskiMatrix i j : ℂ))) ∧
  (∀ M : Matrix Index Index ℂ,
    physFrameMatrixᵀ * LorentzWavePair.sigmaMatrix M * physFrameMatrix =
      conjMat (physFrameMatrixᵀ * M * physFrameMatrix)) ∧
  (∀ g : MetricField,
    IsLorentzRealGerm g ↔
      ∀ᶠ y in 𝓝 (0 : PhysPoint), toPhysMetric g (conjVec y) = conjMat (toPhysMetric g y)) ∧
  (∀ (N : ℕ) (f : (Fin N → ℝ) → ℝ), AnalyticAt ℝ f 0 →
    ∃ F : (Fin N → ℂ) → ℂ, AnalyticAt ℂ F 0 ∧
      (∀ᶠ z in 𝓝 (0 : Fin N → ℂ), F (conjVec z) = star (F z)) ∧
      (∀ᶠ u in 𝓝 (0 : Fin N → ℝ), F (ofRealVec u) = (f u : ℂ))) ∧
  (∀ (N : ℕ) (F G : (Fin N → ℂ) → ℂ), AnalyticAt ℂ F 0 → AnalyticAt ℂ G 0 →
    (∀ᶠ u in 𝓝 (0 : Fin N → ℝ), F (ofRealVec u) = G (ofRealVec u)) →
      F =ᶠ[𝓝 (0 : Fin N → ℂ)] G) ∧
  (∀ (N : ℕ) (F : (Fin N → ℂ) → ℂ), AnalyticAt ℂ F 0 →
    (∀ᶠ z in 𝓝 (0 : Fin N → ℂ), F (conjVec z) = star (F z)) →
      AnalyticAt ℝ (fun u : Fin N → ℝ => (F (ofRealVec u)).re) 0 ∧
      (∀ᶠ u in 𝓝 (0 : Fin N → ℝ),
        F (ofRealVec u) = (((F (ofRealVec u)).re : ℝ) : ℂ)))

end ProjectiveTwistorEinsteinGerms.Cards
