module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_step_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_sky_defs_v1

/-!
# Proposition 5.2 Helper Lemma 3: Polarized `H¹ = 0`, Legendrian Pullback, and Chartwise Segre Bijection

Standard lemma card `T_5_2_segre_embedding_v1` bundling:
1. Unit criterion over `A_N` from nonzero residue;
2. Flat Čech `H¹ = 0` vanishing for `𝒪(2,0)`, `𝒪(0,2)`, `𝒪_Q`, `𝒪(1,1)` on `Q = ℙ¹ × ℙ¹`;
3. Flat `ε = 0` covector evaluation `(1, θ 0, θ 1, θ 0 * θ 1)` in all four charts;
4. Joint analyticity of lifted sky scalars and spatial covectors;
5. Four-corner unit evaluation, `A_N`-linear independence, forward overlap transport, and flat
   residue of the four spatial variations `∂_{x^a} f_σ`;
6. Legendrian contact pullback `q^* α = ℓ_f ∘ dp` and symplectic two-form pullback `q^* dα = ι̃^* dϑ`;
7. Unit `3 × 3` Segre coordinate minor and `2 × 2` projective Jacobian minor over `A_N`;
8. Chartwise fiberwise Segre bijection between `A_N`-points of the sky and `A_N`-null covectors.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Matrix Filter Set
open scoped Topology BigOperators

/-- Flat Čech `H¹ = 0`, spatial covector analyticity and four-corner system, Legendrian/symplectic
pullback, unit Segre minors, and chartwise fiberwise Segre bijection over `A_N` (Section 5,
Proposition 5.2 helper). -/
def T_5_2_segre_embedding_v1 : Prop :=
  let chartSpinIndex : P1P1Chart → Fin 4 → Index := fun σ =>
    ![(p1Hat σ.1, p1Hat σ.2), (p1Other σ.1, p1Hat σ.2),
      (p1Hat σ.1, p1Other σ.2), (p1Other σ.1, p1Other σ.2)]
  let northLift : ∀ (n : ℕ), SpatialFiniteScalarFamily n → ℂ → MPt → K5Dir → ℂ :=
    fun n f e x q => jetLift n (f (false, false) x q) e
  let skyLift : ∀ (n : ℕ), SpatialFiniteScalarFamily n → P1P1Chart → ℂ × (MPt × K5Dir) → ℂ :=
    fun n f σ z => jetLift n (f σ.swap z.2.1 z.2.2) z.1
  let skyCovectorC : ∀ (n : ℕ), SpatialFiniteScalarFamily n → P1P1Chart → ℂ → MPt → K5Dir → MPt :=
    fun n f σ e x θ a => fderiv ℂ (fun y => jetLift n (f σ.swap y θ) e) x (Pi.single a 1)
  let skyCovectorJet : ∀ (n : ℕ), SpatialFiniteScalarFamily n → P1P1Chart → MPt → K5Dir → Index → JetAlgebra n :=
    fun n f σ x θ a => jetTrunc n (fun e => skyCovectorC n f σ e x θ a)
  let skyCovectorEval : ∀ (n : ℕ), SpatialFiniteScalarFamily n → P1P1Chart → MPt →
      (Fin 2 → JetAlgebra n) → Index → JetAlgebra n :=
    fun n f σ x θ a => jetTrunc n (fun e =>
      skyCovectorC n f σ e x ![jetLift n (θ 0) e, jetLift n (θ 1) e] a)
  let segreAffineC : ∀ (n : ℕ), SpatialFiniteScalarFamily n → P1P1Chart → ℂ → MPt → K5Dir → K5Dir :=
    fun n f σ e x θ =>
      ![skyCovectorC n f σ e x θ (chartSpinIndex σ 1) / skyCovectorC n f σ e x θ (chartSpinIndex σ 0),
        skyCovectorC n f σ e x θ (chartSpinIndex σ 2) / skyCovectorC n f σ e x θ (chartSpinIndex σ 0)]
  let segreMinor3 : ∀ (n : ℕ), SpatialFiniteScalarFamily n → P1P1Chart → MPt → K5Dir →
      Matrix (Fin 3) (Fin 3) (JetAlgebra n) :=
    fun n f σ x θ =>
      let idx := chartSpinIndex σ
      Matrix.of fun r c =>
        match r with
        | 0 => jetTrunc n (fun e => skyCovectorC n f σ e x θ (idx c.castSucc))
        | 1 => jetTrunc n (fun e =>
            fderiv ℂ (fun q => skyCovectorC n f σ e x q (idx c.castSucc)) θ (Pi.single 0 1))
        | 2 => jetTrunc n (fun e =>
            fderiv ℂ (fun q => skyCovectorC n f σ e x q (idx c.castSucc)) θ (Pi.single 1 1))
  let segreJacobian2 : ∀ (n : ℕ), SpatialFiniteScalarFamily n → P1P1Chart → MPt → K5Dir →
      Matrix (Fin 2) (Fin 2) (JetAlgebra n) :=
    fun n f σ x θ =>
      Matrix.of fun r c =>
        jetTrunc n (fun e => fderiv ℂ (fun q => segreAffineC n f σ e x q r) θ (Pi.single c 1))
  let invMetricJet : ∀ (n : ℕ), SpatialFiniteScalarFamily n → MPt → Matrix Index Index (JetAlgebra n) :=
    fun n f x a b => jetTrunc n (fun e => (trialMetricOfGraph (northLift n f) e x)⁻¹ a b)
  let incidenceMap : ∀ (n : ℕ), SpatialFiniteScalarFamily n → P1P1Chart → ℂ → MPt × K5Dir → P9Pt :=
    fun n f σ e p => k5Jet1 (fun q => jetLift n (f σ.swap p.1 q) e) p.2
  let contactDAlpha : P9Pt → P9Pt → ℂ :=
    fun U W => U 2 * W 1 - U 1 * W 2 + U 3 * W 4 - U 4 * W 3
  let symplecticDTheta : MPt × MPt → MPt × MPt → ℂ :=
    fun U W => ∑ a : Index, (U.2 a * W.1 a - W.2 a * U.1 a)
  let covectorLiftDiff : ∀ (n : ℕ), SpatialFiniteScalarFamily n → P1P1Chart → ℂ → MPt → K5Dir →
      MPt × K5Dir → MPt × MPt :=
    fun n f σ e x θ Y =>
      (Y.1, fun a => fderiv ℂ (fun p : MPt × K5Dir => skyCovectorC n f σ e p.1 p.2 a) (x, θ) Y)
  -- (1) Unit criterion in `A_N`
  (∀ {N : ℕ} (u : JetAlgebra N), residue N u ≠ 0 → IsUnit u) ∧
  -- (2) Flat Čech `H¹ = 0` vanishing on `Q = ℙ¹ × ℙ¹`
  (∀ R R' : ℝ, 1 < R' → R' < R →
    (∀ c, IsP1P1Cochain1 R c → IsP1P1Cocycle1 2 0 R c → IsP1P1Coboundary1 2 0 R' c) ∧
    (∀ c, IsP1P1Cochain1 R c → IsP1P1Cocycle1 0 2 R c → IsP1P1Coboundary1 0 2 R' c) ∧
    (∀ c, IsP1P1Cochain1 R c → IsP1P1Cocycle1 0 0 R c → IsP1P1Coboundary1 0 0 R' c) ∧
    (∀ c, IsP1P1Cochain1 R c → IsP1P1Cocycle1 1 1 R c → IsP1P1Coboundary1 1 1 R' c)) ∧
  -- (3) Flat `ε = 0` covector evaluation in chart `σ`
  (∀ {N : ℕ} (C : GenerationStage N),
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z) →
    ∀ (rep : JointFiniteScalarRepresentative C) (σ : P1P1Chart)
      (x : MPt), x ∈ ball (0 : MPt) rep.baseRadius →
      ∀ (θ : K5Dir), θ ∈ finiteScalarDirectionDomain rep.directionRadius →
      ∀ k : Fin 4,
        skyCovectorC N rep.scalar σ 0 x θ (chartSpinIndex σ k) = ![1, θ 0, θ 1, θ 0 * θ 1] k) ∧
  -- (4) Joint analyticity of lifted sky scalar
  (∀ {N : ℕ} (P : GenerationPresentation) (C : GenerationStage N),
    IsFiniteContactStage C →
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z) →
    (∀ i j, P.independent i j → ∀ m < N, ∀ y ∈ C.overlap j i,
      AnalyticAt ℂ (C.logCoeff i j (m + 1)) y) →
    (∀ i j, P.independent i j → ∀ z ∈ C.overlap i j,
      C.point i j z = generationPointFromLog N (C.logCoeff i j) i j z) →
    ∀ (rep : JointFiniteScalarRepresentative C) (σ : P1P1Chart)
      (x : MPt), x ∈ ball (0 : MPt) rep.baseRadius →
      ∀ (θ : K5Dir), θ ∈ finiteScalarDirectionDomain rep.directionRadius →
      AnalyticAt ℂ (skyLift N rep.scalar σ) (0, x, θ)) ∧
  -- (5) Analyticity of spatial covector from analyticity of lifted sky scalar
  (∀ {N : ℕ} (f : SpatialFiniteScalarFamily N) (σ : P1P1Chart)
    {e₀ : ℂ} {x₀ : MPt} {θ₀ : K5Dir},
    AnalyticAt ℂ (skyLift N f σ) (e₀, x₀, θ₀) →
    ∀ a : Index,
      AnalyticAt ℂ (fun p : ℂ × (MPt × K5Dir) => skyCovectorC N f σ p.1 p.2.1 p.2.2 a) (e₀, x₀, θ₀)) ∧
  -- (6) Spatial variation four-corner evaluation, `A_N`-independence, forward overlap, flat residue
  (∀ {N : ℕ} (P : GenerationPresentation) (C : GenerationStage N),
    IsFiniteContactStage C →
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z) →
    (∀ i j, P.independent i j → ∀ m < N, ∀ y ∈ C.overlap j i,
      AnalyticAt ℂ (C.logCoeff i j (m + 1)) y) →
    (∀ i j, P.independent i j → ∀ z ∈ C.overlap i j,
      C.point i j z = generationPointFromLog N (C.logCoeff i j) i j z) →
    ∀ (rep : JointFiniteScalarRepresentative C) (x : MPt), x ∈ ball (0 : MPt) rep.baseRadius →
      (∀ a b : Index,
        finiteScalarFourEvaluation (fun q => skyCovectorJet N rep.scalar (false, false) x q a) b =
          if b = a then 1 else 0) ∧
      (∀ c : Index → JetAlgebra N,
        (∀ q ∈ finiteScalarDirectionDomain rep.directionRadius,
          ∑ a : Index, c a * skyCovectorJet N rep.scalar (false, false) x q a = 0) →
        ∀ a : Index, c a = 0) ∧
      (∀ σ τ, P.independent σ.swap τ.swap → ∀ p ∈ p1p1Overlap rep.directionRadius σ τ,
        ∃ (z : P9Pt) (a : ℂ → ℂ × ℂ) (c : JetAlgebra N), (z 2, z 4) = p ∧
          z ∈ k5Overlap σ.swap τ.swap ∧ AnalyticAt ℂ a 0 ∧ a 0 = p1p1Coord σ τ p ∧
          a 0 ∈ p1p1ChartDomain rep.directionRadius ∧
          IsUnit c ∧ residue N c = k5Multiplier σ.swap τ.swap z ∧
          ∀ l : Index,
            jetTrunc N (fun e => skyCovectorC N rep.scalar τ e x ![(a e).1, (a e).2] l) =
              c * skyCovectorJet N rep.scalar σ x ![p.1, p.2] l) ∧
      (∀ σ θ, θ ∈ finiteScalarDirectionDomain rep.directionRadius → ∀ k : Fin 4,
        residue N (skyCovectorJet N rep.scalar σ x θ (chartSpinIndex σ k)) =
          ![1, θ 0, θ 1, θ 0 * θ 1] k)) ∧
  -- (7) Legendrian contact pullback `q^* α = ℓ_f ∘ dp` and symplectic pullback `q^* dα = ι̃^* dϑ`
  (∀ {N : ℕ} (f : SpatialFiniteScalarFamily N) (σ : P1P1Chart) (e : ℂ) (x : MPt) (θ : K5Dir),
    AnalyticAt ℂ (fun p : MPt × K5Dir => jetLift N (f σ.swap p.1 p.2) e) (x, θ) →
    (∀ Y : MPt × K5Dir,
      k5Alpha (incidenceMap N f σ e (x, θ)) (fderiv ℂ (incidenceMap N f σ e) (x, θ) Y) =
        ∑ a : Index, skyCovectorC N f σ e x θ a * Y.1 a) ∧
    (∀ Y₁ Y₂ : MPt × K5Dir,
      contactDAlpha
        (fderiv ℂ (incidenceMap N f σ e) (x, θ) Y₁)
        (fderiv ℂ (incidenceMap N f σ e) (x, θ) Y₂) =
      symplecticDTheta
        (covectorLiftDiff N f σ e x θ Y₁)
        (covectorLiftDiff N f σ e x θ Y₂))) ∧
  -- (8) Unit `3 × 3` Segre minor and `2 × 2` projective Jacobian minor over `A_N`
  (∀ {N : ℕ} (C : GenerationStage N),
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z) →
    ∀ (rep : JointFiniteScalarRepresentative C) (σ : P1P1Chart)
      (x : MPt), x ∈ ball (0 : MPt) rep.baseRadius →
      ∀ (θ : K5Dir), θ ∈ finiteScalarDirectionDomain rep.directionRadius →
      IsUnit (skyCovectorJet N rep.scalar σ x θ (chartSpinIndex σ 0)) ∧
      IsUnit (segreMinor3 N rep.scalar σ x θ).det ∧
      IsUnit (segreJacobian2 N rep.scalar σ x θ).det) ∧
  -- (9) Chartwise fiberwise Segre bijection over `A_N`
  (∀ {N : ℕ} (P : GenerationPresentation) (C : GenerationStage N),
    IsFiniteContactStage C →
    (∀ i j z, z ∈ C.overlap i j → stagePointJetBody N (C.point i j z) = k5Transition i j z) →
    (∀ i j, P.independent i j → ∀ m < N, ∀ y ∈ C.overlap j i,
      AnalyticAt ℂ (C.logCoeff i j (m + 1)) y) →
    (∀ i j, P.independent i j → ∀ z ∈ C.overlap i j,
      C.point i j z = generationPointFromLog N (C.logCoeff i j) i j z) →
    ∀ (rep : JointFiniteScalarRepresentative C) (rM : ℝ),
      rM ≤ rep.baseRadius →
      (∀ x ∈ ball (0 : MPt) rM,
        trialMetricOfGraph (northLift N rep.scalar) 0 x = FixedTangent.metric) →
      (∀ e x a b,
        trialMetricOfGraph (northLift N rep.scalar) e x a b =
          trialMetricOfGraph (northLift N rep.scalar) e x b a) →
      (∀ x ∈ ball (0 : MPt) rM, ∀ a b : Index,
        AnalyticAt ℂ (fun p : ℂ × MPt => trialMetricOfGraph (northLift N rep.scalar) p.1 p.2 a b) (0, x)) →
      (∀ x ∈ ball (0 : MPt) rM, ∀ σ p, p ∈ p1p1ChartDomain rep.directionRadius →
        nativeSkyQuadratic N (skyLift N rep.scalar)
          (fun e y => (trialMetricOfGraph (northLift N rep.scalar) e y)⁻¹) x σ p = 0) →
      ∀ (x : MPt), x ∈ ball (0 : MPt) rM → ∀ (σ : P1P1Chart),
        let G := invMetricJet N rep.scalar x
        let i := chartSpinIndex σ
        (∀ θ : Fin 2 → JetAlgebra N,
          (![residue N (θ 0), residue N (θ 1)] : K5Dir) ∈ finiteScalarDirectionDomain rep.directionRadius →
          IsUnit (skyCovectorEval N rep.scalar σ x θ (i 0)) ∧
          dotProduct (skyCovectorEval N rep.scalar σ x θ)
            (G.mulVec (skyCovectorEval N rep.scalar σ x θ)) = 0) ∧
        (∀ p : Index → JetAlgebra N,
          IsUnit (p (i 0)) →
          dotProduct p (G.mulVec p) = 0 →
          (![residue N (p (i 1)) / residue N (p (i 0)),
             residue N (p (i 2)) / residue N (p (i 0))] : K5Dir) ∈
            finiteScalarDirectionDomain rep.directionRadius →
          ∃! θ : Fin 2 → JetAlgebra N,
            (![residue N (θ 0), residue N (θ 1)] : K5Dir) ∈ finiteScalarDirectionDomain rep.directionRadius ∧
            ∃! c : JetAlgebra N, IsUnit c ∧
              ∀ a : Index, p a = c * skyCovectorEval N rep.scalar σ x θ a))

end ProjectiveTwistorEinsteinGerms.Cards
