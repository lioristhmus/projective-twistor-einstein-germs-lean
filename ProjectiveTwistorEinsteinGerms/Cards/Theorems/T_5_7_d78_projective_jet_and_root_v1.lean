module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

/-!
# Appendix D.7–D.8 Projective Jet Formula, Optical Root, Einstein Recognition, and Ray-to-Affine Construction (`T_5_7_d78_projective_jet_and_root_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) bundling the core Appendix D.7–D.8
lemmas for Proposition 5.7 (the v1.1 manuscript, L1095–1124,
L3351–3544):

1. **Root-free fractional-linear projective jet formula (`eq:gg-affine-projective-jet-formula`,
   L3453–3463):**
   - Algebraic determinant `v₀`, exact unit inverse `w = (τ - τ₀)/(v₀ + d₀(τ - τ₀))`, and
     projective matrix action over ANY commutative ring `R` (including zero or nilpotent `d₀`);
   - Analytic equivalence over `ℂ` between zero Schwarzian `{τ, w} = 0` and
     `τ(w) = τ(w₀) + v₀ (w - w₀) / (1 - d₀ (w - w₀))`, with exact local inverse;
   - Ray-coordinate equivalence `IsProjectiveAffineExtension τ w u₀ ↔ {τ, u} = 2 κ_u`, and
     verification that `w = y₂ / y₁` for any normalized optical pair `(y₁, y₂)` has `{w, u} = 2 κ_u`.
2. **Compatible optical square root `σ_u = (∂_u τ)^{-1/2}`, companion `t = σ τ`, and D.9 Cauchy
   state / triangular transition recovery (L3465–3530):**
   - Existence and continuous germ uniqueness of `σ_u` with `∂_u τ = σ_u⁻²`, solving
     `σ_u'' / σ_u = -κ_u` (`P_J σ = 0`) and companion `t'' + κ_u t = 0` with `W(σ, t) = 1`;
   - Conversely `τ = t / σ` obeys `∂_u τ = σ⁻²` and `{τ, u} = 2 κ_u`;
   - Exact D.9 adapted Cauchy matrix `T_{ij} = p57Triangle b_{ij} c_{ij}` (`a_{ij} = -b_{ij}/c_{ij}`),
     defect identity `(G_i⁻¹) r = ![1, 0] - T ![1, 0]`, cocycle, inverse, and calibrated-section germ
     recovery.
3. **Master D.7–D.8 geometric bridge on independent `CalibratedAffineTuple ι` (NO metric or rank-6
   tractor bundle input):**
   - Unique lifted compact skies on every sky near `0` and trivial-torsor non-admission (`a = 0 ⇒
     τ = 0 ⇒ ¬ IsCalibratedAffineObject Λ C`);
   - Existence and germ uniqueness of the derived analytic metric `g` (`CalibratedAffineRecovers C g`,
     `g 0 = FixedTangent.metric`) from Clauses 1–5 alone;
   - Every `q`-fiber parametrized by `t = τ` is an affinely parametrized null geodesic of `g`;
   - Master Schwarzian–Ricci identity `{τ, u} - 2 κ_u = -Ric_g(γ u)(γ' u, γ' u)` along EVERY
     regular tangent-sky graph, plus existence of a tangent-sky graph along every null direction near `0`;
   - Independent Einstein recognition: `IsCalibratedAffineObject Λ C → ∃ g, CalibratedAffineRecovers C g ∧ IsMarkedEinsteinGerm Λ g`
     (for ALL `Λ : ℂ`, including `Λ = 0`, never dividing by `Λ`).
4. **Forward Ray-to-Affine Construction (`𝔖_Λ → ℭ_Λ`, `eq:gg-affine-from-section`, L3474–3487):**
   - From any `IsRayObjectT Λ S` (`Fintype ι`) recovering `g` and central-sky saturated
     `IsContactDualTranslation S V Tcal`, produces `C : CalibratedAffineTuple ι` satisfying ALL
     Definition 5.6 axioms (`IsCalibratedAffineObject Λ C`), recovering `g`, matching every
     `IsCalibratedChartTransition` shift `a = Phi.shift` and every reconstruction frame lift
     `X = Y + τ Tcal`, with slice/calibration independence (`C₁ ≃ C₂` over `id`) and induced
     `IsCalibratedAffineComparison` from `IsRayComparisonT` matching `IsProp81ChartComparison`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open scoped Topology BigOperators Matrix

def T_5_7_d78_projective_jet_and_root_v1 : Prop :=
  -- (1) Root-free fractional-linear projective jet formula (Appendix D.8, L3453–3463)
  ((∀ (R : Type) [CommRing R] (tau0 v0 d0 w : R),
      (p57ProjectiveJetMatrix tau0 v0 d0).det = v0 ∧
      ∀ (uDen v0U : Rˣ), (uDen : R) = 1 - d0 * w → (v0U : R) = v0 →
        let tau : R := tau0 + v0 * w * (↑uDen⁻¹ : R)
        (v0 + d0 * (tau - tau0)) * (↑uDen : R) = v0 ∧
        (tau - tau0) * ((↑v0U⁻¹ : R) * (1 - d0 * w)) = w ∧
        (p57ProjectiveJetMatrix tau0 v0 d0).mulVec ![w, 1] = (1 - d0 * w) • ![tau, 1]) ∧
    (∀ (tau : ℂ → ℂ) (w0 : ℂ), AnalyticAt ℂ tau w0 → deriv tau w0 ≠ 0 →
      let v0 := deriv tau w0
      let d0 := iteratedDeriv 2 tau w0 / (2 * v0)
      ((∀ᶠ w in 𝓝 w0, scalarSchwarzian tau w = 0) ↔
        (∀ᶠ w in 𝓝 w0, 1 - d0 * (w - w0) ≠ 0 ∧ tau w = p57ProjectiveJet (tau w0) v0 d0 (w - w0))) ∧
      ((∀ᶠ w in 𝓝 w0, scalarSchwarzian tau w = 0) →
        (∀ᶠ w in 𝓝 w0, v0 + d0 * (tau w - tau w0) ≠ 0 ∧
          p57ProjectiveJetInv (tau w0) v0 d0 (tau w) = w - w0) ∧
        (∀ᶠ t in 𝓝 (tau w0), v0 + d0 * (t - tau w0) ≠ 0 ∧
          p57ProjectiveJet (tau w0) v0 d0 (p57ProjectiveJetInv (tau w0) v0 d0 t) = t))) ∧
    (∀ (tau w kappa : ℂ → ℂ) (u0 : ℂ),
      AnalyticAt ℂ tau u0 → AnalyticAt ℂ w u0 → AnalyticAt ℂ kappa u0 →
      deriv tau u0 ≠ 0 → deriv w u0 ≠ 0 →
      (∀ᶠ u in 𝓝 u0, scalarSchwarzian w u = 2 * kappa u) →
      (IsProjectiveAffineExtension tau w u0 ↔ ∀ᶠ u in 𝓝 u0, scalarSchwarzian tau u = 2 * kappa u)) ∧
    (∀ (kappa y1 y2 : ℂ → ℂ) (D : Set ℂ) (u0 : ℂ),
      u0 ∈ D → AnalyticAt ℂ kappa u0 →
      IsRayOpticalSolution kappa D y1 → IsRayOpticalSolution kappa D y2 →
      y1 u0 ≠ 0 → y1 u0 * deriv y2 u0 - deriv y1 u0 * y2 u0 ≠ 0 →
      let W0 := y1 u0 * deriv y2 u0 - deriv y1 u0 * y2 u0
      let w := fun u => y2 u / y1 u
      AnalyticAt ℂ w u0 ∧ deriv w u0 ≠ 0 ∧
      ∀ᶠ u in 𝓝 u0,
        y1 u * deriv y2 u - deriv y1 u * y2 u = W0 ∧
        deriv w u = W0 * (y1 u)⁻¹ ^ 2 ∧
        scalarSchwarzian w u = 2 * kappa u)) ∧
  -- (2) Optical square root σ = (∂_u τ)^{-1/2}, companion t = σ τ, and D.9 Cauchy/affine matrices
  ((∀ (tau kappa : ℂ → ℂ) (u0 sigma0 : ℂ),
      AnalyticAt ℂ tau u0 → AnalyticAt ℂ kappa u0 → deriv tau u0 ≠ 0 →
      sigma0 ≠ 0 → sigma0 ^ 2 * deriv tau u0 = 1 →
      (∀ᶠ u in 𝓝 u0, scalarSchwarzian tau u = 2 * kappa u) →
      ∃ sigma : ℂ → ℂ, AnalyticAt ℂ sigma u0 ∧ sigma u0 = sigma0 ∧
        (∀ᶠ u in 𝓝 u0,
          sigma u ≠ 0 ∧ deriv tau u = (sigma u)⁻¹ ^ 2 ∧
          iteratedDeriv 2 sigma u / sigma u = -kappa u ∧
          iteratedDeriv 2 sigma u + kappa u * sigma u = 0 ∧
          iteratedDeriv 2 (fun s => sigma s * tau s) u + kappa u * (sigma u * tau u) = 0 ∧
          sigma u * deriv (fun s => sigma s * tau s) u - deriv sigma u * (sigma u * tau u) = 1) ∧
        ∀ s : ℂ → ℂ, ContinuousAt s u0 → s u0 = sigma0 →
          (∀ᶠ u in 𝓝 u0, s u ^ 2 * deriv tau u = 1) → s =ᶠ[𝓝 u0] sigma) ∧
    (∀ (sigma t kappa : ℂ → ℂ) (u0 : ℂ),
      AnalyticAt ℂ sigma u0 → AnalyticAt ℂ t u0 → AnalyticAt ℂ kappa u0 →
      sigma u0 ≠ 0 →
      (∀ᶠ u in 𝓝 u0,
        iteratedDeriv 2 sigma u + kappa u * sigma u = 0 ∧
        iteratedDeriv 2 t u + kappa u * t u = 0 ∧
        sigma u * deriv t u - deriv sigma u * t u = 1) →
      let tau := fun u => t u / sigma u
      AnalyticAt ℂ tau u0 ∧
      ∀ᶠ u in 𝓝 u0, deriv tau u = (sigma u)⁻¹ ^ 2 ∧ deriv tau u ≠ 0 ∧
        scalarSchwarzian tau u = 2 * kappa u) ∧
    (∀ (Zi Zj : Type) [TopologicalSpace Zj] (o : Zj) (phi : Zj → Zi)
        (si : Zi → P57State ℂ) (sj : Zj → P57State ℂ)
        (B : Zj → P57Matrix ℂ) (c : Zj → ℂˣ),
      let T := p57Adapt phi si sj B
      (∀ z : Zj,
        let Gi := p57Frame (si (phi z))
        let Gj := p57Frame (sj z)
        let r := p57Column (si (phi z)) - (B z).mulVec (p57Column (sj z))
        (Gi⁻¹).mulVec r = ![1, 0] - (T z).mulVec ![1, 0] ∧
        (Gi⁻¹).mulVec r = ![1 - T z 0 0, -T z 1 0] ∧
        ((B z).mulVec (p57Column (sj z)) = p57Column (si (phi z)) →
          (B z).det = (c z : ℂ) →
          let b := T z 0 1
          let a := p57Translation b (c z)
          T z = p57Triangle b (c z) ∧
          Gi * p57Triangle (-((c z : ℂ) * a)) (c z) * Gj⁻¹ = B z ∧
          ∀ tauI tauJ : ℂ, tauJ = b + (c z : ℂ) * tauI ↔ tauI = (↑(c z)⁻¹ : ℂ) * tauJ + a)) ∧
      (ContinuousAt (fun z => T z 0 0) o → T o 0 0 = 1 →
        (∀ᶠ z in 𝓝 o, (B z).det = (c z : ℂ) ∧ p57PreservesInfinity (T z) ∧
          p57HasCalibratedSlope (T z) (c z)) →
        ∀ᶠ z in 𝓝 o, T z 0 0 = 1 ∧ T z = p57Triangle (T z 0 1) (c z) ∧
          (B z).mulVec (p57Column (sj z)) = p57Column (si (phi z))))) ∧
  -- (3) Master D.7–D.8 geometric bridge on independent CalibratedAffineTuple (NO input metric/tractor)
  ((∀ (ι : Type) (C : CalibratedAffineTuple ι),
      IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q →
      IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a →
      (∀ tau1 tau2 : MPt → Bool → Bool → ℂ × ℂ → ι → ℂ,
        IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a tau1 →
        IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a tau2 →
        ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
          AtlasInChart C.O (C.Q x ab1 ab2 z) i → tau1 x ab1 ab2 z i = tau2 x ab1 ab2 z i) ∧
      (C.a = (fun _ _ _ => 0) →
        ∀ Λ : ℂ, ¬ IsCalibratedAffineObject Λ C)) ∧
    (∀ (ι : Type) (C : CalibratedAffineTuple ι),
      IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q →
      IsCalibratedAffineTorsor C.U C.O C.phi C.c C.a →
      IsCalibratedAffineSkyLift C.O C.phi C.c C.Q C.a C.tau →
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q 0 ab1 ab2 z) i →
        ∀ (v : MPt) (w : ℂ × ℂ),
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (0, z) (v, w) = 0 →
          ∀ u : MPt, affineVerticalPairing C 0 ab1 ab2 z i v w u = metricPair FixedTangent.metric v u) →
      (∃ g : MetricField, CalibratedAffineRecovers C g ∧ g 0 = FixedTangent.metric) ∧
      (∀ g1 g2 : MetricField, CalibratedAffineRecovers C g1 → CalibratedAffineRecovers C g2 →
        g1 =ᶠ[𝓝 (0 : MPt)] g2) ∧
      ∀ g : MetricField, CalibratedAffineRecovers C g →
        ∃ W ∈ 𝓝 (0 : MPt),
          -- (3c) Every τ-parametrized q-fiber is an affinely parametrized null geodesic of g
          (∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
              (D : Set ℂ) (u0 : ℂ),
            IsOpen D → u0 ∈ D → gamma u0 ∈ W →
            DifferentiableOn ℂ gamma D → DifferentiableOn ℂ z D →
            (∀ u ∈ D, AtlasInChart C.O (C.Q (gamma u) ab1 ab2 (z u)) i ∧
              atlasCoord C.phi (C.Q (gamma u) ab1 ab2 (z u)) i = zc) →
            let tauRay : ℂ → ℂ := fun u => C.tau (gamma u) ab1 ab2 (z u) i
            (∀ u ∈ D, tauRay u = tauRay u0 + (u - u0)) →
            metricPair (g (gamma u0)) (deriv gamma u0) (deriv gamma u0) = 0 ∧
            HasDerivAt (deriv gamma)
              (-christoffelAction g (gamma u0) (deriv gamma u0) (deriv gamma u0)) u0) ∧
          -- (3d) Master Schwarzian–Ricci identity along EVERY IsTangentSkyGraph
          (∀ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
              (e f : Fin 2 → (Fin 5 → ℂ)) (D : Set ℂ) (Sgr : ℂ → Fin 2 → Fin 2 → ℂ),
            IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc ab1 ab2 gamma z e f D Sgr →
            let tauRay : ℂ → ℂ := fun u => C.tau (gamma u) ab1 ab2 (z u) i
            ∀ u0 ∈ D, gamma u0 ∈ W →
              AnalyticAt ℂ tauRay u0 ∧ deriv tauRay u0 ≠ 0 ∧
              scalarSchwarzian tauRay u0 - 2 * opticalPotential Sgr u0 =
                -metricPair (Matrix.of (WaveMetricGeometry.ricci g (ordinaryMetricInverse g)
                  (gamma u0))) (deriv gamma u0) (deriv gamma u0)) ∧
          -- Existence of a regular tangent-sky graph along every null direction near 0
          (∀ x ∈ W, ∀ k : MPt, k ≠ 0 → metricPair (g x) k k = 0 →
            ∃ (i : ι) (zc : Fin 5 → ℂ) (ab1 ab2 : Bool) (gamma : ℂ → MPt) (z : ℂ → ℂ × ℂ)
              (e f : Fin 2 → (Fin 5 → ℂ)) (D : Set ℂ) (Sgr : ℂ → Fin 2 → Fin 2 → ℂ) (lam : ℂ),
              lam ≠ 0 ∧ (0 : ℂ) ∈ D ∧ gamma 0 = x ∧ deriv gamma 0 = lam • k ∧
              IsTangentSkyGraph C.O C.phi C.alpha C.Q i zc ab1 ab2 gamma z e f D Sgr)) ∧
    -- (3e) Independent Einstein recognition from Definition 5.6 (all Λ : ℂ, including Λ = 0)
    (∀ (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι),
      IsCalibratedAffineObject Λ C →
      (∃ g : MetricField, CalibratedAffineRecovers C g ∧ IsMarkedEinsteinGerm Λ g) ∧
      ∀ g : MetricField, CalibratedAffineRecovers C g → IsMarkedEinsteinGerm Λ g)) ∧
  -- (4) Forward Ray-to-Affine Construction (𝔖_Λ → ℭ_Λ), slice independence, and Prop 8.1 match
  ((∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
      ∀ (g : MetricField), RayRecoversT S g →
      ∀ (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
        IsContactDualTranslation S V Tcal →
        match S with
        | (_, O, phi, alpha, c, Q, G, _, _, Y, _) =>
          (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 ab1 ab2 z0) i →
            atlasCoord phi (Q 0 ab1 ab2 z0) i ∈ V i) →
          ∃ (V' : ι → Set (Fin 5 → ℂ)) (C : CalibratedAffineTuple ι),
            (∀ i, V' i ⊆ V i) ∧
            (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 ab1 ab2 z0) i →
              atlasCoord phi (Q 0 ab1 ab2 z0) i ∈ V' i) ∧
            C.U = V' ∧
            C.O = (fun i j => O i j ∩ V' i ∩ (phi i j) ⁻¹' V' j) ∧
            C.phi = phi ∧ C.alpha = alpha ∧ C.c = c ∧ C.e0 = 1 ∧ C.beta0 = 1 ∧
            (∀ ab1 ab2 z, C.Q 0 ab1 ab2 z = Q 0 ab1 ab2 z) ∧
            (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O phi (C.Q x ab1 ab2 z) (Q x ab1 ab2 z)) ∧
            IsCalibratedAffineObject Λ C ∧
            CalibratedAffineRecovers C g ∧
            (∀ i j, ∀ y ∈ C.O i j,
              (G i j y).mulVec (Tcal i y) = (c i j y)⁻¹ • Tcal j (phi i j y) ∧
              (G i j y).mulVec (Y i y) = Y j (phi i j y) + C.a i j y • Tcal j (phi i j y)) ∧
            (∀ (i i' : ι) (Phi : P81SourceComparison),
              IsCalibratedChartTransition S V Tcal i i' Phi →
              ∀ y ∈ Phi.ray.source, y ∈ C.O i i' → C.a i i' y = Phi.shift y) ∧
            ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
              (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
              (iotaI xi : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
              (∀ᶠ x in 𝓝 (0 : MPt),
                match S with
                | (_, O, phi, _, _, Q, G, H, I, Y, T) =>
                  IsRayFrameAt O phi Q G H I Y T E A iotaI xi Hm x) →
              ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
                AtlasInChart C.O (C.Q x ab1 ab2 z) i →
                let y := atlasCoord phi (C.Q x ab1 ab2 z) i
                (∑ k, xi x k • E x k ab1 ab2 z i) = Y i y + C.tau x ab1 ab2 z i • Tcal i y) ∧
    -- (4b) Calibration/slice independence and induced CalibratedAffineHom matching Prop 8.1
    (∀ (Λ : ℂ) (ι κ : Type), Fintype ι → Fintype κ →
      ∀ (S1 : RayTuple ι) (S2 : RayTuple κ), IsRayObjectT Λ S1 → IsRayObjectT Λ S2 →
      ∀ (V1 : ι → Set (Fin 5 → ℂ)) (Tcal1 : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (V2 : κ → Set (Fin 5 → ℂ)) (Tcal2 : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (C1 : CalibratedAffineTuple ι) (C2 : CalibratedAffineTuple κ),
        IsContactDualTranslation S1 V1 Tcal1 → IsContactDualTranslation S2 V2 Tcal2 →
        IsCalibratedAffineObject Λ C1 → IsCalibratedAffineObject Λ C2 →
        match S1, S2 with
        | (_, O1, phi1, alpha1, c1, Q1, G1, _, _, Y1, _),
          (_, O2, phi2, alpha2, c2, Q2, G2, _, _, Y2, _) =>
          (∀ i, C1.U i ⊆ V1 i) →
          (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι), AtlasInChart O1 (Q1 0 ab1 ab2 z0) i →
            atlasCoord phi1 (Q1 0 ab1 ab2 z0) i ∈ C1.U i) →
          C1.O = (fun i j => O1 i j ∩ C1.U i ∩ (phi1 i j) ⁻¹' C1.U j) →
          C1.phi = phi1 → C1.alpha = alpha1 → C1.c = c1 →
          (∀ ab1 ab2 z, C1.Q 0 ab1 ab2 z = Q1 0 ab1 ab2 z) →
          (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O1 phi1 (C1.Q x ab1 ab2 z) (Q1 x ab1 ab2 z)) →
          (∀ i j, ∀ y ∈ C1.O i j,
            (G1 i j y).mulVec (Tcal1 i y) = (c1 i j y)⁻¹ • Tcal1 j (phi1 i j y) ∧
            (G1 i j y).mulVec (Y1 i y) = Y1 j (phi1 i j y) + C1.a i j y • Tcal1 j (phi1 i j y)) →
          (∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
            (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
            (iotaI xi : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
            (∀ᶠ x in 𝓝 (0 : MPt),
              match S1 with
              | (_, O, phi, _, _, Q, G, H, I, Y, T) =>
                IsRayFrameAt O phi Q G H I Y T E A iotaI xi Hm x) →
            ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
              AtlasInChart C1.O (C1.Q x ab1 ab2 z) i →
              let y := atlasCoord phi1 (C1.Q x ab1 ab2 z) i
              (∑ k, xi x k • E x k ab1 ab2 z i) = Y1 i y + C1.tau x ab1 ab2 z i • Tcal1 i y) →
          (∀ j, C2.U j ⊆ V2 j) →
          (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (j : κ), AtlasInChart O2 (Q2 0 ab1 ab2 z0) j →
            atlasCoord phi2 (Q2 0 ab1 ab2 z0) j ∈ C2.U j) →
          C2.O = (fun i j => O2 i j ∩ C2.U i ∩ (phi2 i j) ⁻¹' C2.U j) →
          C2.phi = phi2 → C2.alpha = alpha2 → C2.c = c2 →
          (∀ ab1 ab2 z, C2.Q 0 ab1 ab2 z = Q2 0 ab1 ab2 z) →
          (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O2 phi2 (C2.Q x ab1 ab2 z) (Q2 x ab1 ab2 z)) →
          (∀ i j, ∀ y ∈ C2.O i j,
            (G2 i j y).mulVec (Tcal2 i y) = (c2 i j y)⁻¹ • Tcal2 j (phi2 i j y) ∧
            (G2 i j y).mulVec (Y2 i y) = Y2 j (phi2 i j y) + C2.a i j y • Tcal2 j (phi2 i j y)) →
          (∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → κ → (Fin 6 → ℂ))
            (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
            (iotaI xi : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
            (∀ᶠ x in 𝓝 (0 : MPt),
              match S2 with
              | (_, O, phi, _, _, Q, G, H, I, Y, T) =>
                IsRayFrameAt O phi Q G H I Y T E A iotaI xi Hm x) →
            ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : κ),
              AtlasInChart C2.O (C2.Q x ab1 ab2 z) j →
              let y := atlasCoord phi2 (C2.Q x ab1 ab2 z) j
              (∑ k, xi x k • E x k ab1 ab2 z j) = Y2 j y + C2.tau x ab1 ab2 z j • Tcal2 j y) →
          ∀ h : RayHom ι κ, IsRayComparisonT S1 S2 h →
            ∃ hAff : CalibratedAffineHom ι κ,
              IsCalibratedAffineComparison C1 C2 hAff ∧
              hAff.base = h.1 ∧
              ∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι) (j : κ) (A : P81SourceComparison),
                AtlasInChart C1.O (C1.Q 0 ab1 ab2 z0) i →
                let y0 := atlasCoord phi1 (C1.Q 0 ab1 ab2 z0) i
                y0 ∈ A.ray.source →
                IsProp81ChartComparison S1 S2 V1 Tcal1 V2 Tcal2 h i j A →
                ∃ U0 : Set P81RayChart, IsOpen U0 ∧ y0 ∈ U0 ∧ U0 ⊆ A.ray.source ∧
                  ∀ y ∈ U0, y ∈ hAff.Vsrc i ∧ AtlasInChart C2.O (hAff.f (i, y)) j ∧
                    A.ray y = atlasCoord phi2 (hAff.f (i, y)) j ∧
                    A.unit y = hAff.unit i j y ∧ A.shift y = hAff.shift i j y))

end ProjectiveTwistorEinsteinGerms.Cards

end
