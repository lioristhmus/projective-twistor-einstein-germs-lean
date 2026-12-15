module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

/-!
# Forward Ray-to-Affine Construction (`𝔖_Λ → ℭ_Λ`) and Prop 8.1 Comparison Match (`T_5_7_d78_ray_to_affine_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) formalizing the forward functorial
direction of Proposition 5.7 (`eq:gg-affine-from-section`, manuscript L3474–3487):
1. From any independently admitted ray object `IsRayObjectT Λ S` (`Fintype ι`) recovering `g` and
   central-sky saturated contact-dual translation `(V, Tcal)`, produces an explicit independent
   `CalibratedAffineTuple ι` satisfying ALL Definition 5.6 axioms (`IsCalibratedAffineObject Λ C`),
   recovering `g`, matching every `IsCalibratedChartTransition` shift `a = Phi.shift` and every
   reconstruction frame lift `X = Y + τ Tcal`.
2. Calibration/slice independence and induced `IsCalibratedAffineComparison` from any
   `IsRayComparisonT S1 S2 h`, matching every Proposition 8.1 chart comparison `IsProp81ChartComparison`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_5_7_d78_ray_to_affine_v1 : Prop :=
  (∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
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
                    A.unit y = hAff.unit i j y ∧ A.shift y = hAff.shift i j y)

end ProjectiveTwistorEinsteinGerms.Cards

end
