module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

/-!
# Proposition 5.7: Full Equivalence `ℭ_Λ ≃ 𝔖_Λ` (`T_5_7_calibrated_affine_equivalence_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports; Stage-1 lightweight) formalizing
Proposition 5.7 (the v1.1 manuscript, L1110–1124, Appendices
D.7–D.9 L3351–3544) for ALL numerical `Λ : ℂ` (including `Λ = 0`, never dividing by `Λ`):

1. **Bidirectional Equivalence `ℭ_Λ ≃ 𝔖_Λ` with BOTH actual inverse comparisons:**
   - Forward `rayToCalibratedAffine : 𝔖_Λ → ℭ_Λ` (with calibrated transitions `a = Φ.shift`,
     reconstruction frame lifts `X = Y + τ Tcal`, and round-trip inverse ray comparison over `id`);
   - Backward `calibratedAffineToRay : ℭ_Λ → 𝔖_Λ` (recovering the germ-unique marked Einstein germ
     `g` with numerical scalar `Λ` and free records `germPlusRecord Λ g`, `germMinusRecord Λ g`,
     producing a finite canonical ray object `S` and BOTH actual inverse calibrated affine
     comparisons `h : C → C'` and `hInv : C' → C` over `id` whose composites are germ-equivalent
     to `idCalibratedAffineHom`);
   - Object comparability equivalence `CalibratedAffineComparable ↔ RayComparableT ↔ FixedMarkIsometric`,
     explicit commuting `Equiv` bijections on fixed-mark germ classes `QMetFix ≃ QRayFix ≃ QCalAffFix`,
     and Prop 8.1 chart comparison match `(K, d, u)`.
2. **Moving Physical Full-Spin Arrows on `ℭ_Λ` (matching `T_8_3_ray_affine_physical_hom_v1`):**
   - Pullback reduction `IsCalibratedAffinePhysicalArrow ↔ calibratedAffineBasePullback`;
   - Moving base pullback admissibility on `ℭ_Λ`, 6D vertical rigidity, explicit commuting 5-way
     `Equiv` bijections `Src ≃ QMet ≃ QRay ≃ QAff ≃ QCalAff` retaining full `A ∈ SL_2 × SL_2`,
     and nontrivial central spin arrow `(idCalibratedAffineHom C₂, central) ≠ (idCalibratedAffineHom C₂, 1)`.
3. **Antiholomorphic Conjugation & Lorentzian Reality Involution on `ℭ_Λ` (matching
   `T_8_4_ray_affine_reality_v1`):**
   - Strict involutivity and functoriality of `conjCalibratedAffineTuple` / `conjCalibratedAffineHom`
     (`Λ ↦ star Λ`, `g ↦ conjMetric g`), commutation with `rayToCalibratedAffine` over `id`, and the
     full 5-way Lorentzian reality equivalence (`Λ : ℝ`) + `IsCalibratedAffineRealityInvolution`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_5_7_calibrated_affine_equivalence_v1 : Prop :=
  -- (1) Bidirectional Equivalence `ℭ_Λ ≃ 𝔖_Λ` with BOTH actual inverse comparisons (all Λ : ℂ)
  ((-- (1a) Forward `𝔖_Λ → ℭ_Λ` and round-trip `calibratedAffineToRay ∘ rayToCalibratedAffine ≃ id`
    ∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
      ∀ (g : MetricField), RayRecoversT S g →
        ∃ (V : ι → Set (Fin 5 → ℂ)) (Tcal : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
          (C : CalibratedAffineTuple ι),
          IsContactDualTranslation S V Tcal ∧
          IsCalibratedAffineObject Λ C ∧
          CalibratedAffineRecovers C g ∧
          IsMarkedEinsteinGerm Λ g ∧
          normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
          match S with
          | (_, O, phi, alpha, c, Q, G, H, I, Y, T) =>
            (∀ i, C.U i ⊆ V i) ∧
            (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι), AtlasInChart O (Q 0 ab1 ab2 z0) i →
              atlasCoord phi (Q 0 ab1 ab2 z0) i ∈ C.U i) ∧
            C.O = (fun i j => O i j ∩ C.U i ∩ (phi i j) ⁻¹' C.U j) ∧
            C.phi = phi ∧ C.alpha = alpha ∧ C.c = c ∧
            (∀ ab1 ab2 z, C.Q 0 ab1 ab2 z = Q 0 ab1 ab2 z) ∧
            (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O phi (C.Q x ab1 ab2 z) (Q x ab1 ab2 z)) ∧
            (∀ i j, ∀ y ∈ C.O i j,
              (G i j y).mulVec (Tcal i y) = (c i j y)⁻¹ • Tcal j (phi i j y) ∧
              (G i j y).mulVec (Y i y) = Y j (phi i j y) + C.a i j y • Tcal j (phi i j y)) ∧
            (∀ (i i' : ι) (Phi : P81SourceComparison),
              IsCalibratedChartTransition S V Tcal i i' Phi →
              ∀ y ∈ Phi.ray.source, y ∈ C.O i i' → C.a i i' y = Phi.shift y) ∧
            (∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
              (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
              (iotaI xi : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
              (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O phi Q G H I Y T E A iotaI xi Hm x) →
              ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι),
                AtlasInChart C.O (C.Q x ab1 ab2 z) i →
                let y := atlasCoord phi (C.Q x ab1 ab2 z) i
                (∑ k, xi x k • E x k ab1 ab2 z i) = Y i y + C.tau x ab1 ab2 z i • Tcal i y) ∧
            (∀ (κ : Type), Fintype κ → ∀ (S' : RayTuple κ), IsRayObjectT Λ S' → RayRecoversT S' g →
              (∃ h₁ : RayHom ι κ, IsRayComparisonT S S' h₁ ∧ (RayHom.base h₁) =ᶠ[𝓝 (0 : MPt)] id) ∧
              (∃ h₂ : RayHom κ ι, IsRayComparisonT S' S h₂ ∧ (RayHom.base h₂) =ᶠ[𝓝 (0 : MPt)] id))) ∧
   (-- (1b) Backward `ℭ_Λ → 𝔖_Λ` and round-trip `rayToCalibratedAffine ∘ calibratedAffineToRay ≃ id`
    ∀ (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι), IsCalibratedAffineObject Λ C →
      ∃ (g : MetricField) (κ : Type) (_ : Fintype κ) (S : RayTuple κ)
        (V : κ → Set (Fin 5 → ℂ)) (Tcal : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
        (C' : CalibratedAffineTuple κ)
        (h : CalibratedAffineHom ι κ) (hInv : CalibratedAffineHom κ ι),
        CalibratedAffineRecovers C g ∧
        (∀ g' : MetricField, CalibratedAffineRecovers C g' → g' =ᶠ[𝓝 (0 : MPt)] g) ∧
        IsMarkedEinsteinGerm Λ g ∧
        normalProlongationLambda g (fun _ => 1) 0 = Λ ∧
        IsRayObjectT Λ S ∧ RayRecoversT S g ∧ IsCanonicalRayOf Λ g S ∧
        IsContactDualTranslation S V Tcal ∧
        IsCalibratedAffineObject Λ C' ∧ CalibratedAffineRecovers C' g ∧
        (match S with
        | (_, O, phi, alpha, c, Q, G, H, I, Y, T) =>
          (∀ j, C'.U j ⊆ V j) ∧
          (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (j : κ), AtlasInChart O (Q 0 ab1 ab2 z0) j →
            atlasCoord phi (Q 0 ab1 ab2 z0) j ∈ C'.U j) ∧
          C'.O = (fun i j => O i j ∩ C'.U i ∩ (phi i j) ⁻¹' C'.U j) ∧
          C'.phi = phi ∧ C'.alpha = alpha ∧ C'.c = c ∧
          (∀ ab1 ab2 z, C'.Q 0 ab1 ab2 z = Q 0 ab1 ab2 z) ∧
          (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O phi (C'.Q x ab1 ab2 z) (Q x ab1 ab2 z)) ∧
          (∀ i j, ∀ y ∈ C'.O i j,
            (G i j y).mulVec (Tcal i y) = (c i j y)⁻¹ • Tcal j (phi i j y) ∧
            (G i j y).mulVec (Y i y) = Y j (phi i j y) + C'.a i j y • Tcal j (phi i j y)) ∧
          (∀ (i i' : κ) (Phi : P81SourceComparison),
            IsCalibratedChartTransition S V Tcal i i' Phi →
            ∀ y ∈ Phi.ray.source, y ∈ C'.O i i' → C'.a i i' y = Phi.shift y) ∧
          (∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → κ → (Fin 6 → ℂ))
            (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
            (iotaI xi : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
            (∀ᶠ x in 𝓝 (0 : MPt), IsRayFrameAt O phi Q G H I Y T E A iotaI xi Hm x) →
            ∀ᶠ x in 𝓝 (0 : MPt), ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (j : κ),
              AtlasInChart C'.O (C'.Q x ab1 ab2 z) j →
              let y := atlasCoord phi (C'.Q x ab1 ab2 z) j
              (∑ k, xi x k • E x k ab1 ab2 z j) = Y j y + C'.tau x ab1 ab2 z j • Tcal j y)) ∧
        IsCalibratedAffineComparison C C' h ∧ h.base = id ∧
        IsCalibratedAffineComparison C' C hInv ∧ hInv.base = id ∧
        hInv.Vsrc = h.Vtgt ∧ hInv.Vtgt = h.Vsrc ∧
        hInv.f = h.fInv ∧ hInv.fInv = h.f ∧
        (∀ (i : ι) (j : κ) (y : Fin 5 → ℂ),
          y ∈ h.Vsrc i → AtlasInChart C'.O (h.f (i, y)) j →
          let y' := atlasCoord C'.phi (h.f (i, y)) j
          y' ∈ h.Vtgt j →
          AtlasSame C.O C.phi (hInv.f (j, y')) (i, y) ∧
          hInv.unit j i y' * h.unit i j y = 1 ∧
          (hInv.unit j i y')⁻¹ * h.shift i j y + hInv.shift j i y' = 0) ∧
        (∃ hCC : CalibratedAffineHom ι ι, IsCalibratedAffineComparison C C hCC ∧
          hCC.base = id ∧
          (∀ (i : ι) (j : κ) (y : Fin 5 → ℂ),
            y ∈ h.Vsrc i → AtlasInChart C'.O (h.f (i, y)) j →
            let w := atlasCoord C'.phi (h.f (i, y)) j
            w ∈ hInv.Vsrc j →
            y ∈ hCC.Vsrc i ∧
            AtlasSame C.O C.phi (hCC.f (i, y)) (hInv.f (j, w)) ∧
            ∀ (k : ι), AtlasInChart C.O (hInv.f (j, w)) k →
              AtlasInChart C.O (hCC.f (i, y)) k ∧
              hCC.unit i k y = hInv.unit j k w * h.unit i j y ∧
              hCC.shift i k y = (hInv.unit j k w)⁻¹ * h.shift i j y + hInv.shift j k w) ∧
          CalibratedAffineComparisonGermEq C C hCC (idCalibratedAffineHom C)) ∧
        (∃ hC'C' : CalibratedAffineHom κ κ, IsCalibratedAffineComparison C' C' hC'C' ∧
          hC'C'.base = id ∧
          (∀ (j : κ) (i : ι) (w : Fin 5 → ℂ),
            w ∈ hInv.Vsrc j → AtlasInChart C.O (hInv.f (j, w)) i →
            let y := atlasCoord C.phi (hInv.f (j, w)) i
            y ∈ h.Vsrc i →
            w ∈ hC'C'.Vsrc j ∧
            AtlasSame C'.O C'.phi (hC'C'.f (j, w)) (h.f (i, y)) ∧
            ∀ (j' : κ), AtlasInChart C'.O (h.f (i, y)) j' →
              AtlasInChart C'.O (hC'C'.f (j, w)) j' ∧
              hC'C'.unit j j' w = h.unit i j' y * hInv.unit j i w ∧
              hC'C'.shift j j' w = (h.unit i j' y)⁻¹ * hInv.shift j i w + h.shift i j' y) ∧
          CalibratedAffineComparisonGermEq C' C' hC'C' (idCalibratedAffineHom C'))) ∧
   (-- (1c) Full equivalence of fixed-mark comparability & Hom germ classes (`QMetFix ≃ QRayFix ≃ QCalAffFix`)
    ∀ (Λ : ℂ) (ι κ ι' κ' : Type), Fintype ι' → Fintype κ' →
      ∀ (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ)
        (S₁ : RayTuple ι') (S₂ : RayTuple κ') (g₁ g₂ : MetricField),
        IsCalibratedAffineObject Λ C₁ → IsCalibratedAffineObject Λ C₂ →
        CalibratedAffineRecovers C₁ g₁ → CalibratedAffineRecovers C₂ g₂ →
        IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ →
        RayRecoversT S₁ g₁ → RayRecoversT S₂ g₂ →
        (CalibratedAffineComparable C₁ C₂ ↔ RayComparableT S₁ S₂) ∧
        (CalibratedAffineComparable C₁ C₂ ↔ FixedMarkIsometric g₁ g₂) ∧
        (let MetFix := {F : MPt → MPt // IsFixedMarkIsometryVia F g₁ g₂}
         let RayFix := {h : RayHom ι' κ' // IsRayComparisonT S₁ S₂ h}
         let CalFix := {h : CalibratedAffineHom ι κ // IsCalibratedAffineComparison C₁ C₂ h}
         let QMetFix := Quot (fun a b : MetFix => a.1 =ᶠ[𝓝 (0 : MPt)] b.1)
         let QRayFix := Quot (fun a b : RayFix => RayComparisonGermEqT S₁ S₂ a.1 b.1)
         let QCalFix := Quot (fun a b : CalFix => CalibratedAffineComparisonGermEq C₁ C₂ a.1 b.1)
         ∃ (eMetRay : QMetFix ≃ QRayFix) (eMetCal : QMetFix ≃ QCalFix) (eRayCal : QRayFix ≃ QCalFix),
           (∀ h : RayFix, ∀ F : MetFix, eMetRay (Quot.mk _ F) = Quot.mk _ h ↔
             F.1 =ᶠ[𝓝 (0 : MPt)] RayHom.base h.1) ∧
           (∀ h : CalFix, ∀ F : MetFix, eMetCal (Quot.mk _ F) = Quot.mk _ h ↔
             F.1 =ᶠ[𝓝 (0 : MPt)] h.1.base) ∧
           (∀ q : QMetFix, eRayCal (eMetRay q) = eMetCal q))) ∧
   (-- (1d) Prop 8.1 chart comparison match `(K, d, u)` for induced `IsCalibratedAffineComparison`
    ∀ (Λ : ℂ) (ι κ : Type), Fintype ι → Fintype κ →
      ∀ (S₁ : RayTuple ι) (S₂ : RayTuple κ) (g₁ g₂ : MetricField),
        IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ →
        RayRecoversT S₁ g₁ → RayRecoversT S₂ g₂ →
        ∃ (V₁ : ι → Set (Fin 5 → ℂ)) (Tcal₁ : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ))
          (C₁ : CalibratedAffineTuple ι)
          (V₂ : κ → Set (Fin 5 → ℂ)) (Tcal₂ : κ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
          (C₂ : CalibratedAffineTuple κ),
          IsContactDualTranslation S₁ V₁ Tcal₁ ∧ IsContactDualTranslation S₂ V₂ Tcal₂ ∧
          IsCalibratedAffineObject Λ C₁ ∧ CalibratedAffineRecovers C₁ g₁ ∧
          IsCalibratedAffineObject Λ C₂ ∧ CalibratedAffineRecovers C₂ g₂ ∧
          match S₁, S₂ with
          | (_, O₁, phi1, alpha1, c1, Q₁, G₁, _, _, Y₁, _),
            (_, O₂, phi2, alpha2, c2, Q₂, G₂, _, _, Y₂, _) =>
            (∀ i, C₁.U i ⊆ V₁ i) ∧
            (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι), AtlasInChart O₁ (Q₁ 0 ab1 ab2 z0) i →
              atlasCoord phi1 (Q₁ 0 ab1 ab2 z0) i ∈ C₁.U i) ∧
            C₁.O = (fun i j => O₁ i j ∩ C₁.U i ∩ (phi1 i j) ⁻¹' C₁.U j) ∧
            C₁.phi = phi1 ∧ C₁.alpha = alpha1 ∧ C₁.c = c1 ∧
            (∀ ab1 ab2 z, C₁.Q 0 ab1 ab2 z = Q₁ 0 ab1 ab2 z) ∧
            (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O₁ phi1 (C₁.Q x ab1 ab2 z) (Q₁ x ab1 ab2 z)) ∧
            (∀ i j, ∀ y ∈ C₁.O i j,
              (G₁ i j y).mulVec (Tcal₁ i y) = (c1 i j y)⁻¹ • Tcal₁ j (phi1 i j y) ∧
              (G₁ i j y).mulVec (Y₁ i y) = Y₁ j (phi1 i j y) + C₁.a i j y • Tcal₁ j (phi1 i j y)) ∧
            (∀ j, C₂.U j ⊆ V₂ j) ∧
            (∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (j : κ), AtlasInChart O₂ (Q₂ 0 ab1 ab2 z0) j →
              atlasCoord phi2 (Q₂ 0 ab1 ab2 z0) j ∈ C₂.U j) ∧
            C₂.O = (fun i j => O₂ i j ∩ C₂.U i ∩ (phi2 i j) ⁻¹' C₂.U j) ∧
            C₂.phi = phi2 ∧ C₂.alpha = alpha2 ∧ C₂.c = c2 ∧
            (∀ ab1 ab2 z, C₂.Q 0 ab1 ab2 z = Q₂ 0 ab1 ab2 z) ∧
            (∀ᶠ x in 𝓝 (0 : MPt), ∀ ab1 ab2 z, AtlasSame O₂ phi2 (C₂.Q x ab1 ab2 z) (Q₂ x ab1 ab2 z)) ∧
            (∀ i j, ∀ y ∈ C₂.O i j,
              (G₂ i j y).mulVec (Tcal₂ i y) = (c2 i j y)⁻¹ • Tcal₂ j (phi2 i j y) ∧
              (G₂ i j y).mulVec (Y₂ i y) = Y₂ j (phi2 i j y) + C₂.a i j y • Tcal₂ j (phi2 i j y)) ∧
            ∀ h : RayHom ι κ, IsRayComparisonT S₁ S₂ h →
              ∃ hAff : CalibratedAffineHom ι κ,
                IsCalibratedAffineComparison C₁ C₂ hAff ∧
                hAff.base = h.1 ∧
                ∀ (ab1 ab2 : Bool) (z0 : ℂ × ℂ) (i : ι) (j : κ) (A : P81SourceComparison),
                  AtlasInChart C₁.O (C₁.Q 0 ab1 ab2 z0) i →
                  let y0 := atlasCoord phi1 (C₁.Q 0 ab1 ab2 z0) i
                  y0 ∈ A.ray.source →
                  IsProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h i j A →
                  ∃ U0 : Set P81RayChart, IsOpen U0 ∧ y0 ∈ U0 ∧ U0 ⊆ A.ray.source ∧
                    ∀ y ∈ U0, y ∈ hAff.Vsrc i ∧ AtlasInChart C₂.O (hAff.f (i, y)) j ∧
                      A.ray y = atlasCoord phi2 (hAff.f (i, y)) j ∧
                      A.unit y = hAff.unit i j y ∧ A.shift y = hAff.shift i j y)) ∧
  -- (2) Moving Physical Full-Spin Arrows on `ℭ_Λ`, 5-Way Commuting `Equiv` Bijections,
  --     6D Vertical Rigidity, and Nontrivial Central Spin Arrow (`(-1, -1) ≠ (1, 1)`)
  ((∀ (ι κ : Type) (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ)
      (ρ' : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
      (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
      IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h A ↔
        (AnalyticAt ℂ h.base 0 ∧
          ψ₂ (h.base 0) ∈ Metric.ball (0 : Point) ρ' ∧
          φ₂ (ψ₂ (h.base 0)) = h.base 0 ∧
          HasFDerivAt h.base
            (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (h.base 0)) *
              E₂ (ψ₂ (h.base 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0) ∧
        IsCalibratedAffineComparison C₁ (calibratedAffineBasePullback h.base C₂) { h with base := id }) ∧
   (∀ (Λ : ℂ) (κ κ' : Type), Fintype κ' →
      ∀ (C₂ : CalibratedAffineTuple κ) (S₂ : RayTuple κ') (g₂ : MetricField),
        IsCalibratedAffineObject Λ C₂ → CalibratedAffineRecovers C₂ g₂ →
        IsRayObjectT Λ S₂ → RayRecoversT S₂ g₂ →
        ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
          IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
          ∃ ρ₂' > 0, ρ₂' ≤ ρ₂ ∧
            -- (2a) Moving base pullback admissibility on `ℭ_Λ`
            (∀ (F : Point → Point) (A : FullSpinGroup.Spin),
              AnalyticAt ℂ F 0 →
              ψ₂ (F 0) ∈ Metric.ball (0 : Point) ρ₂' →
              φ₂ (ψ₂ (F 0)) = F 0 →
              HasFDerivAt F
                (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (F 0)) *
                  E₂ (ψ₂ (F 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0 →
              IsCalibratedAffineObject Λ (calibratedAffineBasePullback F C₂) ∧
              CalibratedAffineRecovers (calibratedAffineBasePullback F C₂)
                (ActualNonlinearMetricPullback.pullback F g₂)) ∧
            -- (2b) 5-way commuting `Equiv` bijections `Src ≃ QMet ≃ QRay ≃ QAff ≃ QCalAff` & 6D vertical rigidity
            (∀ (ι ι' : Type), Fintype ι' →
              ∀ (C₁ : CalibratedAffineTuple ι) (S₁ : RayTuple ι') (g₁ : MetricField),
                IsCalibratedAffineObject Λ C₁ → CalibratedAffineRecovers C₁ g₁ →
                IsRayObjectT Λ S₁ → RayRecoversT S₁ g₁ →
                ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ₂' →
                  -- Moving calibrated affine physical arrow → physical spin-isometry & unique short source arrow
                  (∀ (h : CalibratedAffineHom ι κ) (A : FullSpinGroup.Spin),
                    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h A →
                    IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ h.base A ∧
                    ∃! p : Point × FullSpinGroup.Spin,
                      p.1 ∈ Metric.ball (0 : Point) ρ' ∧
                      IsSourceArrow Λ (germRecordPair Λ g₂) p.1 p.2 (germRecordPair Λ g₁) ∧
                      h.base 0 = φ₂ p.1 ∧ p.2 = A) ∧
                  -- 6D vertical rigidity on `ℭ_Λ`
                  (∀ (h₁ h₂ : CalibratedAffineHom ι κ) (A₁ A₂ : FullSpinGroup.Spin),
                    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h₁ A₁ →
                    IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ h₂ A₂ →
                    h₁.base =ᶠ[𝓝 (0 : Point)] h₂.base → A₁ = A₂ →
                    CalibratedAffinePhysicalArrowGermEq C₁ C₂ (h₁, A₁) (h₂, A₂)) ∧
                  -- Commuting 5-way `Equiv` bijections retaining full `A ∈ SL_2 × SL_2`
                  (let Src := {p : Point × FullSpinGroup.Spin //
                      p.1 ∈ Metric.ball (0 : Point) ρ' ∧
                      IsSourceArrow Λ (germRecordPair Λ g₂) p.1 p.2 (germRecordPair Λ g₁)}
                   let Met := {q : (Point → Point) × FullSpinGroup.Spin //
                      IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
                   let Ray := {q : RayHom ι' κ' × FullSpinGroup.Spin //
                      IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
                   let Aff := {D : AffinePhysicalArrowData ι' κ' //
                      IsAffinePhysicalSpinArrow S₁ S₂ ρ' E₂ φ₂ ψ₂ D}
                   let CalAff := {q : CalibratedAffineHom ι κ × FullSpinGroup.Spin //
                      IsCalibratedAffinePhysicalArrow C₁ C₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
                   let QMet := Quot (fun q₁ q₂ : Met => PhysicalSpinArrowGermEq q₁.1 q₂.1)
                   let QRay := Quot (fun q₁ q₂ : Ray => RayPhysicalComparisonGermEq S₁ S₂ q₁.1 q₂.1)
                   let QAff := Quot (fun D₁ D₂ : Aff => AffinePhysicalArrowGermEq S₁ S₂ D₁.1 D₂.1)
                   let QCalAff := Quot (fun q₁ q₂ : CalAff => CalibratedAffinePhysicalArrowGermEq C₁ C₂ q₁.1 q₂.1)
                   ∃ (eSrcMet : Src ≃ QMet) (eSrcRay : Src ≃ QRay) (eSrcAff : Src ≃ QAff)
                     (eSrcCalAff : Src ≃ QCalAff) (eMetCalAff : QMet ≃ QCalAff)
                     (eRayCalAff : QRay ≃ QCalAff) (eAffCalAff : QAff ≃ QCalAff),
                     (∀ q : Met, (eSrcMet.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1 0), q.1.2)) ∧
                     (∀ q : Ray, (eSrcRay.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.1 0), q.1.2)) ∧
                     (∀ D : Aff, (eSrcAff.symm (Quot.mk _ D)).1 = (ψ₂ (D.1.rayHom.1 0), D.1.spin)) ∧
                     (∀ q : CalAff, (eSrcCalAff.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.base 0), q.1.2)) ∧
                     (∀ p : Src, eMetCalAff (eSrcMet p) = eSrcCalAff p) ∧
                     (∀ p : Src, eRayCalAff (eSrcRay p) = eSrcCalAff p) ∧
                     (∀ p : Src, eAffCalAff (eSrcAff p) = eSrcCalAff p))) ∧
            -- (2c) Nontrivial central spin arrow `(id, (-1, -1)) ≠ (id, (1, 1))` on `C₂`
            (IsCalibratedAffinePhysicalArrow C₂ C₂ ρ₂' E₂ φ₂ ψ₂ (idCalibratedAffineHom C₂) 1 ∧
              IsCalibratedAffinePhysicalArrow C₂ C₂ ρ₂' E₂ φ₂ ψ₂
                (idCalibratedAffineHom C₂) FullSpinGroup.central ∧
              ¬ CalibratedAffinePhysicalArrowGermEq C₂ C₂
                (idCalibratedAffineHom C₂, FullSpinGroup.central) (idCalibratedAffineHom C₂, 1)))) ∧
  -- (3) Antiholomorphic Conjugation & Lorentzian Reality Involution on `ℭ_Λ`
  ((∀ (ι : Type) (C : CalibratedAffineTuple ι),
      conjCalibratedAffineTuple (conjCalibratedAffineTuple C) = C) ∧
   (∀ (ι κ : Type) (h : CalibratedAffineHom ι κ),
      conjCalibratedAffineHom (conjCalibratedAffineHom h) = h) ∧
   (∀ (Λ : ℂ) (ι : Type) (C : CalibratedAffineTuple ι),
      IsCalibratedAffineObject Λ C → IsCalibratedAffineObject (star Λ) (conjCalibratedAffineTuple C)) ∧
   (∀ (ι : Type) (C : CalibratedAffineTuple ι) (g : MetricField),
      CalibratedAffineRecovers C g →
      CalibratedAffineRecovers (conjCalibratedAffineTuple C) (conjMetric g)) ∧
   (∀ (ι κ : Type) (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ)
      (h : CalibratedAffineHom ι κ),
      IsCalibratedAffineComparison C₁ C₂ h →
      IsCalibratedAffineComparison (conjCalibratedAffineTuple C₁) (conjCalibratedAffineTuple C₂)
        (conjCalibratedAffineHom h)) ∧
   (∀ (ι κ : Type) (C₁ : CalibratedAffineTuple ι) (C₂ : CalibratedAffineTuple κ)
      (h₁ h₂ : CalibratedAffineHom ι κ),
      CalibratedAffineComparisonGermEq C₁ C₂ h₁ h₂ →
      CalibratedAffineComparisonGermEq (conjCalibratedAffineTuple C₁) (conjCalibratedAffineTuple C₂)
        (conjCalibratedAffineHom h₁) (conjCalibratedAffineHom h₂)) ∧
   -- Commutation with `rayToCalibratedAffine` over `id`
   (∀ (Λ : ℂ) (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
      ∀ (g : MetricField), RayRecoversT S g →
      ∀ (C Cbar : CalibratedAffineTuple ι),
        IsCalibratedAffineObject Λ C → CalibratedAffineRecovers C g →
        IsCalibratedAffineObject (star Λ) Cbar → CalibratedAffineRecovers Cbar (conjMetric g) →
        ∃ h : CalibratedAffineHom ι ι,
          IsCalibratedAffineComparison (conjCalibratedAffineTuple C) Cbar h ∧
          h.base =ᶠ[𝓝 (0 : MPt)] id) ∧
   -- Grand 5-way Lorentzian Reality Equivalence for arbitrary calibrated affine objects `C ∈ ℭ_Λ` (`Λ : ℝ`)
   (∀ (Λ : ℝ) (ι : Type) (C : CalibratedAffineTuple ι),
      IsCalibratedAffineObject (Λ : ℂ) C →
      ∀ (g : MetricField), CalibratedAffineRecovers C g →
        ((∃ gR : RealMetricField, IsMarkedRealLorentzEinsteinGerm Λ gR ∧
            ∃ h : MetricField, IsComplexificationOf h gR ∧ FixedMarkIsometric g h) ↔
          FixedMarkIsometric g (conjMetric g)) ∧
        (FixedMarkIsometric g (conjMetric g) ↔
          IsLorentzRealRecordPair (Λ : ℂ)
            (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g)) ∧
        (IsLorentzRealRecordPair (Λ : ℂ)
            (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) ↔
          CalibratedAffineComparable C (conjCalibratedAffineTuple C)) ∧
        (CalibratedAffineComparable C (conjCalibratedAffineTuple C) ↔
          ∃ J : CalibratedAffineHom ι ι, IsCalibratedAffineRealityInvolution C J) ∧
        (IsLorentzRealGerm g →
          ∃ J : CalibratedAffineHom ι ι, IsCalibratedAffineRealityInvolution C J ∧
            J.base =ᶠ[𝓝 (0 : MPt)] id) ∧
        (IsLorentzRealGerm g →
          ∀ J : CalibratedAffineHom ι ι,
            IsCalibratedAffineComparison C (conjCalibratedAffineTuple C) J →
            IsCalibratedAffineRealityInvolution C J ∧ J.base =ᶠ[𝓝 (0 : MPt)] id)))

end ProjectiveTwistorEinsteinGerms.Cards

end
