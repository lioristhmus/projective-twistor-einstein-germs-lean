module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_ray_affine_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_ordinary_physical_reality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1

/-!
# Theorem 2.4 Pillar 3 Packaging Definitions (`D_2_4_pillar3_arrows_defs_v1`)

Pure definition card packaging the Pillar 3 (§8.3, Definition 2.3 moving calibration `j_B`,
manuscript L242–243) propositions for unified single-`P` assembly in `T_2_4_main_correspondence_v1`:
- `HasThm83RayAffinePhysicalHom` (`T_8_3_ray_affine_physical_hom_v1`)
- `HasThm83OrdinaryPhysicalArrowsAndCalibration P` (`T_8_3_ordinary_physical_arrows_v1` at `P`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-- Theorem 8.3 ray and contact-affine physical spin arrows, 4-way Hom bijections, and groupoid laws. -/
def HasThm83RayAffinePhysicalHom : Prop :=
  -- (1) Scale-plane Gram determinant -1 and (I, X, DX) generation of the 6D fiber (all Λ : ℂ)
  ((∀ Λ : ℂ, (scalePlaneGramMatrix Λ).det = -1) ∧
    (∀ (Λ : ℂ) (ι : Type) (S : RayTuple ι), IsRayObjectT Λ S →
      match S with
      | (_, O, φ, _, _, Q, G, H, I, Y, T) =>
        ∀ (E : MPt → Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ))
          (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
          (ιI ξ : MPt → (Fin 6 → ℂ)) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ),
          (∀ᶠ x in 𝓝 (0 : MPt),
            IsRayFrameAt O φ Q G H I Y T E A ιI ξ Hm x ∧
            IsRegularNormalAt Λ A ιI ξ Hm x) →
          ∀ᶠ x in 𝓝 (0 : MPt),
            (Matrix.of ![![bundleForm (Hm x) (ιI x) (ιI x), bundleForm (Hm x) (ιI x) (ξ x)],
                         ![bundleForm (Hm x) (ξ x) (ιI x), bundleForm (Hm x) (ξ x) (ξ x)]] =
              scalePlaneGramMatrix Λ) ∧
            LinearIndependent ℂ (raySixFiberBasis A ιI ξ x) ∧
            Submodule.span ℂ (Set.range (raySixFiberBasis A ιI ξ x)) = ⊤)) ∧
  -- (2a) Existence of canonical normal charts and shrinking to IsRayPullbackAdmissible (Moving Base Pullback)
  (∀ (Λ : ℂ) (κ : Type), Fintype κ → ∀ (S₂ : RayTuple κ), IsRayObjectT Λ S₂ →
    ∀ (g₂ : MetricField), RayRecoversT S₂ g₂ →
      (∃ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
        IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂) ∧
      (∀ (hN₂ : MetricField) (ρ₀ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
        IsCanonicalNormalChartOf Λ g₂ hN₂ ρ₀ E₂ φ₂ ψ₂ →
        ∃ ρ₂ > 0, ρ₂ ≤ ρ₀ ∧ IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂)) ∧
  -- (2b) Moving ray physical comparison ↔ fixed-mark comparison into rayBasePullback
  (∀ (ι κ : Type) (S₁ : RayTuple ι) (S₂ : RayTuple κ)
      (ρ' : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
      (h : RayHom ι κ) (A : FullSpinGroup.Spin),
    IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ h A ↔
      (AnalyticAt ℂ h.1 0 ∧
        ψ₂ (h.1 0) ∈ Metric.ball (0 : Point) ρ' ∧
        φ₂ (ψ₂ (h.1 0)) = h.1 0 ∧
        HasFDerivAt h.1
          (Matrix.toLin' ((ActualNonlinearMetricPullback.jacobian φ₂ (ψ₂ (h.1 0)) *
            E₂ (ψ₂ (h.1 0))) * FullSpinGroup.vectorMatrix A)).toContinuousLinearMap 0) ∧
      IsRayComparisonT S₁ (rayBasePullback h.1 S₂)
        (id, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2)) ∧
  -- (2c) All 4 physical Hom bijections (Equiv), 6D vertical rigidity, Prop 8.1 lift, and central arrow
  (∀ (Λ : ℂ) (κ : Type), Fintype κ → ∀ (S₂ : RayTuple κ), IsRayObjectT Λ S₂ →
    ∀ (g₂ : MetricField), RayRecoversT S₂ g₂ →
      ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
        IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
        (∀ (ι : Type), Fintype ι → ∀ (S₁ : RayTuple ι), IsRayObjectT Λ S₁ →
          ∀ (g₁ : MetricField), RayRecoversT S₁ g₁ →
            ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ₂ →
              -- (i) Moving ray physical comparison → physical spin-isometry & unique short source arrow
              (∀ (h : RayHom ι κ) (A : FullSpinGroup.Spin),
                IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ h A →
                IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ h.1 A ∧
                ∃! p : Point × FullSpinGroup.Spin,
                  p.1 ∈ Metric.ball (0 : Point) ρ' ∧
                  IsSourceArrow Λ (germRecordPair Λ g₂) p.1 p.2 (germRecordPair Λ g₁) ∧
                  h.1 0 = φ₂ p.1 ∧ p.2 = A) ∧
              -- (ii) 6D vertical rigidity (germ uniqueness from (ψ, A))
              (∀ (h₁ h₂ : RayHom ι κ) (A₁ A₂ : FullSpinGroup.Spin),
                IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ h₁ A₁ →
                IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ h₂ A₂ →
                h₁.1 =ᶠ[𝓝 (0 : Point)] h₂.1 → A₁ = A₂ →
                RayPhysicalComparisonGermEq S₁ S₂ (h₁, A₁) (h₂, A₂)) ∧
              (∀ (D₁ D₂ : AffinePhysicalArrowData ι κ),
                IsAffinePhysicalSpinArrow S₁ S₂ ρ' E₂ φ₂ ψ₂ D₁ →
                IsAffinePhysicalSpinArrow S₁ S₂ ρ' E₂ φ₂ ψ₂ D₂ →
                D₁.rayHom.1 =ᶠ[𝓝 (0 : Point)] D₂.rayHom.1 → D₁.spin = D₂.spin →
                AffinePhysicalArrowGermEq S₁ S₂ D₁ D₂) ∧
              -- (iii) Short source arrow (a, A) lifts to ray & calibrated contact-affine arrows
              --       retaining I, -Λ / 3, and unique holomorphic square root of C.unit
              (∀ (a : Point) (A : FullSpinGroup.Spin),
                a ∈ Metric.ball (0 : Point) ρ' →
                IsSourceArrow Λ (germRecordPair Λ g₂) a A (germRecordPair Λ g₁) →
                ∃ D : AffinePhysicalArrowData ι κ,
                  IsAffinePhysicalSpinArrow S₁ S₂ ρ' E₂ φ₂ ψ₂ D ∧
                  D.spin = A ∧ D.rayHom.1 0 = φ₂ a ∧
                  match S₁, S₂, D.rayHom with
                  | (_, O₁, φ₁, _, _, Q₁, _, H₁, I₁, _, _),
                    (_, O₂, φ₂', _, _, _, _, H₂, I₂, _, _),
                    (_, V, V', f, _, _) =>
                    ∀ (ab₁ ab₂ : Bool) (z₀ : ℂ × ℂ) (i : ι) (j : κ),
                      AtlasInChart O₁ (Q₁ 0 ab₁ ab₂ z₀) i →
                      let y₀ := atlasCoord φ₁ (Q₁ 0 ab₁ ab₂ z₀) i
                      y₀ ∈ V i → y₀ ∈ D.V₁ i →
                      AtlasInChart O₂ (f (i, y₀)) j →
                      atlasCoord φ₂' (f (i, y₀)) j ∈ V' j →
                      atlasCoord φ₂' (f (i, y₀)) j ∈ D.V₂ j →
                      let C := D.chartAff ab₁ ab₂ z₀ i j
                      (∀ y ∈ C.ray.source,
                        bundleForm (H₁ i y) (I₁ i y) (I₁ i y) = -Λ / 3 ∧
                        bundleForm (H₂ j (C.ray y)) (I₂ j (C.ray y)) (I₂ j (C.ray y)) = -Λ / 3) ∧
                      ∀ r₀ : ℂ, r₀ ^ 2 = C.unit y₀ →
                        ∃ r : P81RayChart → ℂ, AnalyticAt ℂ r y₀ ∧ r y₀ = r₀ ∧
                          (∀ᶠ z in 𝓝 y₀, r z ≠ 0 ∧ r z ^ 2 = C.unit z) ∧
                          ∀ s : P81RayChart → ℂ, ContinuousAt s y₀ → s y₀ = r₀ →
                            (∀ᶠ z in 𝓝 y₀, s z ^ 2 = C.unit z) → s =ᶠ[𝓝 y₀] r) ∧
              -- (iv) Explicit commuting 4-way Equiv bijections of physical Hom sets
              (let Src := {p : Point × FullSpinGroup.Spin //
                  p.1 ∈ Metric.ball (0 : Point) ρ' ∧
                  IsSourceArrow Λ (germRecordPair Λ g₂) p.1 p.2 (germRecordPair Λ g₁)}
                let Met := {q : (Point → Point) × FullSpinGroup.Spin //
                  IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
                let Ray := {q : RayHom ι κ × FullSpinGroup.Spin //
                  IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
                let Aff := {D : AffinePhysicalArrowData ι κ //
                  IsAffinePhysicalSpinArrow S₁ S₂ ρ' E₂ φ₂ ψ₂ D}
                let QMet := Quot (fun q₁ q₂ : Met => PhysicalSpinArrowGermEq q₁.1 q₂.1)
                let QRay := Quot (fun q₁ q₂ : Ray => RayPhysicalComparisonGermEq S₁ S₂ q₁.1 q₂.1)
                let QAff := Quot (fun D₁ D₂ : Aff => AffinePhysicalArrowGermEq S₁ S₂ D₁.1 D₂.1)
                ∃ (eSrcMet : Src ≃ QMet) (eSrcRay : Src ≃ QRay) (eSrcAff : Src ≃ QAff)
                  (eMetRay : QMet ≃ QRay) (eRayAff : QRay ≃ QAff),
                  (∀ q : Met, (eSrcMet.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1 0), q.1.2)) ∧
                  (∀ q : Ray, (eSrcRay.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.1 0), q.1.2)) ∧
                  (∀ D : Aff, (eSrcAff.symm (Quot.mk _ D)).1 = (ψ₂ (D.1.rayHom.1 0), D.1.spin)) ∧
                  (∀ D : Aff, eRayAff.symm (Quot.mk _ D) =
                    Quot.mk _ ⟨(D.1.rayHom, D.1.spin), D.2.1⟩) ∧
                  (∀ p : Src, eMetRay (eSrcMet p) = eSrcRay p) ∧
                  (∀ p : Src, eRayAff (eSrcRay p) = eSrcAff p))) ∧
        -- (2d) Nontrivial central spin arrow on S₂
        (IsRayPhysicalComparison S₂ S₂ ρ₂ E₂ φ₂ ψ₂ (idRayHom S₂) 1 ∧
          IsRayPhysicalComparison S₂ S₂ ρ₂ E₂ φ₂ ψ₂ (idRayHom S₂) FullSpinGroup.central ∧
          ¬ RayPhysicalComparisonGermEq S₂ S₂ (idRayHom S₂, FullSpinGroup.central) (idRayHom S₂, 1) ∧
          ∃ (D_id D_cen : AffinePhysicalArrowData κ κ),
            IsAffinePhysicalSpinArrow S₂ S₂ ρ₂ E₂ φ₂ ψ₂ D_id ∧
            IsAffinePhysicalSpinArrow S₂ S₂ ρ₂ E₂ φ₂ ψ₂ D_cen ∧
            D_id.rayHom = idRayHom S₂ ∧ D_id.spin = 1 ∧
            D_cen.rayHom = idRayHom S₂ ∧ D_cen.spin = FullSpinGroup.central ∧
            ¬ AffinePhysicalArrowGermEq S₂ S₂ D_cen D_id)) ∧
  -- (3) Source-dependent composition, inverse, contact-affine coherence, and exact SL_2 × SL_2 associativity
  -- (3a) Composition across source, metric, ray, and contact-affine presentations
  ((∀ (Λ : ℂ) (ι₂ ι₃ : Type), Fintype ι₂ → Fintype ι₃ →
    ∀ (S₂ : RayTuple ι₂) (S₃ : RayTuple ι₃), IsRayObjectT Λ S₂ → IsRayObjectT Λ S₃ →
      ∀ (g₂ g₃ : MetricField), RayRecoversT S₂ g₂ → RayRecoversT S₃ g₃ →
        ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
          (hN₃ : MetricField) (ρ₃ : ℝ) (E₃ : Point → Matrix Index Index ℂ) (φ₃ ψ₃ : Point → Point),
          IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
          IsRayPullbackAdmissible Λ S₃ g₃ hN₃ ρ₃ E₃ φ₃ ψ₃ →
          ∀ (h₂₃ : RayHom ι₂ ι₃) (A : FullSpinGroup.Spin),
            IsRayPhysicalComparison S₂ S₃ ρ₃ E₃ φ₃ ψ₃ h₂₃ A →
            ∃ δ > 0, δ ≤ ρ₂ ∧
              ∀ (ι₁ : Type), Fintype ι₁ → ∀ (S₁ : RayTuple ι₁), IsRayObjectT Λ S₁ →
                ∀ (g₁ : MetricField), RayRecoversT S₁ g₁ →
                  ∀ (h₁₂ : RayHom ι₁ ι₂) (B : FullSpinGroup.Spin),
                    IsRayPhysicalComparison S₁ S₂ ρ₂ E₂ φ₂ ψ₂ h₁₂ B →
                    ψ₂ (h₁₂.1 0) ∈ Metric.ball (0 : Point) δ →
                    ∃! p : Point × FullSpinGroup.Spin,
                      IsArrowComposite hN₃ ρ₃ E₃ (ψ₃ (h₂₃.1 0)) A (ψ₂ (h₁₂.1 0)) B p.1 p.2 ∧
                      p.1 = ψ₃ (h₂₃.1 (h₁₂.1 0)) ∧
                      p.1 ∈ Metric.ball (0 : Point) ρ₃ ∧
                      IsSourceArrow Λ (germRecordPair Λ g₃) p.1 p.2 (germRecordPair Λ g₁) ∧
                      (∃ h₁₃ : RayHom ι₁ ι₃,
                        IsRayPhysicalComparison S₁ S₃ ρ₃ E₃ φ₃ ψ₃ h₁₃ p.2 ∧
                        h₁₃.1 =ᶠ[𝓝 (0 : Point)] (fun x => h₂₃.1 (h₁₂.1 x)) ∧
                        ∀ h₁₃' : RayHom ι₁ ι₃,
                          IsRayPhysicalComparison S₁ S₃ ρ₃ E₃ φ₃ ψ₃ h₁₃' p.2 →
                          h₁₃'.1 =ᶠ[𝓝 (0 : Point)] (fun x => h₂₃.1 (h₁₂.1 x)) →
                          RayPhysicalComparisonGermEq S₁ S₃ (h₁₃', p.2) (h₁₃, p.2)) ∧
                      ∀ (h₁₃ : RayHom ι₁ ι₃),
                        IsRayPhysicalComparison S₁ S₃ ρ₃ E₃ φ₃ ψ₃ h₁₃ p.2 →
                        h₁₃.1 =ᶠ[𝓝 (0 : Point)] (fun x => h₂₃.1 (h₁₂.1 x)) →
                        ∀ (V₁ : ι₁ → Set (Fin 5 → ℂ)) (Tcal₁ : ι₁ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
                          (V₂ : ι₂ → Set (Fin 5 → ℂ)) (Tcal₂ : ι₂ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
                          (V₃ : ι₃ → Set (Fin 5 → ℂ)) (Tcal₃ : ι₃ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
                          IsContactDualTranslation S₁ V₁ Tcal₁ →
                          IsContactDualTranslationAt S₂ (h₁₂.1 0) V₂ Tcal₂ →
                          IsContactDualTranslationAt S₃ (h₁₃.1 0) V₃ Tcal₃ →
                          match S₁ with
                          | (_, O₁, φ₁, _, _, Q₁, _, _, _, _, _) =>
                            ∀ (a b : Bool) (z₀ : ℂ × ℂ) (i₁ : ι₁) (i₂ : ι₂) (i₃ : ι₃)
                              (C₁₂ C₂₃ C₁₃ : P81SourceComparison),
                              AtlasInChart O₁ (Q₁ 0 a b z₀) i₁ →
                              let y₀ := atlasCoord φ₁ (Q₁ 0 a b z₀) i₁
                              y₀ ∈ C₁₂.ray.source → C₁₂.ray y₀ ∈ C₂₃.ray.source → y₀ ∈ C₁₃.ray.source →
                              IsMovingProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h₁₂ i₁ i₂ C₁₂ →
                              IsMovingProp81ChartComparison (rayBasePullback h₁₂.1 S₂) S₃
                                V₂ Tcal₂ V₃ Tcal₃
                                (fun x => h₂₃.1 (h₁₂.1 x), h₂₃.2.1, h₂₃.2.2.1,
                                  h₂₃.2.2.2.1, h₂₃.2.2.2.2.1, h₂₃.2.2.2.2.2) i₂ i₃ C₂₃ →
                              IsMovingProp81ChartComparison S₁ S₃ V₁ Tcal₁ V₃ Tcal₃ h₁₃ i₁ i₃ C₁₃ →
                              ∃ U : Set P81RayChart, IsOpen U ∧ y₀ ∈ U ∧
                                U ⊆ (C₁₂.comp C₂₃).ray.source ∧ U ⊆ C₁₃.ray.source ∧
                                Set.EqOn (C₁₂.comp C₂₃).ray C₁₃.ray U ∧
                                Set.EqOn (C₁₂.comp C₂₃).unit C₁₃.unit U ∧
                                Set.EqOn (C₁₂.comp C₂₃).shift C₁₃.shift U ∧
                                Set.EqOn (C₁₂.comp C₂₃).affine C₁₃.affine (U ×ˢ Set.univ)) ∧
   -- (3b) Inverse law (-A⁻¹ a, A⁻¹) across source, metric, ray, and contact-affine presentations
   (∀ (Λ : ℂ) (ι₂ : Type), Fintype ι₂ → ∀ (S₂ : RayTuple ι₂), IsRayObjectT Λ S₂ →
      ∀ (g₂ : MetricField), RayRecoversT S₂ g₂ →
        ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
          (A : FullSpinGroup.Spin),
          IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
          ∃ δ > 0, δ ≤ ρ₂ ∧
            ∀ (ι₁ : Type), Fintype ι₁ → ∀ (S₁ : RayTuple ι₁), IsRayObjectT Λ S₁ →
              ∀ (g₁ : MetricField), RayRecoversT S₁ g₁ →
                ∀ (hN₁ : MetricField) (ρ₁ : ℝ) (E₁ : Point → Matrix Index Index ℂ) (φ₁ ψ₁ : Point → Point),
                  IsRayPullbackAdmissible Λ S₁ g₁ hN₁ ρ₁ E₁ φ₁ ψ₁ →
                  ∀ (h₁₂ : RayHom ι₁ ι₂),
                    IsRayPhysicalComparison S₁ S₂ ρ₂ E₂ φ₂ ψ₂ h₁₂ A →
                    ψ₂ (h₁₂.1 0) ∈ Metric.ball (0 : Point) δ →
                    (inverseInstruction (ψ₂ (h₁₂.1 0)) A).1 ∈ Metric.ball (0 : Point) ρ₁ →
                    let a := ψ₂ (h₁₂.1 0)
                    IsArrowComposite hN₂ ρ₂ E₂ a A
                      (inverseInstruction a A).1 (inverseInstruction a A).2 0 1 ∧
                    IsSourceArrow Λ (germRecordPair Λ g₁)
                      (inverseInstruction a A).1 (inverseInstruction a A).2 (germRecordPair Λ g₂) ∧
                    (∃ (h₁₂' : RayHom ι₁ ι₂) (h₂₁ : RayHom ι₂ ι₁),
                      RayPhysicalComparisonGermEq S₁ S₂ (h₁₂, A) (h₁₂', A) ∧
                      IsRayPhysicalComparison S₁ S₂ ρ₂ E₂ φ₂ ψ₂ h₁₂' A ∧
                      IsRayPhysicalComparison S₂ S₁ ρ₁ E₁ φ₁ ψ₁ h₂₁ A⁻¹ ∧
                      h₂₁.1 0 = φ₁ (inverseInstruction a A).1 ∧
                      (fun y => h₁₂'.1 (h₂₁.1 y)) =ᶠ[𝓝 (0 : Point)] id ∧
                      (fun x => h₂₁.1 (h₁₂'.1 x)) =ᶠ[𝓝 (0 : Point)] id ∧
                      (fun x => h₂₁.1 (h₁₂.1 x)) =ᶠ[𝓝 (0 : Point)] id) ∧
                    (∃ h_rev : RayHom ι₂ ι₁,
                      IsRayComparisonT (rayBasePullback h₁₂.1 S₂) S₁ h_rev ∧
                      h_rev.1 =ᶠ[𝓝 (0 : Point)] id ∧
                      ∀ (V₁ : ι₁ → Set (Fin 5 → ℂ)) (Tcal₁ : ι₁ → (Fin 5 → ℂ) → (Fin 6 → ℂ))
                        (V₂ : ι₂ → Set (Fin 5 → ℂ)) (Tcal₂ : ι₂ → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
                        IsContactDualTranslation S₁ V₁ Tcal₁ →
                        IsContactDualTranslationAt S₂ (h₁₂.1 0) V₂ Tcal₂ →
                        match S₁ with
                        | (_, O₁, φ₁', _, _, Q₁, _, _, _, _, _) =>
                          ∀ (ab₁ ab₂ : Bool) (z₀ : ℂ × ℂ) (i : ι₁) (j : ι₂)
                            (C₁₂ C_rev : P81SourceComparison),
                            AtlasInChart O₁ (Q₁ 0 ab₁ ab₂ z₀) i →
                            let y₀ := atlasCoord φ₁' (Q₁ 0 ab₁ ab₂ z₀) i
                            y₀ ∈ C₁₂.ray.source → C₁₂.ray y₀ ∈ C_rev.ray.source →
                            IsMovingProp81ChartComparison S₁ S₂ V₁ Tcal₁ V₂ Tcal₂ h₁₂ i j C₁₂ →
                            IsProp81ChartComparison (rayBasePullback h₁₂.1 S₂) S₁
                              V₂ Tcal₂ V₁ Tcal₁ h_rev j i C_rev →
                            ∃ W : Set P81RayChart, IsOpen W ∧ C₁₂.ray y₀ ∈ W ∧
                              W ⊆ C_rev.ray.source ∧ W ⊆ C₁₂.inverse.ray.source ∧
                              Set.EqOn C_rev.ray C₁₂.inverse.ray W ∧
                              Set.EqOn C_rev.unit C₁₂.inverse.unit W ∧
                              Set.EqOn C_rev.shift C₁₂.inverse.shift W ∧
                              Set.EqOn C_rev.affine C₁₂.inverse.affine (W ×ˢ Set.univ))) ∧
   -- (3c) Exact SL_2 × SL_2 associativity on source instructions and ray physical comparisons
   (∀ (Λ : ℂ) (ι₂ ι₃ : Type), Fintype ι₂ → Fintype ι₃ →
      ∀ (S₂ : RayTuple ι₂) (S₃ : RayTuple ι₃), IsRayObjectT Λ S₂ → IsRayObjectT Λ S₃ →
        ∀ (g₂ g₃ : MetricField), RayRecoversT S₂ g₂ → RayRecoversT S₃ g₃ →
          ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point)
            (hN₃ : MetricField) (ρ₃ : ℝ) (E₃ : Point → Matrix Index Index ℂ) (φ₃ ψ₃ : Point → Point),
            IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
            IsRayPullbackAdmissible Λ S₃ g₃ hN₃ ρ₃ E₃ φ₃ ψ₃ →
            ∀ (h₂₃ : RayHom ι₂ ι₃) (A B C : FullSpinGroup.Spin),
              IsRayPhysicalComparison S₂ S₃ ρ₃ E₃ φ₃ ψ₃ h₂₃ A →
              ∃ δ > 0, δ ≤ ρ₂ ∧
                ∀ b ∈ Metric.ball (0 : Point) δ, ∀ c ∈ Metric.ball (0 : Point) δ,
                  ∃ (ab bc dL dR : Point) (AB BC LL LR : FullSpinGroup.Spin),
                    IsArrowComposite hN₃ ρ₃ E₃ (ψ₃ (h₂₃.1 0)) A b B ab AB ∧
                    IsArrowComposite hN₃ ρ₃ E₃ ab AB c C dL LL ∧
                    IsArrowComposite hN₂ ρ₂ E₂ b B c C bc BC ∧
                    IsArrowComposite hN₃ ρ₃ E₃ (ψ₃ (h₂₃.1 0)) A bc BC dR LR ∧
                    dL = dR ∧ LL = LR ∧
                    ∀ (ι₀ ι₁ : Type), Fintype ι₀ → Fintype ι₁ →
                      ∀ (S₀ : RayTuple ι₀) (S₁ : RayTuple ι₁),
                        IsRayObjectT Λ S₀ → IsRayObjectT Λ S₁ →
                        ∀ (g₀ g₁ : MetricField), RayRecoversT S₀ g₀ → RayRecoversT S₁ g₁ →
                          ∀ (hN₁ : MetricField) (ρ₁ : ℝ) (E₁ : Point → Matrix Index Index ℂ)
                            (φ₁ ψ₁ : Point → Point),
                            IsRayPullbackAdmissible Λ S₁ g₁ hN₁ ρ₁ E₁ φ₁ ψ₁ →
                            ∀ (h₁₂ : RayHom ι₁ ι₂) (h₀₁ : RayHom ι₀ ι₁)
                              (hL hR : RayHom ι₀ ι₃),
                              IsRayPhysicalComparison S₁ S₂ ρ₂ E₂ φ₂ ψ₂ h₁₂ B →
                              IsRayPhysicalComparison S₀ S₁ ρ₁ E₁ φ₁ ψ₁ h₀₁ C →
                              ψ₂ (h₁₂.1 0) = b → ψ₁ (h₀₁.1 0) = c →
                              IsRayPhysicalComparison S₀ S₃ ρ₃ E₃ φ₃ ψ₃ hL LL →
                              IsRayPhysicalComparison S₀ S₃ ρ₃ E₃ φ₃ ψ₃ hR LR →
                              hL.1 =ᶠ[𝓝 (0 : Point)] (fun x => h₂₃.1 (h₁₂.1 (h₀₁.1 x))) →
                              hR.1 =ᶠ[𝓝 (0 : Point)] (fun x => h₂₃.1 (h₁₂.1 (h₀₁.1 x))) →
                              RayPhysicalComparisonGermEq S₀ S₃ (hL, LL) (hR, LR)))

/-- Theorem 8.3 ordinary physical spin arrows, 4-layer single-`P` Hom bijections, groupoid laws, and `j_B`. -/
def HasThm83OrdinaryPhysicalArrowsAndCalibration (P : GenerationPresentation) : Prop :=
  -- (1) Independent admissibility, OrdinaryTupleComparable invariance, and representative action Γ R_{a,A} d_rec
  ((∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
      (OrdinaryTupleComparable W₁ W₂ ↔ ordinaryRecordPair Λ W₁ = ordinaryRecordPair Λ W₂)) ∧
    (∀ (Λ : ℂ) (ι₁ ι₁' ι₂ ι₂' : Type)
        (W₁ : OrdinaryTuple ι₁) (W₁' : OrdinaryTuple ι₁')
        (W₂ : OrdinaryTuple ι₂) (W₂' : OrdinaryTuple ι₂'),
      IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₁' →
      IsOrdinaryTuple Λ W₂ → IsOrdinaryTuple Λ W₂' →
      OrdinaryTupleComparable W₁ W₁' → OrdinaryTupleComparable W₂ W₂' →
      ∀ (a : Point) (A : FullSpinGroup.Spin),
        IsOrdinaryPhysicalArrow Λ W₁ a A W₂ ↔ IsOrdinaryPhysicalArrow Λ W₁' a A W₂') ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      ∃ (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
        IsMarkedEinsteinGerm Λ h ∧
        IsMarkedNormalEinsteinOn Λ h ρ ∧
        IsRadialFrameOn h ρ E ∧
        germRecordPair Λ h = ordinaryRecordPair Λ W) ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      ∀ (a : Point) (A : FullSpinGroup.Spin) (V : Spinor.FreeLists ℂ),
        IsSourceArrow Λ (ordinaryRecordPair Λ W) a A V →
        ResidueFactorialPlus (fun r => (V r).1) →
        ResidueFactorialMinus (fun r => (V r).2) →
        let W_rep := ordinaryRegister Λ (ordinaryRecordInput V)
        W_rep = ordinaryPushforward Λ a A W ∧
        IsOriginalInput (ordinaryRecordInput V) ∧
        IsOrdinaryTuple Λ W_rep ∧
        ordinaryRecordPair Λ W_rep = V ∧
        IsOrdinaryPhysicalArrow Λ W_rep a A W ∧
        IsOrdinaryRepresentativeAction Λ W a A W_rep ∧
        ∀ (ι' : Type) (W' : OrdinaryTuple ι'), IsOrdinaryTuple Λ W' →
          (IsOrdinaryPhysicalArrow Λ W' a A W ↔ OrdinaryTupleComparable W' W_rep) ∧
          (OrdinaryTupleComparable W' W_rep ↔ OrdinaryTupleComparable W_rep W') ∧
          (IsOrdinaryPhysicalArrow Λ W' a A W ↔ IsOrdinaryRepresentativeAction Λ W a A W')) ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      ∀ (h : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ),
        IsMarkedNormalEinsteinOn Λ h ρh →
        IsRadialFrameOn h ρh Eh →
        germRecordPair Λ h = ordinaryRecordPair Λ W →
        ∀ a ∈ Metric.ball (0 : Point) ρh, ∀ A : FullSpinGroup.Spin,
          let V := ordinarySourceTarget Λ (ordinaryRecordPair Λ W) a A
          let W_rep := ordinaryPushforward Λ a A W
          IsSourceArrow Λ (ordinaryRecordPair Λ W) a A V ∧
          V = germRecordPairAt Λ h Eh a A ∧
          ResidueFactorialPlus (fun r => (V r).1) ∧
          ResidueFactorialMinus (fun r => (V r).2) ∧
          IsOriginalInput (ordinaryRecordInput V) ∧
          IsOrdinaryTuple Λ W_rep ∧
          ordinaryRecordPair Λ W_rep = V ∧
          IsOrdinaryPhysicalArrow Λ W_rep a A W ∧
          IsOrdinaryRepresentativeAction Λ W a A W_rep ∧
          ∀ (ι' : Type) (W' : OrdinaryTuple ι'), IsOrdinaryTuple Λ W' →
            (IsOrdinaryPhysicalArrow Λ W' a A W ↔ OrdinaryTupleComparable W' W_rep) ∧
            (OrdinaryTupleComparable W' W_rep ↔ OrdinaryTupleComparable W_rep W') ∧
            (IsOrdinaryPhysicalArrow Λ W' a A W ↔ IsOrdinaryRepresentativeAction Λ W a A W')) ∧
    (∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W : OrdinaryTuple ι₁) (W' : OrdinaryTuple ι₂),
      IsOrdinaryTuple Λ W → IsOrdinaryTuple Λ W' →
      ∀ (a : Point) (A : FullSpinGroup.Spin),
        IsOrdinaryPhysicalArrow Λ W' a A W →
        IsOriginalInput (ordinaryRecordInput (ordinaryRecordPair Λ W')) ∧
        IsOrdinaryTuple Λ (ordinaryPushforward Λ a A W) ∧
        OrdinaryTupleComparable W' (ordinaryPushforward Λ a A W) ∧
        OrdinaryTupleComparable (ordinaryPushforward Λ a A W) W' ∧
        IsOrdinaryRepresentativeAction Λ W a A W')) ∧
  -- (2) 4-layer physical spin-isometry Hom bijections (Equiv) and nontrivial central arrow
  ((∀ (Λ : ℂ) (ιW₁ ιW₂ ιS₁ ιS₂ : Type), Fintype ιS₁ → Fintype ιS₂ →
      ∀ (W₁ : OrdinaryTuple ιW₁) (W₂ : OrdinaryTuple ιW₂),
        IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
        ∀ (S₁ : RayTuple ιS₁) (S₂ : RayTuple ιS₂),
          IsRayObjectT Λ S₁ → IsRayObjectT Λ S₂ →
          ∀ (g₁ g₂ : MetricField),
            RayRecoversT S₁ g₁ → RayRecoversT S₂ g₂ →
            germRecordPair Λ g₁ = ordinaryRecordPair Λ W₁ →
            germRecordPair Λ g₂ = ordinaryRecordPair Λ W₂ →
            ∀ (hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
              IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ →
              ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ₂ →
                let Ord := {p : Point × FullSpinGroup.Spin //
                  p.1 ∈ Metric.ball (0 : Point) ρ' ∧ IsOrdinaryPhysicalArrow Λ W₁ p.1 p.2 W₂}
                let Src := {p : Point × FullSpinGroup.Spin //
                  p.1 ∈ Metric.ball (0 : Point) ρ' ∧
                  IsSourceArrow Λ (germRecordPair Λ g₂) p.1 p.2 (germRecordPair Λ g₁)}
                let Met := {q : (Point → Point) × FullSpinGroup.Spin //
                  IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
                let Ray := {q : RayHom ιS₁ ιS₂ × FullSpinGroup.Spin //
                  IsRayPhysicalComparison S₁ S₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
                let Aff := {D : AffinePhysicalArrowData ιS₁ ιS₂ //
                  IsAffinePhysicalSpinArrow S₁ S₂ ρ' E₂ φ₂ ψ₂ D}
                let QMet := Quot (fun q₁ q₂ : Met => PhysicalSpinArrowGermEq q₁.1 q₂.1)
                let QRay := Quot (fun q₁ q₂ : Ray => RayPhysicalComparisonGermEq S₁ S₂ q₁.1 q₂.1)
                let QAff := Quot (fun D₁ D₂ : Aff => AffinePhysicalArrowGermEq S₁ S₂ D₁.1 D₂.1)
                ∃ (eOrdSrc : Ord ≃ Src) (eOrdMet : Ord ≃ QMet)
                  (eOrdRay : Ord ≃ QRay) (eOrdAff : Ord ≃ QAff)
                  (eMetRay : QMet ≃ QRay) (eRayAff : QRay ≃ QAff),
                  (∀ p : Ord, (eOrdSrc p).1 = p.1) ∧
                  (∀ q : Met, (eOrdMet.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1 0), q.1.2)) ∧
                  (∀ q : Ray, (eOrdRay.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.1 0), q.1.2)) ∧
                  (∀ D : Aff, (eOrdAff.symm (Quot.mk _ D)).1 = (ψ₂ (D.1.rayHom.1 0), D.1.spin)) ∧
                  (∀ D : Aff, eRayAff.symm (Quot.mk _ D) =
                    Quot.mk _ ⟨(D.1.rayHom, D.1.spin), D.2.1⟩) ∧
                  (∀ p : Ord, eMetRay (eOrdMet p) = eOrdRay p) ∧
                  (∀ p : Ord, eRayAff (eOrdRay p) = eOrdAff p)) ∧
    (
      ∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
        IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
        HasSinglePUnifiedGeneration P (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₁)) ∧
        HasSinglePUnifiedGeneration P (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₂)) ∧
        (∃ (Wc₁ : CartanGenerationWitness 0) (B₁ : AnalyticGenerationNormalization 0),
          IsGeneratedRayAtOne (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₁)) Wc₁ B₁ 0) ∧
        (∃ (Wc₂ : CartanGenerationWitness 0) (B₂ : AnalyticGenerationNormalization 0),
          IsGeneratedRayAtOne (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₂)) Wc₂ B₂ 0) ∧
        ∀ (Wc₁ Wc₂ : CartanGenerationWitness 0)
          (B₁ B₂ : AnalyticGenerationNormalization 0),
          IsGeneratedRayAtOne (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₁)) Wc₁ B₁ 0 →
          IsGeneratedRayAtOne (singleGenerationInput Λ (ordinaryTupleDecodeInput Λ W₂)) Wc₂ B₂ 0 →
          ∃ (g₁ g₂ hN₂ : MetricField) (ρ₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ) (φ₂ ψ₂ : Point → Point),
            RayRecoversT (B₁.ray 0 1) g₁ ∧
            RayRecoversT (B₂.ray 0 1) g₂ ∧
            germRecordPair Λ g₁ = ordinaryRecordPair Λ W₁ ∧
            germRecordPair Λ g₂ = ordinaryRecordPair Λ W₂ ∧
            IsRayPullbackAdmissible Λ (B₂.ray 0 1) g₂ hN₂ ρ₂ E₂ φ₂ ψ₂ ∧
            ∀ (ρ' : ℝ), 0 < ρ' → ρ' ≤ ρ₂ →
              let Ord := {p : Point × FullSpinGroup.Spin //
                p.1 ∈ Metric.ball (0 : Point) ρ' ∧ IsOrdinaryPhysicalArrow Λ W₁ p.1 p.2 W₂}
              let Met := {q : (Point → Point) × FullSpinGroup.Spin //
                IsGeneralPhysicalSpinIsometry g₁ g₂ ρ' E₂ φ₂ ψ₂ q.1 q.2}
              let Ray := {q : RayHom K5Chart K5Chart × FullSpinGroup.Spin //
                IsRayPhysicalComparison (B₁.ray 0 1) (B₂.ray 0 1) ρ' E₂ φ₂ ψ₂ q.1 q.2}
              let Aff := {D : AffinePhysicalArrowData K5Chart K5Chart //
                IsAffinePhysicalSpinArrow (B₁.ray 0 1) (B₂.ray 0 1) ρ' E₂ φ₂ ψ₂ D}
              let QMet := Quot (fun q₁ q₂ : Met => PhysicalSpinArrowGermEq q₁.1 q₂.1)
              let QRay := Quot (fun q₁ q₂ : Ray =>
                RayPhysicalComparisonGermEq (B₁.ray 0 1) (B₂.ray 0 1) q₁.1 q₂.1)
              let QAff := Quot (fun D₁ D₂ : Aff =>
                AffinePhysicalArrowGermEq (B₁.ray 0 1) (B₂.ray 0 1) D₁.1 D₂.1)
              ∃ (eOrdMet : Ord ≃ QMet) (eOrdRay : Ord ≃ QRay) (eOrdAff : Ord ≃ QAff)
                (eMetRay : QMet ≃ QRay) (eRayAff : QRay ≃ QAff),
                (∀ q : Met, (eOrdMet.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1 0), q.1.2)) ∧
                (∀ q : Ray, (eOrdRay.symm (Quot.mk _ q)).1 = (ψ₂ (q.1.1.1 0), q.1.2)) ∧
                (∀ D : Aff, (eOrdAff.symm (Quot.mk _ D)).1 = (ψ₂ (D.1.rayHom.1 0), D.1.spin)) ∧
                (∀ p : Ord, eMetRay (eOrdMet p) = eOrdRay p) ∧
                (∀ p : Ord, eRayAff (eOrdRay p) = eOrdAff p)) ∧
    (((0 : Point), FullSpinGroup.central) ≠ ((0 : Point), (1 : FullSpinGroup.Spin)) ∧
      ∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
        IsOrdinaryPhysicalArrow Λ W 0 1 W ∧
        IsOrdinaryPhysicalArrow Λ W 0 FullSpinGroup.central W ∧
        OrdinaryTupleComparable (ordinaryPushforward Λ 0 1 W) W ∧
        OrdinaryTupleComparable W (ordinaryPushforward Λ 0 1 W) ∧
        OrdinaryTupleComparable (ordinaryPushforward Λ 0 FullSpinGroup.central W) W ∧
        OrdinaryTupleComparable W (ordinaryPushforward Λ 0 FullSpinGroup.central W))) ∧
  -- (3) Source-dependent composition, inverse, exact SL_2 × SL_2 associativity, and Theorem 7.4 counit diagrams
  ((∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
      ∀ (a : Point) (A : FullSpinGroup.Spin),
        IsOrdinaryPhysicalArrow Λ W₁ a A W₂ ↔
          IsOrdinaryPhysicalArrow Λ W₂ (inverseInstruction a A).1 (inverseInstruction a A).2 W₁) ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      ∀ (h : MetricField) (ρh : ℝ) (Eh : Point → Matrix Index Index ℂ),
        IsMarkedNormalEinsteinOn Λ h ρh →
        IsRadialFrameOn h ρh Eh →
        germRecordPair Λ h = ordinaryRecordPair Λ W →
        ∀ a ∈ Metric.ball (0 : Point) ρh, ∀ A : FullSpinGroup.Spin,
          IsArrowComposite h ρh Eh a A (inverseInstruction a A).1 (inverseInstruction a A).2 0 1 ∧
          IsArrowComposite h ρh Eh a A 0 1 a A ∧
          IsArrowComposite h ρh Eh a A 0 FullSpinGroup.central a (A * FullSpinGroup.central) ∧
          IsArrowComposite h ρh Eh 0 1 a A a A ∧
          IsArrowComposite h ρh Eh 0 FullSpinGroup.central a A a (FullSpinGroup.central * A) ∧
          IsOrdinaryPhysicalArrow Λ W
            (inverseInstruction a A).1 (inverseInstruction a A).2
            (ordinaryPushforward Λ a A W) ∧
          OrdinaryTupleComparable
            (ordinaryPushforward Λ (inverseInstruction a A).1 (inverseInstruction a A).2
              (ordinaryPushforward Λ a A W)) W ∧
          OrdinaryTupleComparable W
            (ordinaryPushforward Λ (inverseInstruction a A).1 (inverseInstruction a A).2
              (ordinaryPushforward Λ a A W))) ∧
    (∀ (Λ : ℂ) (ι₂ ι₃ : Type) (W₂ : OrdinaryTuple ι₂) (W₃ : OrdinaryTuple ι₃),
      IsOrdinaryTuple Λ W₂ → IsOrdinaryTuple Λ W₃ →
      ∀ (h₃ h₂ : MetricField) (ρ₃ ρ₂ : ℝ)
        (E₃ E₂ : Point → Matrix Index Index ℂ),
        IsMarkedNormalEinsteinOn Λ h₃ ρ₃ →
        IsRadialFrameOn h₃ ρ₃ E₃ →
        germRecordPair Λ h₃ = ordinaryRecordPair Λ W₃ →
        IsMarkedNormalEinsteinOn Λ h₂ ρ₂ →
        IsRadialFrameOn h₂ ρ₂ E₂ →
        germRecordPair Λ h₂ = ordinaryRecordPair Λ W₂ →
        ∀ (a : Point) (A : FullSpinGroup.Spin),
          a ∈ Metric.ball (0 : Point) ρ₃ →
          IsOrdinaryPhysicalArrow Λ W₂ a A W₃ →
          ∃ δ > 0, δ ≤ ρ₂ ∧
            (∀ (ι₁ : Type) (W₁ : OrdinaryTuple ι₁), IsOrdinaryTuple Λ W₁ →
              ∀ (b : Point) (B : FullSpinGroup.Spin),
                b ∈ Metric.ball (0 : Point) δ →
                IsOrdinaryPhysicalArrow Λ W₁ b B W₂ →
                ∃! p : Point × FullSpinGroup.Spin,
                  IsArrowComposite h₃ ρ₃ E₃ a A b B p.1 p.2 ∧
                  p.1 ∈ Metric.ball (0 : Point) ρ₃ ∧
                  IsOrdinaryPhysicalArrow Λ W₁ p.1 p.2 W₃) ∧
            (∀ b ∈ Metric.ball (0 : Point) δ, ∀ B : FullSpinGroup.Spin,
              ∃! p : Point × FullSpinGroup.Spin,
                IsArrowComposite h₃ ρ₃ E₃ a A b B p.1 p.2 ∧
                p.1 ∈ Metric.ball (0 : Point) ρ₃ ∧
                OrdinaryTupleComparable
                  (ordinaryPushforward Λ b B (ordinaryPushforward Λ a A W₃))
                  (ordinaryPushforward Λ p.1 p.2 W₃) ∧
                OrdinaryTupleComparable
                  (ordinaryPushforward Λ p.1 p.2 W₃)
                  (ordinaryPushforward Λ b B (ordinaryPushforward Λ a A W₃)))) ∧
    (∀ (Λ : ℂ) (ι₂ ι₃ : Type) (W₂ : OrdinaryTuple ι₂) (W₃ : OrdinaryTuple ι₃),
      IsOrdinaryTuple Λ W₂ → IsOrdinaryTuple Λ W₃ →
      ∀ (h₃ h₂ : MetricField) (ρ₃ ρ₂ : ℝ)
        (E₃ E₂ : Point → Matrix Index Index ℂ),
        IsMarkedNormalEinsteinOn Λ h₃ ρ₃ →
        IsRadialFrameOn h₃ ρ₃ E₃ →
        germRecordPair Λ h₃ = ordinaryRecordPair Λ W₃ →
        IsMarkedNormalEinsteinOn Λ h₂ ρ₂ →
        IsRadialFrameOn h₂ ρ₂ E₂ →
        germRecordPair Λ h₂ = ordinaryRecordPair Λ W₂ →
        ∀ (a : Point) (A B C : FullSpinGroup.Spin),
          a ∈ Metric.ball (0 : Point) ρ₃ →
          IsOrdinaryPhysicalArrow Λ W₂ a A W₃ →
          ∃ δ > 0, δ ≤ ρ₂ ∧
            (∀ b ∈ Metric.ball (0 : Point) δ, ∀ c ∈ Metric.ball (0 : Point) δ,
              ∃ (ab bc dL dR : Point) (AB BC LL LR : FullSpinGroup.Spin),
                IsArrowComposite h₃ ρ₃ E₃ a A b B ab AB ∧
                IsArrowComposite h₃ ρ₃ E₃ ab AB c C dL LL ∧
                IsArrowComposite h₂ ρ₂ E₂ b B c C bc BC ∧
                IsArrowComposite h₃ ρ₃ E₃ a A bc BC dR LR ∧
                dL = dR ∧ LL = LR) ∧
            (∀ (ι₁ : Type) (W₁ : OrdinaryTuple ι₁), IsOrdinaryTuple Λ W₁ →
              ∀ (h₁ : MetricField) (ρ₁ : ℝ) (E₁ : Point → Matrix Index Index ℂ),
                IsMarkedNormalEinsteinOn Λ h₁ ρ₁ →
                IsRadialFrameOn h₁ ρ₁ E₁ →
                germRecordPair Λ h₁ = ordinaryRecordPair Λ W₁ →
                ∀ b ∈ Metric.ball (0 : Point) δ,
                  IsOrdinaryPhysicalArrow Λ W₁ b B W₂ →
                  ∃ δ₂ > 0, δ₂ ≤ min δ ρ₁ ∧
                    ∀ c ∈ Metric.ball (0 : Point) δ₂,
                      ∃ (ab bc dL dR : Point) (AB BC LL LR : FullSpinGroup.Spin),
                        IsArrowComposite h₃ ρ₃ E₃ a A b B ab AB ∧
                        IsArrowComposite h₃ ρ₃ E₃ ab AB c C dL LL ∧
                        IsArrowComposite h₂ ρ₂ E₂ b B c C bc BC ∧
                        IsArrowComposite h₃ ρ₃ E₃ a A bc BC dR LR ∧
                        dL = dR ∧ LL = LR ∧
                        dL ∈ Metric.ball (0 : Point) ρ₃ ∧
                        OrdinaryTupleComparable
                          (ordinaryPushforward Λ c C
                            (ordinaryPushforward Λ b B (ordinaryPushforward Λ a A W₃)))
                          (ordinaryPushforward Λ dL LL W₃) ∧
                        OrdinaryTupleComparable
                          (ordinaryPushforward Λ dL LL W₃)
                          (ordinaryPushforward Λ c C
                            (ordinaryPushforward Λ b B (ordinaryPushforward Λ a A W₃)))))) ∧
  -- (4) Definition 2.3 moving calibration j_B : 𝒪_s(1) → 𝒪_t(1), B = -1 action, and f_L sign uniqueness
  (((∀ (B : SpinConnectionAlgebra.SpinMatrix) (a : Bool) (ζ c : ℂ),
        spinMobiusChartMult B a a ζ = spinMobiusMult B a ζ ∧
        spinMobiusChartCoord B a a ζ = spinMobius B a ζ ∧
        ordinaryDegOneMap B a a ζ c = ordinaryDegOneMapSame B a ζ c) ∧
      (∀ (a : Bool) (ζ c : ℂ),
        spinMobiusChartMult (1 : SpinConnectionAlgebra.SpinMatrix) a a ζ = 1 ∧
        spinMobiusChartCoord (1 : SpinConnectionAlgebra.SpinMatrix) a a ζ = ζ ∧
        ordinaryDegOneMap (1 : SpinConnectionAlgebra.SpinMatrix) a a ζ c = c) ∧
      (∀ (a : Bool) (ζ c : ℂ),
        spinMobiusChartMult (-1 : SpinConnectionAlgebra.SpinMatrix) a a ζ = -1 ∧
        spinMobiusChartCoord (-1 : SpinConnectionAlgebra.SpinMatrix) a a ζ = ζ ∧
        ordinaryDegOneMap (-1 : SpinConnectionAlgebra.SpinMatrix) a a ζ c = -c) ∧
      (∀ (B : SpinConnectionAlgebra.SpinMatrix) (a b : Bool) (ζ c : ℂ),
        spinMobiusChartMult (-B) a b ζ = -spinMobiusChartMult B a b ζ ∧
        spinMobiusChartCoord (-B) a b ζ = spinMobiusChartCoord B a b ζ ∧
        ordinaryDegOneMap (-B) a b ζ c = -ordinaryDegOneMap B a b ζ c) ∧
      (∀ (B₁ B₂ : SpinConnectionAlgebra.SpinMatrix) (a b d : Bool) (ζ c : ℂ),
        spinMobiusChartMult B₂ a b ζ ≠ 0 →
        spinMobiusChartMult B₁ b d (spinMobiusChartCoord B₂ a b ζ) ≠ 0 →
        spinMobiusChartMult (B₁ * B₂) a d ζ =
          spinMobiusChartMult B₁ b d (spinMobiusChartCoord B₂ a b ζ) *
            spinMobiusChartMult B₂ a b ζ ∧
        spinMobiusChartCoord (B₁ * B₂) a d ζ =
          spinMobiusChartCoord B₁ b d (spinMobiusChartCoord B₂ a b ζ) ∧
        ordinaryDegOneMap (B₁ * B₂) a d ζ c =
          ordinaryDegOneMap B₁ b d (spinMobiusChartCoord B₂ a b ζ)
            (ordinaryDegOneMap B₂ a b ζ c)) ∧
      (∀ (B : SpinConnectionAlgebra.SpinMatrix), B.det = 1 →
        ∀ (a : Bool) (ζ : ℂ), ∃ b : Bool, spinMobiusChartMult B a b ζ ≠ 0)) ∧
    (∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      let E_neg : ι → ι → (Fin 3 → ℂ) → ℂ := fun i i' y => -W.lam i i' y
      let b_id : ι → ι → (Fin 3 → ℂ) → ℂ := fun i i' y => -W.β i i' y
      (∀ i, ∀ y ∈ W.U i, E_neg i i y = -1 ∧ W.lam i i y = 1) ∧
      (∀ i i', DifferentiableOn ℂ (fun y => E_neg i i' y)
        {y | y ∈ W.U i ∧ AtlasInChart W.O (id (i, y)) i'}) ∧
      (∀ i i₂ i' i₂' y y₂, y ∈ W.U i → y₂ ∈ W.U i₂ →
        AtlasSame W.O W.φ (i, y) (i₂, y₂) →
        AtlasInChart W.O (id (i, y)) i' →
        AtlasInChart W.O (id (i₂, y₂)) i₂' →
        E_neg i₂ i₂' y₂ * W.lam i i₂ y =
          W.lam i' i₂' (atlasCoord W.φ (id (i, y)) i') * E_neg i i' y) ∧
      (∀ i i' y, y ∈ W.U i → AtlasInChart W.O (id (i, y)) i' →
        E_neg i i' y ≠ 0 ∧
        W.aK i' (atlasCoord W.φ (id (i, y)) i') *
            (transJac (fun y' => atlasCoord W.φ (id (i, y')) i') y).det =
          E_neg i i' y ^ 4 * W.aK i y ∧
        ∀ w, W.τ i' (atlasCoord W.φ (id (i, y)) i')
            (fderiv ℂ (fun y' => atlasCoord W.φ (id (i, y')) i') y w) =
          E_neg i i' y ^ 2 * W.τ i y w) ∧
      (∀ i j i' j' y, y ∈ W.O i j → y ∈ W.U i → W.φ i j y ∈ W.U j →
        AtlasInChart W.O (id (i, y)) i' → AtlasInChart W.O (id (j, W.φ i j y)) j' →
        W.β i j y - E_neg i i' y ^ 6 * W.β i' j' (atlasCoord W.φ (id (i, y)) i') =
          W.lam i j y ^ 6 * b_id j j' (W.φ i j y) - b_id i i' y) ∧
      IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id E_neg
        (-1 : SpinConnectionAlgebra.SpinMatrix) ∧
      IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id E_neg
        FullSpinGroup.central.2.val ∧
      IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id W.lam
        (1 : SpinConnectionAlgebra.SpinMatrix) ∧
      ¬ IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id E_neg
        (1 : SpinConnectionAlgebra.SpinMatrix) ∧
      ¬ IsOrdinaryMovingCalibration W.O W.φ W.ℓ W.κ W.O W.φ W.ℓ W.κ W.U id W.lam
        (-1 : SpinConnectionAlgebra.SpinMatrix)) ∧
    (∀ (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsOrdinaryDataPartial W₁.U W₁.O W₁.φ W₁.ℓ W₁.lam W₁.aK W₁.τ W₁.β W₁.κ →
      IsOrdinaryDataPartial W₂.U W₂.O W₂.φ W₂.ℓ W₂.lam W₂.aK W₂.τ W₂.β W₂.κ →
      ∀ (B : SpinConnectionAlgebra.SpinMatrix), B.det = 1 →
        ∀ (V : ι₁ → Set (Fin 3 → ℂ)) (f : ι₁ × (Fin 3 → ℂ) → ι₂ × (Fin 3 → ℂ)),
          IsAtlasNbhd W₁.U W₁.O W₁.φ V {p | ∃ a ζ, p = W₁.ℓ 0 a ζ} →
          IsAtlasMapOn W₁.O W₁.φ W₂.O W₂.φ V f →
          (∀ (a b : Bool) (ζ : ℂ), spinMobiusChartMult B a b ζ ≠ 0 →
            AtlasMapsTo W₁.O W₁.φ W₂.O W₂.φ V f (W₁.ℓ 0 a ζ)
              (W₂.ℓ 0 b (spinMobiusChartCoord B a b ζ))) →
          (∀ (W₁' W₂' : ι₁ → Set (Fin 3 → ℂ)) (E₁ E₂ : ι₁ → ι₂ → (Fin 3 → ℂ) → ℂ),
            IsAtlasNbhd W₁.U W₁.O W₁.φ W₁' {p | ∃ a ζ, p = W₁.ℓ 0 a ζ} →
            IsAtlasNbhd W₁.U W₁.O W₁.φ W₂' {p | ∃ a ζ, p = W₁.ℓ 0 a ζ} →
            (∀ i, W₁' i ⊆ V i) → (∀ i, W₂' i ⊆ V i) →
            (∀ i i', DifferentiableOn ℂ (E₁ i i')
              {y | y ∈ W₁' i ∧ AtlasInChart W₂.O (f (i, y)) i'}) →
            (∀ i i', DifferentiableOn ℂ (E₂ i i')
              {y | y ∈ W₂' i ∧ AtlasInChart W₂.O (f (i, y)) i'}) →
            (∀ i i₂ i' i₂' y y₂, y ∈ W₁' i → y₂ ∈ W₁' i₂ →
              AtlasSame W₁.O W₁.φ (i, y) (i₂, y₂) →
              AtlasInChart W₂.O (f (i, y)) i' → AtlasInChart W₂.O (f (i₂, y₂)) i₂' →
              E₁ i₂ i₂' y₂ * W₁.lam i i₂ y =
                W₂.lam i' i₂' (atlasCoord W₂.φ (f (i, y)) i') * E₁ i i' y) →
            (∀ i i₂ i' i₂' y y₂, y ∈ W₂' i → y₂ ∈ W₂' i₂ →
              AtlasSame W₁.O W₁.φ (i, y) (i₂, y₂) →
              AtlasInChart W₂.O (f (i, y)) i' → AtlasInChart W₂.O (f (i₂, y₂)) i₂' →
              E₂ i₂ i₂' y₂ * W₁.lam i i₂ y =
                W₂.lam i' i₂' (atlasCoord W₂.φ (f (i, y)) i') * E₂ i i' y) →
            (∀ i i' y, y ∈ W₁' i → AtlasInChart W₂.O (f (i, y)) i' →
              E₁ i i' y ≠ 0 ∧
              W₂.aK i' (atlasCoord W₂.φ (f (i, y)) i') *
                  (transJac (fun y' => atlasCoord W₂.φ (f (i, y')) i') y).det =
                E₁ i i' y ^ 4 * W₁.aK i y) →
            (∀ i i' y, y ∈ W₂' i → AtlasInChart W₂.O (f (i, y)) i' →
              E₂ i i' y ≠ 0 ∧
              W₂.aK i' (atlasCoord W₂.φ (f (i, y)) i') *
                  (transJac (fun y' => atlasCoord W₂.φ (f (i, y')) i') y).det =
                E₂ i i' y ^ 4 * W₁.aK i y) →
            IsOrdinaryMovingCalibration W₁.O W₁.φ W₁.ℓ W₁.κ W₂.O W₂.φ W₂.ℓ W₂.κ W₁' f E₁ B →
            IsOrdinaryMovingCalibration W₁.O W₁.φ W₁.ℓ W₁.κ W₂.O W₂.φ W₂.ℓ W₂.κ W₂' f E₂ B →
            ∃ W₀ : ι₁ → Set (Fin 3 → ℂ),
              IsAtlasNbhd W₁.U W₁.O W₁.φ W₀ {p | ∃ a ζ, p = W₁.ℓ 0 a ζ} ∧
              (∀ i, W₀ i ⊆ W₁' i) ∧
              ∀ i i₂ i' i₂' y y₂, y ∈ W₁' i → y₂ ∈ W₂' i₂ →
                AtlasIn W₁.O W₁.φ W₀ (i, y) → AtlasSame W₁.O W₁.φ (i, y) (i₂, y₂) →
                AtlasInChart W₂.O (f (i, y)) i' → AtlasInChart W₂.O (f (i₂, y₂)) i₂' →
                E₂ i₂ i₂' y₂ * W₁.lam i i₂ y =
                  W₂.lam i' i₂' (atlasCoord W₂.φ (f (i, y)) i') * E₁ i i' y) ∧
          (∀ (W₁' : ι₁ → Set (Fin 3 → ℂ)) (E : ι₁ → ι₂ → (Fin 3 → ℂ) → ℂ),
            IsAtlasNbhd W₁.U W₁.O W₁.φ W₁' {p | ∃ a ζ, p = W₁.ℓ 0 a ζ} →
            (∀ i, W₁' i ⊆ V i) →
            IsOrdinaryMovingCalibration W₁.O W₁.φ W₁.ℓ W₁.κ W₂.O W₂.φ W₂.ℓ W₂.κ W₁' f E B →
            IsOrdinaryMovingCalibration W₁.O W₁.φ W₁.ℓ W₁.κ W₂.O W₂.φ W₂.ℓ W₂.κ W₁' f
              (fun i i' y => -E i i' y) (-B) ∧
            ¬ IsOrdinaryMovingCalibration W₁.O W₁.φ W₁.ℓ W₁.κ W₂.O W₂.φ W₂.ℓ W₂.κ W₁' f
              (fun i i' y => -E i i' y) B)))

end ProjectiveTwistorEinsteinGerms.Cards

end
