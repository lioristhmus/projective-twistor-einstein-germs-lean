module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_3_ray_affine_physical_hom_v1

/-!
# Section 8.3 Block RA: Ray & Contact-Affine Physical Spin Arrows and Hom Bijections (`T_8_3_ray_affine_physical_hom_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) formalizing the ray and contact-affine
layers of Theorem 8.3 (manuscript §8.3, L1641–1679, and Theorem 2.4 L242–243):

1. **6D Scale-Plane Gram Determinant `-1` & `(I, X, DX)` Fiber Generation (L1677, L1708):**
   For every numerical `Λ : ℂ` (including `Λ = 0`, no division by `Λ`),
   `(scalePlaneGramMatrix Λ).det = -1`, and for every independently admitted ray object
   `IsRayObjectT Λ S` and every reconstruction frame near `0`, `(I, X)` has Gram matrix
   `scalePlaneGramMatrix Λ` while `(I, X, DX)` is linearly independent and spans the canonical
   6-dimensional tractor fiber `ℂ⁶` at every point near `0`.
2. **Admissible Canonical Normal Chart, Moving Base Pullback, Ray & Contact-Affine Hom Bijections,
   6D Vertical Rigidity, and Nontrivial Central Spin Arrow (L1641–1653, L1664–1667, L1677):**
   - (2a) Every independently admitted ray object `S₂ : RayTuple κ` (`Fintype κ`) recovering `g₂`
     admits a canonical normal chart, and ANY canonical normal chart `(hN₂, ρ₀, E₂, φ₂, ψ₂)` of
     `g₂` shrinks to a positive admissible radius `0 < ρ₂ ≤ ρ₀` satisfying
     `IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂` (Moving Base Pullback).
   - (2b) Moving ray physical comparison ↔ fixed-mark comparison into `rayBasePullback`.
   - (2c) On every `IsRayPullbackAdmissible Λ S₂ g₂ hN₂ ρ₂ E₂ φ₂ ψ₂`, for every independent
     `S₁ : RayTuple ι` (`Fintype ι`) recovering `g₁` and every `0 < ρ' ≤ ρ₂`:
     - explicit `∃!` and mutually commuting canonical 4-way `Equiv` bijections between short source
       arrows `(a, A)`, metric physical spin-isometry germ classes, moving ray physical comparison
       germ classes, and calibrated contact-affine physical spin arrow germ classes, all retaining
       full `A ∈ SL_2 × SL_2`;
     - every moving ray comparison lifts to Proposition 8.1 contact-affine chart comparisons
       `(K, d, u)` retaining `I`, `-Λ / 3`, and unique holomorphic square root of `d`;
     - 6D vertical rigidity: fixing `(ψ, A)` fixes the ray comparison and contact-affine triples
       `(K, d, u)` uniquely as germs.
   - (2d) Nontrivial central spin arrow `(idRayHom S₂, central) ≠ (idRayHom S₂, 1)` on both ray and
     contact-affine presentations.
3. **Source-Dependent Groupoid Composition `(h_U(a, A b), K_U(a, A b) A B)`, Inverse `(-A⁻¹ a, A⁻¹)`,
   Contact-Affine `(K, d, u)` Composition/Inverse Coherence, and Exact `SL_2 × SL_2` Associativity
   across Metric, Ray, and Contact-Affine Presentations (L1655–1667).**
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

def T_8_3_ray_affine_physical_hom_v1 : Prop :=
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

end ProjectiveTwistorEinsteinGerms.Cards

end
