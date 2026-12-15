module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 / S3 Helper Card S3.2a1: Schwarz-Reflection Closure, Local Gluing, `h4AdUnit` Preservation, and Raw Shifted Contact Quantization
(`T_h_4c2d_lorentz_family_schwarz_and_raw_quant_v1`)

Pure statement card (imports ONLY already-registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division
by `Λ`; zero legacy V2/order-0 predicates) providing the first foundation layer for S3 Helper S3.2:

1. **(1a)** Schwarz-reflection closure of `f4FamilyIsAnalytic` under `p ↦ h4ConjParamV1 p` and
   `f1ZConj` (preserving uniform Gevrey-1 factorial bounds), plus Schwarz-reflection
   `AnalyticOnNhd ℂ` closure on `H1PassiveParameterV1 k × P9Pt` (`→ ℂ` and `→ P9Pt`);
2. **(1b)** Local-to-global gluing of `f4FamilyIsAnalytic` over open conic product covers;
3. **(1c)** Preservation of `f4FamilyIsAnalytic` under sheaf-local inner conjugation `h4AdUnit`
   by a jointly holomorphic normalized unitary family `P`;
4. **(1d-raw)** Shifted family sheaf-local contact quantization around arbitrary `(μ₀, y₀')` with
   4-tube nested inverses `(U_src, U_tgt, U_rev, U_inv)` (with `Φ_sym ∘ ΦInv_sym = id` on all of
   `U_src` and `f4FamilyIsAnalytic` preservation on `Ω'`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.2a1: Schwarz-reflection closure, local gluing, `h4AdUnit` preservation, and raw
shifted family sheaf-local contact quantization. -/
def T_h_4c2d_lorentz_family_schwarz_and_raw_quant_v1 : Prop :=
  -- (1a) Schwarz-reflection closure of `f4FamilyIsAnalytic` and `AnalyticOnNhd ℂ`.
  ((∀ {k : ℕ} (d : ℤ) (Ω_m : Set (H1PassiveParameterV1 k)) (U : Set F1PhasePt)
      (A : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω_m →
      f4FamilyIsAnalytic d (h4ConjParamV1 ⁻¹' Ω_m) U A →
      f4FamilyIsAnalytic d Ω_m (f1ConjPhaseSet U)
        (fun p : H1PassiveParameterV1 k => f1ZConj (A (h4ConjParamV1 p)))) ∧
   (∀ {k : ℕ} (S : Set (H1PassiveParameterV1 k × P9Pt))
      (f : H1PassiveParameterV1 k × P9Pt → ℂ),
      AnalyticOnNhd ℂ f
        ((fun z : H1PassiveParameterV1 k × P9Pt => (h4ConjParamV1 z.1, conjVec z.2)) ⁻¹' S) →
      AnalyticOnNhd ℂ
        (fun z : H1PassiveParameterV1 k × P9Pt => star (f (h4ConjParamV1 z.1, conjVec z.2))) S) ∧
   (∀ {k : ℕ} (S : Set (H1PassiveParameterV1 k × P9Pt))
      (f : H1PassiveParameterV1 k × P9Pt → P9Pt),
      AnalyticOnNhd ℂ f
        ((fun z : H1PassiveParameterV1 k × P9Pt => (h4ConjParamV1 z.1, conjVec z.2)) ⁻¹' S) →
      AnalyticOnNhd ℂ
        (fun z : H1PassiveParameterV1 k × P9Pt => conjVec (f (h4ConjParamV1 z.1, conjVec z.2))) S)) ∧
  -- (1b) Local-to-global gluing of `f4FamilyIsAnalytic` over open conic product covers.
  (∀ {k : ℕ} (d : ℤ) (Ω : Set (H1PassiveParameterV1 k)) (U : Set F1PhasePt)
      (A : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω → IsOpen U → f1IsConic U →
      (∀ p ∈ Ω, ∀ q ∈ U, ∃ (Ω₁ : Set (H1PassiveParameterV1 k)) (U₁ : Set F1PhasePt),
        IsOpen Ω₁ ∧ p ∈ Ω₁ ∧ Ω₁ ⊆ Ω ∧ IsOpen U₁ ∧ f1IsConic U₁ ∧ q ∈ U₁ ∧ U₁ ⊆ U ∧
        f4FamilyIsAnalytic d Ω₁ U₁ A) →
      f4FamilyIsAnalytic d Ω U A) ∧
  -- (1c) Preservation of `f4FamilyIsAnalytic` under inner conjugation `h4AdUnit`.
  (∀ {k : ℕ} (Ω : Set (H1PassiveParameterV1 k)) (U : Set F1PhasePt)
      (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω → IsOpen U → f1IsConic U → U ⊆ f1ConicSector →
      f4FamilyIsAnalytic 0 Ω U P →
      f4FamilyIsAnalytic 0 Ω U (fun p => f1ZAdjoint 0 (P p)) →
      (∀ p ∈ Ω, g5IsNormalizedUnitary U (P p)) →
      ∀ (m : ℤ) (Q : H1PassiveParameterV1 k → F1ZSym),
        f4FamilyIsAnalytic m Ω U Q →
        f4FamilyIsAnalytic m Ω U (fun p => h4AdUnit U (P p) (Q p))) ∧
  -- (1d-raw) Shifted family sheaf-local contact quantization around arbitrary `(μ₀, y₀')`.
  (∀ {k : ℕ} (Ω_μ : Set (H1PassiveParameterV1 k)) (μ₀ : H1PassiveParameterV1 k)
      (y₀' : P9Pt) (r₀ : ℝ)
      (Φ ΦInv : H1PassiveParameterV1 k → P9Pt → P9Pt)
      (c : H1PassiveParameterV1 k → P9Pt → ℂ),
      IsOpen Ω_μ → μ₀ ∈ Ω_μ → 0 < r₀ →
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => Φ p.1 p.2)
        (Ω_μ ×ˢ Metric.ball y₀' r₀) →
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => ΦInv p.1 p.2)
        (Ω_μ ×ˢ Metric.ball (Φ μ₀ y₀') r₀) →
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => c p.1 p.2)
        (Ω_μ ×ˢ Metric.ball y₀' r₀) →
      c μ₀ y₀' ≠ 0 →
      (∀ μ ∈ Ω_μ, ∀ y ∈ Metric.ball y₀' r₀, ∀ v : P9Pt,
        p81ContactForm (Φ μ y) (fderiv ℂ (Φ μ) y v) = c μ y * p81ContactForm y v) →
      (∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ₀, y₀'), ΦInv p.1 (Φ p.1 p.2) = p.2) →
      (∀ᶠ p : H1PassiveParameterV1 k × P9Pt in 𝓝 (μ₀, Φ μ₀ y₀'), Φ p.1 (ΦInv p.1 p.2) = p.2) →
      ∃ (Ω' : Set (H1PassiveParameterV1 k)) (r_in r_src_in : ℝ)
        (U_src U_tgt U_rev U_inv : Set F1PhasePt)
        (kQ kInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
        let Φ_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
          fun μ => f1ContactSymplect (Φ μ) (c μ)
        let ΦInv_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
          fun μ => f1ContactSymplect (ΦInv μ) (fun z => (c μ (ΦInv μ z))⁻¹)
        IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω_μ ∧
        0 < r_in ∧ r_in ≤ r₀ ∧ 0 < r_src_in ∧ r_src_in ≤ r₀ ∧
        IsOpen U_src ∧ f1IsConic U_src ∧ U_src ⊆ h2ConicTube (p9ToH2Pt (Φ μ₀ y₀')) r₀ ∧
        IsOpen U_tgt ∧ f1IsConic U_tgt ∧ U_tgt ⊆ h2ConicTube (p9ToH2Pt y₀') r₀ ∧
        IsOpen U_rev ∧ f1IsConic U_rev ∧ h2ConicTube (p9ToH2Pt (Φ μ₀ y₀')) r_src_in ⊆ U_rev ∧
        U_rev ⊆ U_src ∧
        IsOpen U_inv ∧ f1IsConic U_inv ∧ h2ConicTube (p9ToH2Pt y₀') r_in ⊆ U_inv ∧
        U_inv ⊆ U_tgt ∧
        (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) U_tgt U_src) ∧
        (∀ μ ∈ Ω', Set.MapsTo (ΦInv_sym μ) U_rev U_tgt) ∧
        (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) U_inv U_rev) ∧
        (∀ μ ∈ Ω', ∀ q ∈ U_tgt, ΦInv_sym μ (Φ_sym μ q) = q) ∧
        (∀ μ ∈ Ω', ∀ z ∈ U_src, Φ_sym μ (ΦInv_sym μ z) = z) ∧
        (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_src U_tgt (kQ μ) (Φ_sym μ)) ∧
        (∀ μ ∈ Ω', f1IsSheafLocalOpMap U_tgt U_rev (kInv μ) (ΦInv_sym μ)) ∧
        (∀ μ ∈ Ω', ∀ V_src V_tgt V_rev : Set F1PhasePt,
          IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev → V_rev ⊆ V_src →
          Set.MapsTo (Φ_sym μ) V_tgt V_src → Set.MapsTo (ΦInv_sym μ) V_rev V_tgt →
          ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (kInv μ (kQ μ P)) P) ∧
        (∀ μ ∈ Ω', ∀ V_tgt V_rev V_inv : Set F1PhasePt,
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
          IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv → V_inv ⊆ V_tgt →
          Set.MapsTo (ΦInv_sym μ) V_rev V_tgt → Set.MapsTo (Φ_sym μ) V_inv V_rev →
          ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (kQ μ (kInv μ P)) P) ∧
        (∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
          (∀ μ ∈ Ω', Set.MapsTo (Φ_sym μ) V_tgt V_src) →
          f4FamilyIsAnalytic m Ω' V_src P →
          f4FamilyIsAnalytic m Ω' V_tgt (fun μ => kQ μ (P μ))) ∧
        (∀ (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
          (∀ μ ∈ Ω', Set.MapsTo (ΦInv_sym μ) V_rev V_tgt) →
          f4FamilyIsAnalytic m Ω' V_tgt P →
          f4FamilyIsAnalytic m Ω' V_rev (fun μ => kInv μ (P μ))))

end ProjectiveTwistorEinsteinGerms.Cards

end
