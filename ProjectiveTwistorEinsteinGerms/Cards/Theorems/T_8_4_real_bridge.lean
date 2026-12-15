module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_4_lorentz_reality

/-!
# Proposition 8.4, Block RB4–RB5: Real-analytic Lorentzian Einstein germ bridge

Establishes the exact mutual-inverse correspondence between independent real-analytic
marked Lorentzian Einstein four-germs (`IsMarkedRealLorentzEinsteinGerm Λ gR`) and
`σ`-invariant holomorphic marked Einstein four-germs (`IsMarkedEinsteinGerm (Λ : ℂ) g ∧
IsLorentzRealGerm g`), together with fixed-mark isometry germ rigidity and the induced
equivalence of real and complex fixed-mark isometry classes:
1. every real-analytic marked Lorentzian Einstein four-germ complexifies to a unique
   (up to `=ᶠ[𝓝 0]`) `σ`-invariant holomorphic marked Einstein germ whose real-slice
   restriction recovers `gR` near `0`;
2. conversely, the real-slice restriction of any `σ`-invariant holomorphic marked Einstein
   germ with real `Λ` is a real-analytic marked Lorentzian Einstein germ of which `g` is
   the complexification;
3. any two fixed-mark isometries between the same marked Einstein germs agree near `0`;
4. every fixed-mark isometry between Lorentz-real marked Einstein germs is `σ`-equivariant
   near `0`, yielding `RealFixedMarkIsometric gR hR ↔ FixedMarkIsometric g h`.
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped BigOperators Topology Matrix

def T_8_4_real_bridge : Prop :=
  (∀ (Λ : ℝ) (gR : RealMetricField), IsMarkedRealLorentzEinsteinGerm Λ gR →
    ∃ g : MetricField, IsMarkedEinsteinGerm (Λ : ℂ) g ∧ IsLorentzRealGerm g ∧
      IsComplexificationOf g gR ∧ restrictToRealMetric g =ᶠ[𝓝 (0 : RealPoint)] gR) ∧
  (∀ (Λ : ℝ) (g : MetricField), IsMarkedEinsteinGerm (Λ : ℂ) g → IsLorentzRealGerm g →
    IsMarkedRealLorentzEinsteinGerm Λ (restrictToRealMetric g) ∧
      IsComplexificationOf g (restrictToRealMetric g)) ∧
  (∀ (g₁ g₂ : MetricField) (gR : RealMetricField),
    IsComplexificationOf g₁ gR → IsComplexificationOf g₂ gR → g₁ =ᶠ[𝓝 (0 : Point)] g₂) ∧
  (∀ (Λ : ℝ) (g : MetricField) (gR : RealMetricField),
    IsMarkedRealLorentzEinsteinGerm Λ gR → IsComplexificationOf g gR →
      IsMarkedEinsteinGerm (Λ : ℂ) g) ∧
  (∀ (Λ : ℂ) (g h : MetricField) (F₁ F₂ : Point → Point),
    IsMarkedEinsteinGerm Λ g → IsMarkedEinsteinGerm Λ h →
    IsFixedMarkIsometryVia F₁ g h → IsFixedMarkIsometryVia F₂ g h →
      F₁ =ᶠ[𝓝 (0 : Point)] F₂) ∧
  (∀ (Λ : ℂ) (g h : MetricField) (F : Point → Point),
    IsMarkedEinsteinGerm Λ g → IsMarkedEinsteinGerm Λ h →
    IsLorentzRealGerm g → IsLorentzRealGerm h →
    IsFixedMarkIsometryVia F g h →
      ∀ᶠ x in 𝓝 (0 : Point), F (LorentzWavePair.sigma x) = LorentzWavePair.sigma (F x)) ∧
  (∀ (Λ : ℝ) (gR hR : RealMetricField) (g h : MetricField),
    IsMarkedRealLorentzEinsteinGerm Λ gR → IsMarkedRealLorentzEinsteinGerm Λ hR →
    IsComplexificationOf g gR → IsComplexificationOf h hR →
      (RealFixedMarkIsometric gR hR ↔ FixedMarkIsometric g h))

end ProjectiveTwistorEinsteinGerms.Cards
