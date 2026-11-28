module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_marked_isometry_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_exists_normal_isometric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_fixed_mark_isometric_trans
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_a_4_formal_marked_normal_uniqueness

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Normal coordinates on a ball give the radial condition near the mark. -/
theorem S_4_1_marked_isometry_uniqueness_v1.radial {Λ : ℂ} {g : MetricField} {ρ : ℝ}
    (hn : IsMarkedNormalEinsteinOn Λ g ρ) :
    ∀ᶠ x in 𝓝 (0 : Point), ∀ m : Index,
      (∑ a : Index, ∑ b : Index,
        connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b m *
          x a * x b) = 0 := by
  obtain ⟨hρ, _h0, hball⟩ := hn
  filter_upwards [Metric.ball_mem_nhds (0 : Point) hρ] with x hx
  exact (hball x hx).2.2.2.2

theorem S_4_1_marked_isometry_uniqueness_v1 (hN : T_4_1_exists_normal_isometric)
    (hV : T_4_1_record_fixed_mark_invariant) (hT : T_2_4_fixed_mark_isometric_trans)
    (hA : T_a_4_formal_marked_normal_uniqueness) : T_4_1_marked_isometry_uniqueness := by
  unfold T_4_1_marked_isometry_uniqueness
  intro Λ g h hg hh hp hm
  have hN' := hN
  have hV' := hV
  have hT' := hT
  have hA' := hA
  unfold T_4_1_exists_normal_isometric at hN'
  unfold T_4_1_record_fixed_mark_invariant at hV'
  unfold T_2_4_fixed_mark_isometric_trans at hT'
  unfold T_a_4_formal_marked_normal_uniqueness at hA'
  obtain ⟨g', _ρ₁, hg', hn₁, hgg', _hg'g⟩ := hN' Λ g hg
  obtain ⟨h', _ρ₂, hh', hn₂, hhh', hh'h⟩ := hN' Λ h hh
  obtain ⟨hp₁, hm₁⟩ := hV' Λ g g' hg hg' hgg'
  obtain ⟨hp₂, hm₂⟩ := hV' Λ h h' hh hh' hhh'
  have hP : germPlusRecord Λ g' = germPlusRecord Λ h' := hp₁.symm.trans (hp.trans hp₂)
  have hM : germMinusRecord Λ g' = germMinusRecord Λ h' := hm₁.symm.trans (hm.trans hm₂)
  have hpair : ∀ r, FiniteCurvature.sourceProjection r Λ
      (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
        (ActualFullRiemannJets.riemannJet g') 0) =
      FiniteCurvature.sourceProjection r Λ
      (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
        (ActualFullRiemannJets.riemannJet h') 0) := by
    intro r
    exact Prod.ext (congrFun hP r) (congrFun hM r)
  obtain ⟨hg'A, hg'S, hg'0, hg'E⟩ := hg'
  obtain ⟨hh'A, hh'S, hh'0, hh'E⟩ := hh'
  have he : g' =ᶠ[𝓝 (0 : Point)] h' :=
    hA'.2.2 g' h' Λ hg'A hh'A hg'S hh'S hg'0 hh'0 hg'E hh'E
      (S_4_1_marked_isometry_uniqueness_v1.radial hn₁)
      (S_4_1_marked_isometry_uniqueness_v1.radial hn₂) hpair
  exact hT'.1 g g' h hgg' (hT'.1 g' h' h (hT'.2 g' h' he) hh'h)

end ProjectiveTwistorEinsteinGerms.Cards
