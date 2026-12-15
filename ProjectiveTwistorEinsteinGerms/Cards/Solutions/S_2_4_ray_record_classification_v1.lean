module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_ray_record_classification
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_b_ray_object_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ray_recognition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_einstein_germ_congr
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_fixed_mark_isometric_iff_via
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_fixed_mark_isometric_trans

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_2_4_ray_record_classification_v1
    (records : T_2_4_metric_level) (realize : T_4_2_b_ray_object_exists)
    (recognize : T_4_3_ray_recognition) (germCongr : T_4_3_marked_einstein_germ_congr)
    (via : T_2_4_fixed_mark_isometric_iff_via) (compose : T_2_4_fixed_mark_isometric_trans) :
    T_2_4_ray_record_classification := by
  have witness : ∀ (ι κ : Type) (S : RayTuple ι) (S' : RayTuple κ),
      RayComparableT S S' ↔ ∃ h : RayHom ι κ, IsRayComparisonT S S' h := by
    intro ι κ S S'
    rcases S with ⟨U, O, φ, α, c, Q, G, H, I, Y, T⟩
    rcases S' with ⟨U', O', φ', α', c', Q', G', H', I', Y', T'⟩
    constructor
    · rintro ⟨ψ, V, W, f, b, B, comp⟩
      exact ⟨⟨ψ, V, W, f, b, B⟩, comp⟩
    · rintro ⟨⟨ψ, V, W, f, b, B⟩, comp⟩
      exact ⟨ψ, V, W, f, b, B, comp⟩
  intro Λ
  have marked : ∀ (ι : Type), Fintype ι → ∀ (S : RayTuple ι), IsRayObjectT Λ S →
      ∀ g, RayRecoversT S g → IsMarkedEinsteinGerm Λ g := by
    intro ι hι S hS g hg
    obtain ⟨g₀, hrec, hEin⟩ := (recognize Λ ι hι S hS).1.1
    exact germCongr Λ g g₀ ((recognize Λ ι hι S hS).1.2 g g₀ hg hrec) hEin
  obtain ⟨represent, _, injective, invariant⟩ := records Λ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨g, hg, _, _, δ, ρ, hinput, heq⟩ := represent a ha
    obtain ⟨ι, hι, S, hS, hrec, _⟩ := realize Λ g hg
    exact ⟨ι, hι, S, g, hS, hrec, δ, ρ, hinput, heq⟩
  · intro ι κ hι hκ S S' g g' hS hS' hg hg' δ₁ ρ₁ δ₂ ρ₂ h₁ h₂ heq
    obtain ⟨F, hF⟩ := (via g g').mp (injective g g' (marked ι hι S hS g hg)
      (marked κ hκ S' hS' g' hg') δ₁ ρ₁ δ₂ ρ₂ h₁ h₂ heq)
    obtain ⟨h, comp, _⟩ := ((recognize Λ ι hι S hS).2.2 κ hκ S' hS' g g' hg hg').2.1 F hF
    exact (witness ι κ S S').mpr ⟨h, comp⟩
  · intro ι κ hι hκ S S' g g' hS hS' hg hg' hcomp
    obtain ⟨h, comp⟩ := (witness ι κ S S').mp hcomp
    have hF := ((recognize Λ ι hι S hS).2.2 κ hκ S' hS' g g' hg hg').1 h comp
    exact invariant g g' (marked ι hι S hS g hg) (marked κ hκ S' hS' g' hg')
      ((via g g').mpr ⟨RayHom.base h, hF⟩)
  · intro ι hι S hS
    exact (recognize Λ ι hι S hS).1.1
  · intro g hg
    obtain ⟨ι, hι, S, hS, hrec, _⟩ := realize Λ g hg
    exact ⟨ι, hι, S, g, hS, hrec, compose.2 g g Filter.EventuallyEq.rfl⟩

end ProjectiveTwistorEinsteinGerms.Cards
