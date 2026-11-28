module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue
public import Mathlib.Analysis.Normed.Field.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_2_sky_local_v1.normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

/-- The normalized representative is the same point as the coordinate in any chart. -/
theorem S_4_2_sky_local_v1.nsame (a c1 : Bool) (ζ : ℂ) (h : c1 = a ∨ ζ ≠ 0) :
    P1Same (p1Normal a ζ).1 (p1Normal a ζ).2 c1 (if c1 = a then ζ else ζ⁻¹) := by
  unfold p1Normal
  by_cases hn : ‖ζ‖ ≤ 1 <;> by_cases hc : c1 = a
  · subst hc
    simp only [hn, ↓reduceIte]
    exact Or.inl ⟨rfl, rfl⟩
  · simp only [hn, hc, ↓reduceIte]
    exact Or.inr ⟨fun h' => hc h'.symm, h.resolve_left hc, rfl⟩
  · subst hc
    have hz : ζ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn
      exact hn zero_le_one
    simp only [hn, ↓reduceIte]
    exact Or.inr ⟨by cases c1 <;> simp, inv_ne_zero hz, (inv_inv ζ).symm⟩
  · simp only [hn, hc, ↓reduceIte]
    exact Or.inl ⟨by cases a <;> cases c1 <;> simp_all, rfl⟩

theorem S_4_2_sky_local_v1.cv (a : Bool) (ζ0 : ℂ) :
    (if (p1Normal a ζ0).1 = a then ζ0 else ζ0⁻¹) = (p1Normal a ζ0).2 := by
  unfold p1Normal
  by_cases hn : ‖ζ0‖ ≤ 1 <;> simp [hn]

theorem S_4_2_sky_local_v1.cev (a : Bool) (ζ0 : ℂ) :
    ∀ᶠ ζ in 𝓝 ζ0, ‖(if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹)‖ < 5 / 4 ∧
      P1Same (p1Normal a ζ).1 (p1Normal a ζ).2 (p1Normal a ζ0).1
        (if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) := by
  by_cases hn : ‖ζ0‖ ≤ 1
  · have h1 : (p1Normal a ζ0).1 = a := by simp [p1Normal, hn]
    have key : ∀ ζ : ℂ, (if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) = ζ := fun ζ => by
      simp [h1]
    simp only [key]
    rw [h1]
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖ζ0‖ < 5 / 4 by linarith)] with ζ hζ
    refine ⟨hζ, ?_⟩
    have := S_4_2_sky_local_v1.nsame a a ζ (Or.inl rfl)
    simpa using this
  · have hz0 : ζ0 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn
      exact hn zero_le_one
    have h1 : (p1Normal a ζ0).1 = !a := by simp [p1Normal, hn]
    have key : ∀ ζ : ℂ, (if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) = ζ⁻¹ := fun ζ => by
      cases a <;> simp [h1]
    simp only [key]
    rw [h1]
    have hlt : ‖ζ0⁻¹‖ < 5 / 4 := by
      rw [norm_inv]
      have := inv_lt_one_of_one_lt₀ (lt_of_not_ge hn)
      linarith
    have hev1 : ∀ᶠ ζ in 𝓝 ζ0, ‖ζ⁻¹‖ < 5 / 4 :=
      ContinuousAt.eventually_lt (f := fun ζ : ℂ => ‖ζ⁻¹‖) (g := fun _ => (5 / 4 : ℝ))
        (continuousAt_inv₀ hz0).norm continuousAt_const hlt
    have hev2 : ∀ᶠ ζ in 𝓝 ζ0, ζ ≠ 0 := continuousAt_id.eventually_ne hz0
    filter_upwards [hev1, hev2] with ζ hζ hne
    refine ⟨hζ, ?_⟩
    have := S_4_2_sky_local_v1.nsame a (!a) ζ (Or.inr hne)
    cases a <;> simpa using this

theorem S_4_2_sky_local_v1 (hG : T_4_2_sky_glue) : T_4_2_sky_local := by
  unfold T_4_2_sky_local
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x a b z hx
  refine ⟨Prod.ext (S_4_2_sky_local_v1.cv a z.1) (S_4_2_sky_local_v1.cv b z.2), ?_⟩
  have t1 : Tendsto (fun y : MPt × (ℂ × ℂ) => y.2.1) (𝓝 (x, z)) (𝓝 z.1) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have t2 : Tendsto (fun y : MPt × (ℂ × ℂ) => y.2.2) (𝓝 (x, z)) (𝓝 z.2) :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hx' : ∀ᶠ y in 𝓝 ((x, z) : MPt × (ℂ × ℂ)), ‖y.1‖ < r / 5 :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds hx
  filter_upwards [hx', t1.eventually (S_4_2_sky_local_v1.cev a z.1),
    t2.eventually (S_4_2_sky_local_v1.cev b z.2)] with y hy1 h1 h2
  obtain ⟨h1n, h1s⟩ := h1
  obtain ⟨h2n, h2s⟩ := h2
  refine ⟨hy1, h1n, h2n, ?_⟩
  exact hG g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ y.1 (skyChart a b y.2)
    (skyChart a b z) (skyCoord a b y.2) _ hy1
    (lt_of_le_of_lt (S_4_2_sky_local_v1.normal_le a y.2.1) (by norm_num))
    (lt_of_le_of_lt (S_4_2_sky_local_v1.normal_le b y.2.2) (by norm_num)) h1n h2n ⟨h1s, h2s⟩

end ProjectiveTwistorEinsteinGerms.Cards
