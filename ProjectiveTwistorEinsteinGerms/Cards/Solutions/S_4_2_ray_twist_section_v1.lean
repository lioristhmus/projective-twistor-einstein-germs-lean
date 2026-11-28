module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_twist_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_twist
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_transition_theta
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Two charts containing an atlas point: the chart-`i` coordinates lie in `O i j` and the
chart-`j` coordinates are their transition. -/
theorem S_4_2_ray_twist_section_v1.coord_change {ι : Type} (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hmaps : ∀ i j, Set.MapsTo (φ i j) (O i j) (O j i))
    (hinv : ∀ i j, ∀ x ∈ O i j, φ j i (φ i j x) = x)
    (hcoc : ∀ i j l, ∀ x ∈ O i j, φ i j x ∈ O j l → x ∈ O i l ∧ φ j l (φ i j x) = φ i l x)
    (p : ι × (Fin 5 → ℂ)) (i j : ι) (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ atlasCoord φ p j = φ i j (atlasCoord φ p i) := by
  have h1 : φ p.1 i p.2 ∈ O i p.1 := hmaps p.1 i hi
  have h2 : φ i p.1 (φ p.1 i p.2) ∈ O p.1 j := by
    rw [hinv p.1 i p.2 hi]
    exact hj
  obtain ⟨h3, h4⟩ := hcoc i p.1 j _ h1 h2
  refine ⟨h3, ?_⟩
  show φ p.1 j p.2 = φ i j (φ p.1 i p.2)
  rw [← h4, hinv p.1 i p.2 hi]

/-- Two representatives of the same atlas point have the same coordinates in a common chart. -/
theorem S_4_2_ray_twist_section_v1.same_coord {ι : Type} (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hcoc : ∀ i j l, ∀ x ∈ O i j, φ i j x ∈ O j l → x ∈ O i l ∧ φ j l (φ i j x) = φ i l x)
    (p q : ι × (Fin 5 → ℂ)) (i : ι) (hpq : AtlasSame O φ p q) (hq : AtlasInChart O q i) :
    atlasCoord φ p i = atlasCoord φ q i := by
  obtain ⟨h1, h2⟩ := hpq
  have h3 : φ p.1 q.1 p.2 ∈ O q.1 i := by
    rw [h2]
    exact hq
  obtain ⟨-, h4⟩ := hcoc p.1 q.1 i p.2 h1 h3
  show φ p.1 i p.2 = φ q.1 i q.2
  rw [← h4, h2]

theorem S_4_2_ray_twist_section_v1.spin_diff (a : Bool) (s : SpinIndex) (m : Fin 5) :
    Differentiable ℂ (fun w : Fin 5 → ℂ => p1Spinor a (w m) s) := by
  by_cases hs : s = p1Hat a
  · have h : (fun w : Fin 5 → ℂ => p1Spinor a (w m) s) = fun _ => 1 := by
      funext w
      simp [p1Spinor, hs]
    rw [h]
    exact differentiable_const _
  · have h : (fun w : Fin 5 → ℂ => p1Spinor a (w m) s) = fun w => w m := by
      funext w
      simp [p1Spinor, hs]
    rw [h]
    exact differentiable_apply m

/-- The components of the chart generator `T_i(w) = θ(λ(w₃) ⊗ π(w₄))` are polynomial in `w`. -/
theorem S_4_2_ray_twist_section_v1.T_diff {ι : Type} (e : ι ≃ Bool × Bool) (i : ι) (l : Fin 6) :
    Differentiable ℂ (fun w : Fin 5 → ℂ => tractorT e i w l) := by
  by_cases h0 : l = 0
  · have h : (fun w : Fin 5 → ℂ => tractorT e i w l) = fun _ => (0 : ℂ) := by
      funext w
      simp [tractorT, trTheta, trVec, h0]
    rw [h]
    exact differentiable_const _
  · by_cases h5 : l = 5
    · have h : (fun w : Fin 5 → ℂ => tractorT e i w l) = fun _ => (0 : ℂ) := by
        funext w
        simp [tractorT, trTheta, trVec, h5]
      rw [h]
      exact differentiable_const _
    · have h : (fun w : Fin 5 → ℂ => tractorT e i w l) = fun w =>
          p1Spinor (e i).1 (w 3) (trUnIdx l).1 * p1Spinor (e i).2 (w 4) (trUnIdx l).2 := by
        funext w
        simp [tractorT, trTheta, trVec, h0, h5, nullDir, hitDir]
      rw [h]
      exact (S_4_2_ray_twist_section_v1.spin_diff _ _ 3).mul
        (S_4_2_ray_twist_section_v1.spin_diff _ _ 4)

/-- `skyTransl = (skyTwist)⁻¹ • T`: holomorphy from the twist section and the chart change of the
sky family; the transitions from `skyTwist_j = c_ij skyTwist_i` and `G_ij T_i = c_ij⁻¹ T_j`; the
multipliers `z₁`, `z₂` from the multipliers `z₁⁻¹`, `z₂⁻¹` of `skyTwist` and the compatibility of
the sky charts. -/
theorem S_4_2_ray_twist_section_v1 (hTw : T_4_2_sky_twist) (hB : T_4_2_sky_basic)
    (hHA : T_4_2_hit_atlas_core) (hAC : T_4_2_ray_atlas_chart)
    (hTT : T_4_2_ray_transition_theta) (hCD : T_4_2_tractor_const_data) :
    T_4_2_ray_twist_section := by
  unfold T_4_2_ray_twist_section
  intro Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x hx
  have hA := hHA g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  obtain ⟨-, -, -, -, hmaps, hinv, hcoc, -⟩ := id hA
  obtain ⟨⟨hdT, htr, hm1, hm2⟩, hnz⟩ := hTw g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x hx
  obtain ⟨-, hbx⟩ := hB g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  obtain ⟨hzhol, -, hcomp, -⟩ := hbx x hx
  have hTT' := hTT Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ
  have hTne : ∀ (i : ι) (w : Fin 5 → ℂ), tractorT e i w ≠ 0 := fun i w =>
    (hCD.2.2.2.2.2 Λ (e i) (hitDir w)).2.2.2.2.2.2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, fun a b z i _ => ⟨_, rfl⟩⟩
  · intro a b i z hz
    obtain ⟨j, hj⟩ := hzhol a b z
    have hci := (hAC (ℂ × ℂ) ι 5 _ _ φ (fun z' => skyFamily F γ Tm r e x a b z') z i j hA hj
      hz).1.2
    have hTd : DifferentiableAt ℂ
        (fun z' => tractorT e i (atlasCoord φ (skyFamily F γ Tm r e x a b z') i)) z :=
      differentiableAt_pi.2 fun l =>
        (S_4_2_ray_twist_section_v1.T_diff e i l).differentiableAt.comp z hci
    exact ((hdT a b i z hz).inv (hnz a b z i hz)).smul hTd.differentiableWithinAt
  · intro a b z i j hi hj
    obtain ⟨hmem, hcj⟩ := S_4_2_ray_twist_section_v1.coord_change _ φ hmaps hinv hcoc _ i j hi hj
    simp only [skyTransl]
    rw [htr a b z i j hi hj, hcj, Matrix.mulVec_smul, hTT' i j _ hmem, smul_smul, mul_inv]
    congr 1
    ring
  · intro b z i hz h1 h2
    have hsame := S_4_2_ray_twist_section_v1.same_coord _ φ hcoc _ _ i
      (hcomp false b z true b (z.1⁻¹, z.2) ⟨Or.inr ⟨by decide, hz, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩) h2
    simp only [skyTransl]
    rw [hm1 b z i hz h1 h2, hsame, smul_smul, mul_inv, zpow_neg, inv_inv]
  · intro a z i hz h1 h2
    have hsame := S_4_2_ray_twist_section_v1.same_coord _ φ hcoc _ _ i
      (hcomp a false z a true (z.1, z.2⁻¹) ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz, rfl⟩⟩) h2
    simp only [skyTransl]
    rw [hm2 a z i hz h1 h2, hsame, smul_smul, mul_inv, zpow_neg, inv_inv]
  · intro a b z i hz
    exact smul_ne_zero (inv_ne_zero (hnz a b z i hz)) (hTne i _)

end ProjectiveTwistorEinsteinGerms.Cards
