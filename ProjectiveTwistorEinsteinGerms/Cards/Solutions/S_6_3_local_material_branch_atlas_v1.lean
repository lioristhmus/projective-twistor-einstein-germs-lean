module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_local_material_branch_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set

open scoped Topology

private theorem normalizedSpinChart (a : Bool) (u : ℂ) :
    ‖(p1Normal a u).2‖ ≤ 1 ∧ P1Same (p1Normal a u).1 (p1Normal a u).2 a u := by
  by_cases h : ‖u‖ ≤ 1
  · simpa [p1Normal,h] using (show ‖u‖ ≤ 1 ∧ P1Same a u a u from ⟨h,Or.inl ⟨rfl,rfl⟩⟩)
  · have ne : u ≠ 0 := by intro eq; exact h (by simp [eq])
    simp only [p1Normal,h,↓reduceIte,norm_inv]
    exact ⟨inv_le_one_of_one_le₀ (not_le.mp h).le,
      Or.inr ⟨by cases a <;> decide,inv_ne_zero ne,(inv_inv u).symm⟩⟩

/-- Evaluate the sky incidence in the actual hit chart, even when the
normalization of the spin representatives chooses a different chart. -/
private theorem localMaterialBranchAtlas (glue : T_4_2_sky_glue)
    (P : GenerationPresentation) (i : K5Chart) (g : MetricField)
    (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (x : Point) (hx : ‖x‖ < R/5) (u : ℂ × ℂ) (h₁ : ‖u.1‖ < 5/4) (h₂ : ‖u.2‖ < 5/4) :
    let e := P.physicalChart
    let c := e i
    let S := skyFamily F γ T R e x c.1 c.2 u
    AtlasInChart (fun j l => hitOverlap F γ T R (e j) (e l)) S i ∧
    atlasCoord (hitTransition F γ T R e) S i = (skyBranch F γ T R x c u).1 := by
  let e := P.physicalChart
  let c := e i
  obtain ⟨a,ha⟩ := normalizedSpinChart c.1 u.1
  obtain ⟨b,hb⟩ := normalizedSpinChart c.2 u.2
  have h := glue g F γ ρ R K T R T K5Chart e _ data data.1 le_rfl data.2.1 le_rfl tr x
    (skyChart c.1 c.2 u) c (skyCoord c.1 c.2 u) u hx
    (a.trans_lt (by norm_num)) (b.trans_lt (by norm_num)) h₁ h₂ ⟨ha,hb⟩
  dsimp only
  simpa only [AtlasSame,AtlasInChart,atlasCoord,skyFamily,c,e,Equiv.symm_apply_apply,Prod.fst,Prod.snd] using h

/-- The card `T_6_3_local_material_branch_atlas`. -/
theorem S_6_3_local_material_branch_atlas_v1
    (h1 : T_4_2_sky_glue) :
    T_6_3_local_material_branch_atlas := by
  unfold T_6_3_local_material_branch_atlas
  intro P i g F γ ρ R K T data tr x hx u h₁ h₂
  exact @localMaterialBranchAtlas h1 P i g F γ ρ R K T data tr x hx u h₁ h₂

end ProjectiveTwistorEinsteinGerms.Cards
