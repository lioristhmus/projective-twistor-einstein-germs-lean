module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_cotangent_coordinates
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_2_sky_cotangent_coordinates_v1 : T_4_2_sky_cotangent_coordinates := by
  intro z μ ν l l' hμ hν
  let e₁ : ℂ × ℂ := (1,0)
  let e₂ : ℂ × ℂ := (0,1)
  constructor
  · intro nz eq tr
    let h (y : ℂ × ℂ) := (y.1⁻¹,y.2)
    have D := (((hasDerivAt_inv nz).hasFDerivAt.comp z (hasFDerivAt_fst : HasFDerivAt Prod.fst _ z)).prodMk
      (hasFDerivAt_snd : HasFDerivAt Prod.snd _ z)).fderiv
    have d₁ : fderiv ℂ h z e₁ = (-(z.1 ^ 2)⁻¹) • e₁ := by rw [show fderiv ℂ h z = _ from D]; ext <;> simp [e₁]
    have d₂ : fderiv ℂ h z e₂ = e₂ := by rw [show fderiv ℂ h z = _ from D]; ext <;> simp [e₂]
    have a := tr e₁
    have b := tr e₂
    change l e₁ = l' (fderiv ℂ h z e₁) at a
    change l e₂ = l' (fderiv ℂ h z e₂) at b
    rw [d₁,map_smul] at a
    rw [d₂] at b
    change l e₁ / μ = _ ∧ l e₂ / μ = _
    rw [a,b,eq]; simp only [smul_eq_mul]; constructor <;> field_simp <;> ring
  · intro nz eq tr
    let h (y : ℂ × ℂ) := (y.1,y.2⁻¹)
    have D := ((hasFDerivAt_fst : HasFDerivAt Prod.fst _ z).prodMk
      ((hasDerivAt_inv nz).hasFDerivAt.comp z (hasFDerivAt_snd : HasFDerivAt Prod.snd _ z))).fderiv
    have d₁ : fderiv ℂ h z e₁ = e₁ := by rw [show fderiv ℂ h z = _ from D]; ext <;> simp [e₁]
    have d₂ : fderiv ℂ h z e₂ = (-(z.2 ^ 2)⁻¹) • e₂ := by rw [show fderiv ℂ h z = _ from D]; ext <;> simp [e₂]
    have a := tr e₁
    have b := tr e₂
    change l e₁ = l' (fderiv ℂ h z e₁) at a
    change l e₂ = l' (fderiv ℂ h z e₂) at b
    rw [d₁] at a
    rw [d₂,map_smul] at b
    change l e₁ / μ = _ ∧ l e₂ / μ = _
    rw [a,b,eq]; simp only [smul_eq_mul]; constructor <;> field_simp <;> ring
end ProjectiveTwistorEinsteinGerms.Cards
