module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_projective_bijection
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_cone_automorphism
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_chart_lines
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

theorem S_4_3_segre_projective_bijection_v1 (hcone : T_4_3_segre_cone_automorphism)
    (hline : T_4_3_segre_chart_lines) : T_4_3_segre_projective_bijection := by
  intro B Rel hall
  let q := fun v : MPt => v (0,0) * v (1,1) - v (0,1) * v (1,0)
  have hz (d : Bool × Bool) (w : ℂ × ℂ) : q (nullDir d w) = 0 := by
    dsimp [q,nullDir]
    ring
  have hsrc (a b : Bool) (z : ℂ × ℂ) : q (B (nullDir (a,b) z)) = 0 := by
    obtain ⟨d,w,t,_,hv⟩ := hall (a,b) z
    rw [hv]
    change (t*nullDir d w (0,0))*(t*nullDir d w (1,1)) -
      (t*nullDir d w (0,1))*(t*nullDir d w (1,0)) = 0
    have h := hz d w
    change nullDir d w (0,0)*nullDir d w (1,1) - nullDir d w (0,1)*nullDir d w (1,0) = 0 at h
    linear_combination (t*t)*h
  obtain ⟨_,_,_,hbi⟩ := hcone B hsrc
  constructor
  · intro d w
    let v := B.symm (nullDir d w)
    have hv : v ≠ 0 := by
      intro he
      have h := congrArg B he
      change B (B.symm (nullDir d w)) = B 0 at h
      rw [B.apply_symm_apply,map_zero] at h
      have hh := congrFun h (p1Hat d.1,p1Hat d.2)
      simp [nullDir,p1Spinor] at hh
    obtain ⟨c,z,t,ht,he⟩ := hline.2 v hv ((hbi (nullDir d w)).mp (hz d w))
    refine ⟨c,z,t⁻¹,inv_ne_zero ht,?_⟩
    have h := congrArg B he
    change B (B.symm (nullDir d w)) = B (t • nullDir c z) at h
    rw [B.apply_symm_apply,map_smul] at h
    rw [h,smul_smul,inv_mul_cancel₀ ht,one_smul]
  · intro c z d w c' z' d' w' he he'
    obtain ⟨t,ht,et⟩ := he
    obtain ⟨s,hs,es⟩ := he'
    constructor
    · intro h
      obtain ⟨a,ha,ea⟩ := (hline.1 c c' z z').mp h
      apply (hline.1 d d' w w').mpr
      refine ⟨t⁻¹*(a*s),mul_ne_zero (inv_ne_zero ht) (mul_ne_zero ha hs),?_⟩
      calc
        nullDir d w = t⁻¹ • B (nullDir c z) := by rw [et,smul_smul,inv_mul_cancel₀ ht,one_smul]
        _ = _ := by simp only [ea,map_smul,es,smul_smul]
    · intro h
      obtain ⟨a,ha,ea⟩ := (hline.1 d d' w w').mp h
      apply (hline.1 c c' z z').mpr
      refine ⟨(t*a)*s⁻¹,mul_ne_zero (mul_ne_zero ht ha) (inv_ne_zero hs),B.injective ?_⟩
      rw [map_smul,et,es,ea,smul_smul,smul_smul]
      rw [mul_assoc (t*a),inv_mul_cancel₀ hs,mul_one]

end ProjectiveTwistorEinsteinGerms.Cards
