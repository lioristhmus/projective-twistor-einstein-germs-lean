module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_projective_segre_ordered
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_ruling_lines
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_ordered_ruling_grid
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_cone_automorphism
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_projective_bijection
public import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

theorem S_4_3_projective_segre_ordered_v1 (hline : T_4_3_segre_ruling_lines)
    (hgrid : T_4_3_ordered_ruling_grid) (hcone : T_4_3_segre_cone_automorphism)
    (hbij : T_4_3_segre_projective_bijection) : T_4_3_projective_segre_ordered := by
  intro B f D Same hf a₀ a₁ b₀ h₀ h₀'
  let P := (Bool × ℂ) × (Bool × ℂ)
  let b := fun p : P => (p.1.1,p.2.1)
  let z := fun p : P => (p.1.2,p.2.2)
  let det := fun v : MPt => v (0,0) * v (1,1) - v (0,1) * v (1,0)
  have hall (d : Bool × Bool) (w : ℂ × ℂ) :
      ∃ d' w', ∃ t : ℂ, t ≠ 0 ∧ B (nullDir d w) = t • nullDir d' w' := by
    let p : P := ((d.1,w.1),(d.2,w.2))
    obtain ⟨t,ht,hv⟩ := hf p
    exact ⟨b (f p),z (f p),t,ht,hv⟩
  have hsrc (a b : Bool) (w : ℂ × ℂ) : det (B (nullDir (a,b) w)) = 0 := by
    obtain ⟨d,v,t,_,hv⟩ := hall (a,b) w
    rw [hv]
    simp only [det,Pi.smul_apply,smul_eq_mul,nullDir]
    ring
  obtain ⟨m,hm,hd,_⟩ := hcone B hsrc
  obtain ⟨_,hp⟩ := hbij B hall
  apply hgrid f _ _ a₀ a₁ b₀ h₀ h₀'
  · intro p q
    exact hp (b p) (z p) (b (f p)) (z (f p)) (b q) (z q) (b (f q)) (z (f q)) (hf p) (hf q)
  · intro p q
    obtain ⟨s,hs,hp'⟩ := hf p
    obtain ⟨t,ht,hq'⟩ := hf q
    have hb : B (D p + D q) = s • D (f p) + t • D (f q) := by rw [map_add,hp',hq']
    have hd' : det (s • D (f p) + t • D (f q)) = 0 ↔ det (D p + D q) = 0 := by
      rw [← hb,show det (B (D p + D q)) = m * det (D p + D q) from hd _]
      simp [mul_eq_zero,hm]
    have source : det (D p + D q) = 0 ↔ Same p.1 q.1 ∨ Same p.2 q.2 := by
      simpa only [one_smul] using hline.2 (b p) (b q) (z p) (z q) 1 1 one_ne_zero one_ne_zero
    exact source.symm.trans (hd'.symm.trans (hline.2 (b (f p)) (b (f q)) (z (f p)) (z (f q)) s t hs ht))

end ProjectiveTwistorEinsteinGerms.Cards
