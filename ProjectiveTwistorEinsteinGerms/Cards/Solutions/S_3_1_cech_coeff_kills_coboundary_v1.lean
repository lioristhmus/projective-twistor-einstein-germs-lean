module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_kills_coboundary
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_north_vanish
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_south_vanish

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Continuity of `G` along a continuous family of points of the chart piece. -/
theorem S_3_1_cech_coeff_kills_coboundary_v1.Gcont (δ ρ : ℝ) (hδ : 0 < δ) (G : CechPt → ℂ)
    (hG : DifferentiableOn ℂ G (cechChartDomain δ ρ)) {X : Type} [TopologicalSpace X]
    (f g z : X → ℂ) (hf : Continuous f) (hg : Continuous g) (hz : Continuous z)
    (hfb : ∀ x, ‖f x‖ < δ) (hgb : ∀ x, ‖g x‖ < δ) (hzb : ∀ x, ‖z x‖ < ρ) :
    Continuous (fun x => G (![f x, g x], z x)) := by
  have hv : Continuous (fun x => (![f x, g x] : CechFiber)) :=
    continuous_pi (Fin.forall_fin_two.2 ⟨hf, hg⟩)
  exact hG.continuousOn.comp_continuous (hv.prodMk hz)
    (fun x => show ‖(![f x, g x] : CechFiber)‖ < δ ∧ ‖z x‖ < ρ from
      ⟨(pi_norm_lt_iff hδ).2 (Fin.forall_fin_two.2 ⟨hfb x, hgb x⟩), hzb x⟩)

theorem S_3_1_cech_coeff_kills_coboundary_v1.sc (x y z : ℂ) :
    cechSouthCoord (![x, y], z) = (![x / z, y / z], z⁻¹) := by
  simp only [cechSouthCoord]
  congr 1
  funext i
  fin_cases i <;> simp

theorem S_3_1_cech_coeff_kills_coboundary_v1 (hlin : T_3_1_cech_coeff_linear)
    (hN : T_3_1_cech_coeff_north_vanish) (hS : T_3_1_cech_coeff_south_vanish) :
    T_3_1_cech_coeff_kills_coboundary := by
  have hl := hlin
  unfold T_3_1_cech_coeff_linear at hl
  have hn := hN
  unfold T_3_1_cech_coeff_north_vanish at hn
  have hs := hS
  unfold T_3_1_cech_coeff_south_vanish at hs
  unfold T_3_1_cech_coeff_kills_coboundary
  intro m δ ρ r aN aS hρ hr hrδ haN haS n a j hsv
  have hδ : 0 < δ := hr.trans hrδ
  have nr : ∀ θ : ℝ, ‖circleMap 0 r θ‖ < δ := fun θ => by
    rw [norm_circleMap_zero, abs_of_pos hr]; exact hrδ
  have n1 : ∀ θ : ℝ, ‖circleMap 0 1 θ‖ < ρ := fun θ => by
    rw [norm_circleMap_zero, abs_one]; exact hρ
  have ninv : ∀ θ : ℝ, ‖(circleMap 0 1 θ)⁻¹‖ < ρ := fun θ => by
    rw [norm_inv, norm_circleMap_zero, abs_one, inv_one]; exact hρ
  have ndiv : ∀ θ θ' : ℝ, ‖circleMap 0 r θ / circleMap 0 1 θ'‖ < δ := fun θ θ' => by
    rw [norm_div, norm_circleMap_zero, norm_circleMap_zero, abs_of_pos hr, abs_one, div_one]
    exact hrδ
  have ne1 : ∀ θ : ℝ, circleMap 0 1 θ ≠ 0 := fun θ => circleMap_ne_center one_ne_zero
  have c0 : Continuous (fun θ : ℝ × ℝ × ℝ => circleMap 0 r θ.1) :=
    (continuous_circleMap 0 r).comp continuous_fst
  have c1 : Continuous (fun θ : ℝ × ℝ × ℝ => circleMap 0 r θ.2.1) :=
    (continuous_circleMap 0 r).comp (continuous_fst.comp continuous_snd)
  have c2 : Continuous (fun θ : ℝ × ℝ × ℝ => circleMap 0 1 θ.2.2) :=
    (continuous_circleMap 0 1).comp (continuous_snd.comp continuous_snd)
  have hcN : Continuous (fun θ : ℝ × ℝ × ℝ =>
      (-1 : ℂ) * aN (![circleMap 0 r θ.1, circleMap 0 r θ.2.1], circleMap 0 1 θ.2.2)) :=
    continuous_const.mul (S_3_1_cech_coeff_kills_coboundary_v1.Gcont δ ρ hδ aN haN _ _ _ c0 c1 c2
      (fun θ => nr _) (fun θ => nr _) (fun θ => n1 _))
  have hcS : Continuous (fun θ : ℝ × ℝ × ℝ =>
      circleMap 0 1 θ.2.2 ^ m * aS (cechSouthCoord
        (![circleMap 0 r θ.1, circleMap 0 r θ.2.1], circleMap 0 1 θ.2.2))) := by
    simp only [S_3_1_cech_coeff_kills_coboundary_v1.sc]
    exact (c2.zpow₀ m (fun _ => Or.inl (ne1 _))).mul
      (S_3_1_cech_coeff_kills_coboundary_v1.Gcont δ ρ hδ aS haS _ _ _
        (c0.div₀ c2 (fun _ => ne1 _)) (c1.div₀ c2 (fun _ => ne1 _)) (c2.inv₀ (fun _ => ne1 _))
        (fun θ => ndiv _ _) (fun θ => ndiv _ _) (fun θ => ninv _))
  have hfun : cechDiff m aN aS =
      fun p => p.2 ^ m * aS (cechSouthCoord p) + (-1 : ℂ) * aN p := by
    funext p
    simp only [cechDiff]
    ring
  have hj1 : m - (n : ℤ) < -(j : ℤ) - 1 := by
    have := hsv.2
    omega
  rw [hfun, (hl r 1 n a _ hr one_pos).2 (fun p => p.2 ^ m * aS (cechSouthCoord p))
      (fun p => (-1 : ℂ) * aN p) hcS hcN,
    (hl r 1 n a _ hr one_pos).1 (-1) aN, hs m δ ρ r aS hρ hr hrδ haS n a _ hsv.1 hj1,
    hn δ ρ r aN hρ hr hrδ haN n a _ (by omega)]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
