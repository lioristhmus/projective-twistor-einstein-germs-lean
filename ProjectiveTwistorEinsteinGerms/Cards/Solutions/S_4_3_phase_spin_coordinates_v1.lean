module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_phase_spin_coordinates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology Matrix

theorem S_4_3_phase_spin_coordinates_v1 (hN : T_4_2_null_readout) :
    T_4_3_phase_spin_coordinates := by
  intro g r F hr hF z₀ V p hp hmax hdata
  classical
  let X := Prod.fst (α := Point) (β := ℂ × ℂ)
  let y₀ : Point × (ℂ × ℂ) := (0,z₀)
  have hX : X y₀ = 0 := rfl
  have hlocal : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℂ X y ∧ DifferentiableAt ℂ V y ∧
      metricPair (g (X y)) (V y) (V y) = 0 := hdata.mono fun _ h => ⟨differentiableAt_fst,h⟩
  let c : Bool × Bool := (decide (p.1 = 1),decide (p.2 = 1))
  have hc : (p1Hat c.1,p1Hat c.2) = p := by
    obtain ⟨a,b⟩ := p
    fin_cases a <;> fin_cases b <;> decide
  let W := fun y => ((F (X y))⁻¹).mulVec (V y)
  let s := fun y => W y p
  let z := fun y => (W y (p1Other c.1,p1Hat c.2) / s y, W y (p1Hat c.1,p1Other c.2) / s y)
  have hxball : ∀ᶠ y in 𝓝 y₀, X y ∈ ball 0 r :=
    hlocal.self_of_nhds.1.continuousAt.tendsto.eventually (hX ▸ ball_mem_nhds _ hr)
  have hW : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℂ W y ∧ (F (X y)).mulVec (W y) = V y ∧
      metricPair metric (W y) (W y) = 0 := by
    filter_upwards [hlocal,hxball] with y h hy
    obtain ⟨ha,hpair,_⟩ := hF.2 _ hy
    have hdet : (F (X y)).det ≠ 0 := by
      intro h0
      have hd := congrArg Matrix.det hpair
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hd
      exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero hd.symm
    have hv : (F (X y)).mulVec (W y) = V y := by
      simp only [W, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    refine ⟨?_, hv, ?_⟩
    · rw [differentiableAt_pi]
      intro m
      simp only [W, Matrix.mulVec, dotProduct]
      apply DifferentiableAt.fun_sum
      intro b _
      exact ((AnalyticMatrixInverse.analyticAt_inverse_component F ha hdet m b).differentiableAt.comp y h.1).mul
        (differentiableAt_pi.mp h.2.1 b)
    · rw [← hpair]
      unfold metricPair
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hv]
      exact h.2.2
  have hs1 : s y₀ = 1 := by simpa [s,W,hX,hF.1] using hp
  have hn₀ : s y₀ ≠ 0 := hs1 ▸ one_ne_zero
  have hs : ∀ᶠ y in 𝓝 y₀, s y ≠ 0 :=
    (differentiableAt_pi.mp hW.self_of_nhds.1 p).continuousAt.eventually_ne hn₀
  have hW₀ : W y₀ = V (0,z₀) := by simp [W,hF.1,y₀,X]
  have hz₁ : ‖(z y₀).1‖ ≤ 1 := by simpa [z,hs1,hW₀] using hmax (p1Other c.1,p1Hat c.2)
  have hz₂ : ‖(z y₀).2‖ ≤ 1 := by simpa [z,hs1,hW₀] using hmax (p1Hat c.1,p1Other c.2)
  refine ⟨c,z,s,hc,hz₁,hz₂,?_⟩
  filter_upwards [hW,hs] with y h hn
  have hd := differentiableAt_pi.mp h.1
  have hh : W y (p1Hat c.1,p1Hat c.2) ≠ 0 := hc ▸ hn
  have hdir := hN.2 c (W y) h.2.2 hh
  rw [hc] at hdir
  have hdiv (q : Index) : DifferentiableAt ℂ (fun w => W w q / s w) y := by
    have heq : (fun w => W w q / s w) = (fun w => W w q) * (fun w => W w p)⁻¹ := by
      ext w
      simp [s,div_eq_mul_inv]
    rw [heq]
    exact (hd q).mul ((hd p).inv hn)
  refine ⟨(hdiv _).prodMk (hdiv _),hd p,hn,?_⟩
  calc V y = (F (X y)).mulVec (W y) := h.2.1.symm
    _ = s y • (F (X y)).mulVec (nullDir c (z y)) := by
      conv_lhs => rw [hdir]
      rw [Matrix.mulVec_smul]

end ProjectiveTwistorEinsteinGerms.Cards
