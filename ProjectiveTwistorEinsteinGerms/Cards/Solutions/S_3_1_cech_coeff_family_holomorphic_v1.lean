module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_family_holomorphic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- One circle integral of a function holomorphic on a set containing `U × (circle)`. -/
theorem S_3_1_cech_coeff_family_holomorphic_v1.step
    (h₁ : T_holo_circle_integral_differentiable)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {V : Set (E × ℂ)} {U : Set E} {g : E × ℂ → ℂ} {R : ℝ}
    (hg : DifferentiableOn ℂ g V) (hU : IsOpen U) (hR : 0 < R)
    (hUV : ∀ x ∈ U, ∀ z : ℂ, ‖z‖ = R → (x, z) ∈ V) :
    DifferentiableOn ℂ (fun x => circleIntegral (fun z => g (x, z)) 0 R) U := by
  have hH := h₁
  unfold T_holo_circle_integral_differentiable at hH
  have hS : ∀ z ∈ Metric.sphere (0 : ℂ) |R|, ‖z‖ = R := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, abs_of_pos hR] at hz
    exact hz
  refine hH E U (fun x z => g (x, z)) 0 R hU ?_ ?_
  · exact hg.continuousOn.mono (fun p hp => hUV p.1 hp.1 p.2 (hS p.2 hp.2))
  · intro z hz
    exact hg.comp (differentiableOn_id.prodMk (differentiableOn_const z))
      (fun x hx => hUV x hx z (hS z hz))

/-- Parameters `((t, z), w¹)` for the two inner integrals. -/
def S_3_1_cech_coeff_family_holomorphic_v1.V1 (k : ℕ) (T : Set (Fin k → ℂ)) (δ ρ r : ℝ) :
    Set (((Fin k → ℂ) × ℂ) × ℂ) :=
  {x | x.1.1 ∈ T ∧ x.1.2 ≠ 0 ∧ x.2 ≠ 0 ∧ max r ‖x.2‖ < δ ∧ ‖x.1.2‖ < ρ ∧
    max r ‖x.2‖ < δ * ‖x.1.2‖ ∧ 1 < ρ * ‖x.1.2‖}

/-- Parameters `(t, z)` for the middle integral. -/
def S_3_1_cech_coeff_family_holomorphic_v1.V2 (k : ℕ) (T : Set (Fin k → ℂ)) (δ ρ r : ℝ) :
    Set ((Fin k → ℂ) × ℂ) :=
  {x | x.1 ∈ T ∧ x.2 ≠ 0 ∧ ‖x.2‖ < ρ ∧ r < δ * ‖x.2‖ ∧ 1 < ρ * ‖x.2‖}

theorem S_3_1_cech_coeff_family_holomorphic_v1.V1_open {k : ℕ} {T : Set (Fin k → ℂ)}
    (δ ρ r : ℝ) (hT : IsOpen T) :
    IsOpen (S_3_1_cech_coeff_family_holomorphic_v1.V1 k T δ ρ r) := by
  have c2 : Continuous (fun x : ((Fin k → ℂ) × ℂ) × ℂ => x.1.2) :=
    continuous_snd.comp continuous_fst
  have c3 : Continuous (fun x : ((Fin k → ℂ) × ℂ) × ℂ => x.2) := continuous_snd
  have n2 : Continuous (fun x : ((Fin k → ℂ) × ℂ) × ℂ => ‖x.1.2‖) := continuous_norm.comp c2
  have cm : Continuous (fun x : ((Fin k → ℂ) × ℂ) × ℂ => max r ‖x.2‖) :=
    continuous_const.max (continuous_norm.comp c3)
  have k0 : Continuous (fun _ : ((Fin k → ℂ) × ℂ) × ℂ => (0 : ℂ)) := continuous_const
  have kδ : Continuous (fun _ : ((Fin k → ℂ) × ℂ) × ℂ => δ) := continuous_const
  have kρ : Continuous (fun _ : ((Fin k → ℂ) × ℂ) × ℂ => ρ) := continuous_const
  have k1 : Continuous (fun _ : ((Fin k → ℂ) × ℂ) × ℂ => (1 : ℝ)) := continuous_const
  have m1 : Continuous (fun x : ((Fin k → ℂ) × ℂ) × ℂ => δ * ‖x.1.2‖) := kδ.mul n2
  have m2 : Continuous (fun x : ((Fin k → ℂ) × ℂ) × ℂ => ρ * ‖x.1.2‖) := kρ.mul n2
  have f1 : Continuous (fun x : ((Fin k → ℂ) × ℂ) × ℂ => x.1.1) :=
    continuous_fst.comp continuous_fst
  exact (hT.preimage f1).inter
    ((isOpen_ne_fun c2 k0).inter
    ((isOpen_ne_fun c3 k0).inter
    ((isOpen_lt cm kδ).inter
    ((isOpen_lt n2 kρ).inter
    ((isOpen_lt cm m1).inter
    (isOpen_lt k1 m2))))))

theorem S_3_1_cech_coeff_family_holomorphic_v1.V2_open {k : ℕ} {T : Set (Fin k → ℂ)}
    (δ ρ r : ℝ) (hT : IsOpen T) :
    IsOpen (S_3_1_cech_coeff_family_holomorphic_v1.V2 k T δ ρ r) := by
  have c2 : Continuous (fun x : (Fin k → ℂ) × ℂ => x.2) := continuous_snd
  have n2 : Continuous (fun x : (Fin k → ℂ) × ℂ => ‖x.2‖) := continuous_norm.comp c2
  have k0 : Continuous (fun _ : (Fin k → ℂ) × ℂ => (0 : ℂ)) := continuous_const
  have kr : Continuous (fun _ : (Fin k → ℂ) × ℂ => r) := continuous_const
  have kρ : Continuous (fun _ : (Fin k → ℂ) × ℂ => ρ) := continuous_const
  have k1 : Continuous (fun _ : (Fin k → ℂ) × ℂ => (1 : ℝ)) := continuous_const
  have m1 : Continuous (fun x : (Fin k → ℂ) × ℂ => δ * ‖x.2‖) := continuous_const.mul n2
  have m2 : Continuous (fun x : (Fin k → ℂ) × ℂ => ρ * ‖x.2‖) := kρ.mul n2
  have f1 : Continuous (fun x : (Fin k → ℂ) × ℂ => x.1) := continuous_fst
  exact (hT.preimage f1).inter
    ((isOpen_ne_fun c2 k0).inter
    ((isOpen_lt n2 kρ).inter
    ((isOpen_lt kr m1).inter
    (isOpen_lt k1 m2))))

/-- A point with the overlap inequalities lies in the overlap. -/
theorem S_3_1_cech_coeff_family_holomorphic_v1.mem_overlap {δ ρ : ℝ} {p : CechPt}
    (h0 : p.2 ≠ 0) (h1 : ‖p.1‖ < δ) (h2 : ‖p.2‖ < ρ) (h3 : ‖p.1‖ < δ * ‖p.2‖)
    (h4 : ‖p.2‖⁻¹ < ρ) : p ∈ cechOverlapDomain δ ρ := by
  have hpos : 0 < ‖p.2‖ := norm_pos_iff.2 h0
  have e1 : (cechSouthCoord p).1 = p.2⁻¹ • p.1 := by
    funext i
    show p.1 i / p.2 = p.2⁻¹ * p.1 i
    rw [div_eq_inv_mul]
  have e2 : ‖(cechSouthCoord p).1‖ < δ := by
    rw [e1, norm_smul, norm_inv]
    exact (inv_mul_lt_iff₀' hpos).2 h3
  have e3 : ‖(cechSouthCoord p).2‖ < ρ := by
    show ‖p.2⁻¹‖ < ρ
    rw [norm_inv]
    exact h4
  exact ⟨⟨h1, h2⟩, h0, e2, e3⟩

/-- `w ↦ ![f w, g w]` is holomorphic. -/
theorem S_3_1_cech_coeff_family_holomorphic_v1.vec_diff {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {f g : X → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun x => (![f x, g x] : CechFiber)) := by
  refine differentiable_pi.2 (fun i => ?_)
  fin_cases i
  · exact hf
  · exact hg

/-- The integrand of the coefficient functional, as a function of `(((t, z), w¹), w⁰)`. -/
theorem S_3_1_cech_coeff_family_holomorphic_v1.integrand_diff {k : ℕ}
    {T : Set (Fin k → ℂ)} {F : (Fin k → ℂ) → CechPt → ℂ} {δ ρ r : ℝ} (hr : 0 < r)
    (hF : DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => F q.1 q.2)
      (T ×ˢ cechOverlapDomain δ ρ)) (n a : ℕ) (h : ℤ) :
    DifferentiableOn ℂ (fun y : (((Fin k → ℂ) × ℂ) × ℂ) × ℂ =>
        y.2 ^ (-((n - a : ℕ) : ℤ) - 1) * y.1.2 ^ (-(a : ℤ) - 1) * y.1.1.2 ^ (-h - 1) *
          F y.1.1.1 (![y.2, y.1.2], y.1.1.2))
      {y | y.1 ∈ S_3_1_cech_coeff_family_holomorphic_v1.V1 k T δ ρ r ∧ ‖y.2‖ = r} := by
  have hmem : ∀ y ∈ {y : (((Fin k → ℂ) × ℂ) × ℂ) × ℂ |
      y.1 ∈ S_3_1_cech_coeff_family_holomorphic_v1.V1 k T δ ρ r ∧ ‖y.2‖ = r},
      y.1.1.2 ≠ 0 ∧ y.1.2 ≠ 0 ∧ y.2 ≠ 0 ∧
        (y.1.1.1, ((![y.2, y.1.2] : CechFiber), y.1.1.2)) ∈ T ×ˢ cechOverlapDomain δ ρ := by
    intro y hy
    obtain ⟨⟨hT1, hz, hw1, hmax, hzρ, hmaxz, hzinv⟩, hw0⟩ := hy
    have hw0' : y.2 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw0
      linarith
    have hnorm : ‖(![y.2, y.1.2] : CechFiber)‖ ≤ max r ‖y.1.2‖ := by
      refine (pi_norm_le_iff_of_nonneg (le_trans hr.le (le_max_left _ _))).2 ?_
      intro i
      fin_cases i <;> simp [hw0]
    refine ⟨hz, hw1, hw0', hT1, ?_⟩
    exact S_3_1_cech_coeff_family_holomorphic_v1.mem_overlap hz (lt_of_le_of_lt hnorm hmax)
      hzρ (lt_of_le_of_lt hnorm hmaxz) ((inv_lt_iff_one_lt_mul₀ (norm_pos_iff.2 hz)).2 hzinv)
  have p0 : Differentiable ℂ (fun y : (((Fin k → ℂ) × ℂ) × ℂ) × ℂ => y.2) := by fun_prop
  have p1 : Differentiable ℂ (fun y : (((Fin k → ℂ) × ℂ) × ℂ) × ℂ => y.1.2) := by fun_prop
  have p2 : Differentiable ℂ (fun y : (((Fin k → ℂ) × ℂ) × ℂ) × ℂ => y.1.1.2) := by fun_prop
  have p3 : Differentiable ℂ (fun y : (((Fin k → ℂ) × ℂ) × ℂ) × ℂ => y.1.1.1) := by fun_prop
  have hv := S_3_1_cech_coeff_family_holomorphic_v1.vec_diff p0 p1
  have hψ : Differentiable ℂ (fun y : (((Fin k → ℂ) × ℂ) × ℂ) × ℂ =>
      (y.1.1.1, ((![y.2, y.1.2] : CechFiber), y.1.1.2))) := p3.prodMk (hv.prodMk p2)
  have d0 := p0.differentiableOn.zpow (m := -((n - a : ℕ) : ℤ) - 1)
    (Or.inl fun y hy => (hmem y hy).2.2.1)
  have d1 := p1.differentiableOn.zpow (m := -(a : ℤ) - 1)
    (Or.inl fun y hy => (hmem y hy).2.1)
  have d2 := p2.differentiableOn.zpow (m := -h - 1)
    (Or.inl fun y hy => (hmem y hy).1)
  have dF := hF.comp hψ.differentiableOn (fun y hy => (hmem y hy).2.2.2)
  exact ((d0.mul d1).mul d2).mul dF

/-- `V2 × (circle of radius r) ⊆ V1`. -/
theorem S_3_1_cech_coeff_family_holomorphic_v1.V2_sub {k : ℕ} {T : Set (Fin k → ℂ)}
    {δ ρ r : ℝ} (hr : 0 < r) (hrδ : r < δ) {x : (Fin k → ℂ) × ℂ}
    (hx : x ∈ S_3_1_cech_coeff_family_holomorphic_v1.V2 k T δ ρ r) {w : ℂ} (hw : ‖w‖ = r) :
    (x, w) ∈ S_3_1_cech_coeff_family_holomorphic_v1.V1 k T δ ρ r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hx
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw
    linarith
  have e : max r ‖w‖ = r := by
    rw [hw, max_self]
  refine ⟨h1, h2, hw0, ?_, h3, ?_, h5⟩
  · show max r ‖w‖ < δ
    rw [e]
    exact hrδ
  · show max r ‖w‖ < δ * ‖x.2‖
    rw [e]
    exact h4

/-- `T × (circle of radius s) ⊆ V2`. -/
theorem S_3_1_cech_coeff_family_holomorphic_v1.T_sub {k : ℕ} {T : Set (Fin k → ℂ)}
    {δ ρ r s : ℝ} (hs : 0 < s) (hrδs : r < δ * s) (hsρ : s < ρ) (hsiρ : s⁻¹ < ρ)
    {t : Fin k → ℂ} (ht : t ∈ T) {z : ℂ} (hz : ‖z‖ = s) :
    (t, z) ∈ S_3_1_cech_coeff_family_holomorphic_v1.V2 k T δ ρ r := by
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    linarith
  refine ⟨ht, hz0, ?_, ?_, ?_⟩
  · show ‖z‖ < ρ
    rw [hz]
    exact hsρ
  · show r < δ * ‖z‖
    rw [hz]
    exact hrδs
  · show 1 < ρ * ‖z‖
    rw [hz]
    exact (inv_lt_iff_one_lt_mul₀ hs).1 hsiρ

theorem S_3_1_cech_coeff_family_holomorphic_v1 (h₁ : T_holo_circle_integral_differentiable) :
    T_3_1_cech_coeff_family_holomorphic := by
  unfold T_3_1_cech_coeff_family_holomorphic
  intro k T F δ ρ r s hT hr hs hrδ hrδs hsρ hsiρ hF n a h
  have d1 := S_3_1_cech_coeff_family_holomorphic_v1.step h₁
    (S_3_1_cech_coeff_family_holomorphic_v1.integrand_diff hr hF n a h)
    (S_3_1_cech_coeff_family_holomorphic_v1.V1_open δ ρ r hT) hr
    (fun _ hx _ hz => ⟨hx, hz⟩)
  have d2 := S_3_1_cech_coeff_family_holomorphic_v1.step h₁ d1
    (S_3_1_cech_coeff_family_holomorphic_v1.V2_open δ ρ r hT) hr
    (fun _ hx _ hw => S_3_1_cech_coeff_family_holomorphic_v1.V2_sub hr hrδ hx hw)
  have d3 := S_3_1_cech_coeff_family_holomorphic_v1.step h₁ d2 hT hs
    (fun _ ht _ hz => S_3_1_cech_coeff_family_holomorphic_v1.T_sub hs hrδs hsρ hsiρ ht hz)
  unfold cechCoeff
  exact d3.const_mul _

end ProjectiveTwistorEinsteinGerms.Cards
