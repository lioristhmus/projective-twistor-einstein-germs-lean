module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft13_flat_normal_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_flat_charts_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_trial_ray_derivative
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_amp_coeff_circle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_circle_integral_differentiable
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent MvPolynomial Set Filter MeasureTheory
open scoped Topology Interval

private class FT13FlatNormalHyp (P : Prop) : Prop where
  out : P

private abbrev C_5_flat_charts_cocycle [FT13FlatNormalHyp T_5_flat_charts_cocycle] : T_5_flat_charts_cocycle := FT13FlatNormalHyp.out
private abbrev C_5_trial_ray_derivative [FT13FlatNormalHyp T_5_trial_ray_derivative] : T_5_trial_ray_derivative := FT13FlatNormalHyp.out
private abbrev C_6_jet_amp_coeff_circle [FT13FlatNormalHyp T_6_jet_amp_coeff_circle] : T_6_jet_amp_coeff_circle := FT13FlatNormalHyp.out
private abbrev C_holo_circle_integral_differentiable [FT13FlatNormalHyp T_holo_circle_integral_differentiable] : T_holo_circle_integral_differentiable := FT13FlatNormalHyp.out

private theorem ft13_sympFlip_invol (y : Index → ℂ) : ft13SympFlip (ft13SympFlip y) = y := by
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [ft13SympFlip]


private theorem ft13_sympFlip_norm_le (y : Index → ℂ) : ‖ft13SympFlip y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun p => ?_
  rw [ft13SympFlip, norm_mul]
  have h1 : ‖(if p.1 = p.2 then (1 : ℂ) else -1)‖ = 1 := by
    split_ifs <;> simp
  rw [h1, one_mul]
  exact norm_le_pi_norm y _


private theorem ft13_sympFlip_norm (y : Index → ℂ) : ‖ft13SympFlip y‖ = ‖y‖ :=
  le_antisymm (ft13_sympFlip_norm_le y)
    (by simpa only [ft13_sympFlip_invol] using ft13_sympFlip_norm_le (ft13SympFlip y))

private theorem ft13_cutPoint_pivot (σ : P1P1Chart) (z : P9Pt) :
    ft13CutPoint σ z (wPivot σ) = 0 := by
  rcases σ with ⟨_ | _, _ | _⟩ <;>
    simp [ft13CutPoint, ft13SympFlip, ft13AmbientLabel, wPivot]


private theorem ft13_cutPoint_norm_le {δ R : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R) (σ : P1P1Chart) (z : P9Pt)
    (hz : z ∈ k5Tube δ R) : ‖ft13CutPoint σ z‖ ≤ (1 + R) * δ := by
  have h1 : ‖z 0 + z 4 * z 3‖ ≤ (1 + R) * δ := by
    calc ‖z 0 + z 4 * z 3‖ ≤ ‖z 0‖ + ‖z 4 * z 3‖ := norm_add_le _ _
      _ = ‖z 0‖ + ‖z 4‖ * ‖z 3‖ := by rw [norm_mul]
      _ ≤ δ + R * δ := add_le_add hz.1.le (mul_le_mul hz.2.2.2.2.le hz.2.2.1.le (norm_nonneg _)
          (zero_le_one.trans hR))
      _ = (1 + R) * δ := by ring
  have h2 : ‖z 1‖ ≤ (1 + R) * δ := by nlinarith [hz.2.1]
  have h3 : ‖-z 3‖ ≤ (1 + R) * δ := by rw [norm_neg]; nlinarith [hz.2.2.1]
  have h0 : ‖(0 : ℂ)‖ ≤ (1 + R) * δ := by rw [norm_zero]; positivity
  rw [ft13CutPoint, ft13_sympFlip_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
  unfold ft13AmbientLabel
  split_ifs <;> first | exact h1 | exact h3 | exact h2 | exact h0

private theorem ft13_flatPt_cutPoint (σ : P1P1Chart) (z : P9Pt) :
    ft13FlatPt σ (z 2, z 4) (ft13CutPoint σ z) = z := by
  rcases σ with ⟨_ | _, _ | _⟩ <;> funext d <;> fin_cases d <;>
    simp [ft13FlatPt, ft13CutPoint, ft13SympFlip, ft13AmbientLabel]


private theorem ft13_flatPt_ray (σ : P1P1Chart) (q : ℂ × ℂ) (y : Index → ℂ) (t : ℂ) :
    ft13FlatPt σ q (y + t • wNullFrame σ q) = ft13FlatPt σ q y := by
  rcases σ with ⟨_ | _, _ | _⟩ <;> funext d <;> fin_cases d <;>
    simp [ft13FlatPt, ft13SympFlip, wNullFrame, wSpin] <;> ring


private theorem ft13_flatPt_transition (σ τ : P1P1Chart) (q : ℂ × ℂ) (y : Index → ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    k5Transition σ.swap τ.swap (ft13FlatPt σ q y) = ft13FlatPt τ (p1p1Coord σ τ q) y := by
  rcases σ with ⟨_ | _, _ | _⟩ <;> rcases τ with ⟨_ | _, _ | _⟩ <;> funext d <;> fin_cases d <;>
    simp_all [ft13FlatPt, ft13SympFlip, k5Transition, k5FlipPi, k5FlipKappa, p1p1Coord,
      p1FactorCoord] <;>
    field_simp [*] <;> ring


private theorem ft13_cutPoint_transition (σ τ : P1P1Chart) (z : P9Pt) (hz : z ∈ k5Overlap σ.swap τ.swap) :
    ∃ t : ℂ, ft13CutPoint τ (k5Transition σ.swap τ.swap z) =
      ft13CutPoint σ z + t • wNullFrame σ (z 2, z 4) := by
  refine ⟨ft13CutPoint τ (k5Transition σ.swap τ.swap z) (wPivot σ), ?_⟩
  rcases hz with ⟨h4, h2⟩
  rcases σ with ⟨_ | _, _ | _⟩ <;> rcases τ with ⟨_ | _, _ | _⟩ <;>
    funext ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;>
    simp_all [ft13CutPoint, ft13SympFlip, ft13AmbientLabel, k5Transition, k5FlipPi, k5FlipKappa,
      wPivot, wNullFrame, wSpin] <;>
    field_simp [*] <;> ring


private theorem ft13_wNullFrame_transition (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    wNullFrame σ q = p1p1Mult 1 1 σ τ q • wNullFrame τ (p1p1Coord σ τ q) := by
  rcases σ with ⟨_ | _, _ | _⟩ <;> rcases τ with ⟨_ | _, _ | _⟩ <;>
    funext ⟨a, b⟩ <;> fin_cases a <;> fin_cases b <;>
    simp_all [wNullFrame, wSpin, p1p1Mult, p1FactorMult, p1p1Coord, p1FactorCoord] <;>
    field_simp [*]


private theorem ft13_k5Multiplier_inv_eq_p1p1Mult (i j : K5Chart) (z : P9Pt) :
    (k5Multiplier i j z)⁻¹ = p1p1Mult 1 1 i.swap j.swap (z 2, z 4) := by
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
    simp [k5Multiplier, p1p1Mult, p1FactorMult, mul_comm]


private theorem ft13_wHitPoint_eq_add_smul (y k : Index → ℂ) (t : ℂ) :
    wHitPoint y k t = y + t • k :=
  funext fun _ => rfl


private theorem ft13_eval_rayInvariant_shift [FT13FlatNormalHyp T_5_trial_ray_derivative] (k : Index → ℂ) (p : D5Poly) (hp : wRayD k p = 0)
    (y : Index → ℂ) (t : ℂ) : eval (y + t • k) p = eval y p := by
  have hderiv : ∀ r : ℝ,
      HasDerivAt (fun s : ℝ => eval (wHitPoint y k ((s : ℂ) * t)) p) 0 r := by
    intro r
    have hlin : HasDerivAt (fun s : ℂ => s * t) t (r : ℂ) := by
      simpa using (hasDerivAt_id (r : ℂ)).mul_const t
    have hcomp := ((C_5_trial_ray_derivative p k y ((r : ℂ) * t)).comp (r : ℂ) hlin).comp_ofReal
    rw [hp, map_zero, zero_mul] at hcomp
    exact hcomp
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun r _ => hderiv r) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, Complex.ofReal_one, Complex.ofReal_zero,
    one_mul, zero_mul] at hint
  rw [ft13_wHitPoint_eq_add_smul, ft13_wHitPoint_eq_add_smul, zero_smul, add_zero] at hint
  exact sub_eq_zero.mp hint.symm


private theorem ft13_flatPt_mem_tube {δ R ρ : ℝ} (hρ : (1 + R) * ρ ≤ δ)
    (σ : P1P1Chart) (q : ℂ × ℂ) (hq1 : ‖q.1‖ < R) (hq2 : ‖q.2‖ < R)
    (y : Index → ℂ) (hy : ‖y‖ < ρ) :
    ft13FlatPt σ q y ∈ k5Tube δ R := by
  have hxn : ∀ p : Index, ‖ft13SympFlip y p‖ < ρ := fun p =>
    (norm_le_pi_norm (ft13SympFlip y) p).trans_lt (by rwa [ft13_sympFlip_norm])
  have hlin : ∀ (u : ℂ) (p₁ p₂ : Index), ‖u‖ < R →
      ‖ft13SympFlip y p₁ + u * ft13SympFlip y p₂‖ < δ := by
    intro u p₁ p₂ hu
    calc ‖ft13SympFlip y p₁ + u * ft13SympFlip y p₂‖
        ≤ ‖ft13SympFlip y p₁‖ + ‖u * ft13SympFlip y p₂‖ := norm_add_le _ _
      _ = ‖ft13SympFlip y p₁‖ + ‖u‖ * ‖ft13SympFlip y p₂‖ := by rw [norm_mul]
      _ < ρ + R * ρ := add_lt_add (hxn p₁) (mul_lt_mul'' hu (hxn p₂) (norm_nonneg _) (norm_nonneg _))
      _ = (1 + R) * ρ := by ring
      _ ≤ δ := hρ
  refine ⟨?_, ?_, ?_, hq1, hq2⟩
  · exact hlin q.2 _ _ hq2
  · exact hlin q.2 _ _ hq2
  · simpa only [ft13FlatPt, Matrix.cons_val, norm_neg] using hlin q.1 _ _ hq1


private theorem ft13_flatPt_differentiable (σ : P1P1Chart) :
    Differentiable ℂ (fun s : (ℂ × ℂ) × (Index → ℂ) => ft13FlatPt σ s.1 s.2) := by
  have hq1 : Differentiable ℂ (fun s : (ℂ × ℂ) × (Index → ℂ) => s.1.1) :=
    differentiable_fst.comp differentiable_fst
  have hq2 : Differentiable ℂ (fun s : (ℂ × ℂ) × (Index → ℂ) => s.1.2) :=
    differentiable_snd.comp differentiable_fst
  have hcoord : ∀ p : Index,
      Differentiable ℂ (fun s : (ℂ × ℂ) × (Index → ℂ) => ft13SympFlip s.2 p) := fun p =>
    (differentiable_const _).mul
      (Differentiable.comp (g := fun y : Index → ℂ => y (p.1 + 1, p.2 + 1))
        (differentiable_apply (p.1 + 1, p.2 + 1)) differentiable_snd)
  apply differentiable_pi.mpr
  intro d
  fin_cases d
  · exact (hcoord _).add (hq2.mul (hcoord _))
  · exact (hcoord _).add (hq2.mul (hcoord _))
  · exact hq1
  · exact ((hcoord _).add (hq1.mul (hcoord _))).neg
  · exact hq2


private theorem ft13_cutPoint_differentiable (σ : P1P1Chart) :
    Differentiable ℂ (fun z : P9Pt => ft13CutPoint σ z) := by
  have hd04 : Differentiable ℂ (fun z : P9Pt => z 0 + z 4 * z 3) :=
    (differentiable_apply 0).add ((differentiable_apply 4).mul (differentiable_apply 3))
  have hd3 : Differentiable ℂ (fun z : P9Pt => -z 3) := (differentiable_apply 3).neg
  have hd1 : Differentiable ℂ (fun z : P9Pt => z 1) := differentiable_apply 1
  have hd0 : Differentiable ℂ (fun _ : P9Pt => (0 : ℂ)) := differentiable_const 0
  apply differentiable_pi.mpr
  intro p
  unfold ft13CutPoint ft13SympFlip ft13AmbientLabel
  refine (differentiable_const _).mul ?_
  split_ifs <;> first | exact hd04 | exact hd3 | exact hd1 | exact hd0


private theorem ft13_isOpen_k5Tube (δ R : ℝ) : IsOpen (k5Tube δ R) := by
  have hlt : ∀ (d : Fin 5) (c : ℝ), IsOpen {x : P9Pt | ‖x d‖ < c} := fun d c =>
    isOpen_lt (continuous_apply d).norm continuous_const
  exact (hlt 0 δ).inter ((hlt 1 δ).inter ((hlt 3 δ).inter ((hlt 2 R).inter (hlt 4 R))))


private theorem ft13_isOpen_p1p1Overlap3 (R : ℝ) (σ τ υ : P1P1Chart) :
    IsOpen (p1p1Overlap3 R σ τ υ) := by
  have factor : ∀ (proj : ℂ × ℂ → ℂ), Continuous proj → ∀ (cut : Prop),
      IsOpen {p : ℂ × ℂ | ‖proj p‖ < R ∧ (cut → R⁻¹ < ‖proj p‖)} := by
    intro proj hproj cut
    by_cases h : cut
    · simpa [h, Set.ofPred_and] using
        (isOpen_lt hproj.norm continuous_const).inter (isOpen_lt continuous_const hproj.norm)
    · simpa [h] using isOpen_lt hproj.norm (continuous_const (y := R))
  exact (factor Prod.fst continuous_fst _).inter (factor Prod.snd continuous_snd _)


private theorem ft13_flatPt_normal_smul (σ : P1P1Chart) (q : ℂ × ℂ) (y : Index → ℂ) (t : ℂ)
    (i : Fin 5) (hi : i ∈ k5NormalIdx) :
    ft13FlatPt σ q (t • y) i = t * ft13FlatPt σ q y i := by
  simp only [k5NormalIdx, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> rcases σ with ⟨_ | _, _ | _⟩ <;>
    simp [ft13FlatPt, ft13SympFlip] <;> ring


private theorem ft13_k5Multiplier_ne_zero {i j : K5Chart} {z : P9Pt} (hz : z ∈ k5Overlap i j) :
    k5Multiplier i j z ≠ 0 := by
  rcases hz with ⟨h4, h2⟩
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;> simp_all [k5Multiplier]

private theorem ft13_vec4_eta (y : Index → ℂ) :
    ft13Vec4 (y (0, 0)) (y (0, 1)) (y (1, 0)) (y (1, 1)) = y := by
  funext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> rfl


private theorem ft13_vec4_norm_lt {r : ℝ} (hr : 0 < r) {a b c d : ℂ}
    (ha : ‖a‖ < r) (hb : ‖b‖ < r) (hc : ‖c‖ < r) (hd : ‖d‖ < r) :
    ‖ft13Vec4 a b c d‖ < r := by
  refine (pi_norm_lt_iff hr).mpr fun ⟨i, j⟩ => ?_
  fin_cases i <;> fin_cases j <;> assumption


private theorem ft13_vec4_differentiable :
    Differentiable ℂ (fun p : ((ℂ × ℂ) × ℂ) × ℂ => ft13Vec4 p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  apply differentiable_pi.mpr
  intro ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> dsimp [ft13Vec4] <;> fun_prop

private theorem ampTaylorCoeff_param_circle [FT13FlatNormalHyp T_6_jet_amp_coeff_circle] [FT13FlatNormalHyp T_holo_circle_integral_differentiable] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {ρ ρ₁ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < ρ₁)
    (G : E → ℂ → ℂ)
    (hG : DifferentiableOn ℂ (fun p : E × ℂ => G p.1 p.2) (U ×ˢ Metric.ball 0 ρ₁))
    (k : ℕ) :
    (∀ x ∈ U, ampTaylorCoeff (G x) k =
      circleIntegral (fun w => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w ^ (k + 1))⁻¹) * G x w)
        0 ρ) ∧
    DifferentiableOn ℂ (fun x => ampTaylorCoeff (G x) k) U := by
  have heq : ∀ x ∈ U, ampTaylorCoeff (G x) k =
      circleIntegral (fun w => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w ^ (k + 1))⁻¹) * G x w)
        0 ρ := by
    intro x hx
    have hpair : DifferentiableOn ℂ (fun w : ℂ => (x, w)) (Metric.closedBall 0 ρ) :=
      (differentiableOn_const x).prodMk differentiableOn_id
    have hdiff : DifferentiableOn ℂ (G x) (Metric.closedBall 0 ρ) :=
      hG.comp hpair fun w hw => ⟨hx, by
        rw [Metric.mem_ball, dist_zero_right]
        exact (by simpa only [Metric.mem_closedBall, dist_zero_right] using hw : ‖w‖ ≤ ρ).trans_lt hρ₁⟩
    exact C_6_jet_amp_coeff_circle (G x) ρ hρ hdiff k
  refine ⟨heq, ?_⟩
  have hsub : U ×ˢ Metric.sphere (0 : ℂ) |ρ| ⊆ U ×ˢ Metric.ball 0 ρ₁ := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    have hwn : ‖p.2‖ = ρ := by
      have := mem_sphere_zero_iff_norm.mp hp.2
      rwa [abs_of_pos hρ] at this
    linarith
  have hcont : ContinuousOn
      (fun p : E × ℂ => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (p.2 ^ (k + 1))⁻¹) * G p.1 p.2)
      (U ×ˢ Metric.sphere 0 |ρ|) := by
    have hker : ContinuousOn
        (fun p : E × ℂ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (p.2 ^ (k + 1))⁻¹)
        (U ×ˢ Metric.sphere 0 |ρ|) := by
      refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_snd.pow (k + 1)) ?_)
      intro p hp
      have hwn : ‖p.2‖ = ρ := by
        have := mem_sphere_zero_iff_norm.mp hp.2
        rwa [abs_of_pos hρ] at this
      exact pow_ne_zero _ (norm_pos_iff.mp (hwn ▸ hρ))
    exact hker.mul (hG.continuousOn.mono hsub)
  have hslice : ∀ w ∈ Metric.sphere (0 : ℂ) |ρ|,
      DifferentiableOn ℂ
        (fun x => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w ^ (k + 1))⁻¹) * G x w) U := by
    intro w hw
    have hwball : w ∈ Metric.ball (0 : ℂ) ρ₁ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hwn : ‖w‖ = ρ := by
        have := mem_sphere_zero_iff_norm.mp hw
        rwa [abs_of_pos hρ] at this
      linarith
    have hpair : DifferentiableOn ℂ (fun x : E => (x, w)) U :=
      differentiableOn_id.prodMk (differentiableOn_const w)
    have hGx : DifferentiableOn ℂ (fun x => G x w) U :=
      hG.comp hpair fun x hx => ⟨hx, hwball⟩
    exact (differentiableOn_const _).mul hGx
  have hci := C_holo_circle_integral_differentiable E U
    (fun x w => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w ^ (k + 1))⁻¹) * G x w) 0 ρ hU hcont hslice
  exact hci.congr fun x hx => heq x hx

private theorem ft13_taylorCoeff4_param [FT13FlatNormalHyp T_6_jet_amp_coeff_circle] [FT13FlatNormalHyp T_holo_circle_integral_differentiable] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {ρ ρ₁ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < ρ₁)
    (G : E → (Index → ℂ) → ℂ)
    (hG : DifferentiableOn ℂ (fun p : E × (Index → ℂ) => G p.1 p.2) (U ×ˢ Metric.ball 0 ρ₁))
    (e : Index →₀ ℕ) :
    (∀ x ∈ U, ft13TaylorCoeff4 (G x) e = ft13CauchyCoeff4 ρ (G x) e) ∧
    DifferentiableOn ℂ (fun x => ft13TaylorCoeff4 (G x) e) U := by
  have hρ₁_pos : 0 < ρ₁ := hρ.trans hρ₁
  have hB : IsOpen (Metric.ball (0 : ℂ) ρ₁) := Metric.isOpen_ball
  let G3 : ((E × ℂ) × ℂ) × ℂ → ℂ → ℂ := fun p z11 =>
    G p.1.1.1 (ft13Vec4 p.1.1.2 p.1.2 p.2 z11)
  have hG3 : DifferentiableOn ℂ (fun p : ((((E × ℂ) × ℂ) × ℂ) × ℂ) => G3 p.1 p.2)
      ((((U ×ˢ Metric.ball 0 ρ₁) ×ˢ Metric.ball 0 ρ₁) ×ˢ Metric.ball 0 ρ₁) ×ˢ Metric.ball 0 ρ₁) := by
    have h_e : Differentiable ℂ (fun p : ((((E × ℂ) × ℂ) × ℂ) × ℂ) => p.1.1.1.1) :=
      differentiable_fst.comp (differentiable_fst.comp (differentiable_fst.comp differentiable_fst))
    have h_00 : Differentiable ℂ (fun p : ((((E × ℂ) × ℂ) × ℂ) × ℂ) => p.1.1.1.2) :=
      differentiable_snd.comp (differentiable_fst.comp (differentiable_fst.comp differentiable_fst))
    have h_01 : Differentiable ℂ (fun p : ((((E × ℂ) × ℂ) × ℂ) × ℂ) => p.1.1.2) :=
      differentiable_snd.comp (differentiable_fst.comp differentiable_fst)
    have h_10 : Differentiable ℂ (fun p : ((((E × ℂ) × ℂ) × ℂ) × ℂ) => p.1.2) :=
      differentiable_snd.comp differentiable_fst
    have h_11 : Differentiable ℂ (fun p : ((((E × ℂ) × ℂ) × ℂ) × ℂ) => p.2) :=
      differentiable_snd
    have hmap : Differentiable ℂ
        (fun p : ((((E × ℂ) × ℂ) × ℂ) × ℂ) =>
          (p.1.1.1.1, ft13Vec4 p.1.1.1.2 p.1.1.2 p.1.2 p.2)) :=
      h_e.prodMk (ft13_vec4_differentiable.comp (((h_00.prodMk h_01).prodMk h_10).prodMk h_11))
    refine hG.comp hmap.differentiableOn fun p hp => ?_
    refine ⟨hp.1.1.1.1, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact ft13_vec4_norm_lt hρ₁_pos
      (by simpa [Metric.mem_ball, dist_zero_right] using hp.1.1.1.2)
      (by simpa [Metric.mem_ball, dist_zero_right] using hp.1.1.2)
      (by simpa [Metric.mem_ball, dist_zero_right] using hp.1.2)
      (by simpa [Metric.mem_ball, dist_zero_right] using hp.2)
  obtain ⟨h3_eq, h3_diff⟩ := ampTaylorCoeff_param_circle
    (((hU.prod hB).prod hB).prod hB) hρ hρ₁ G3 hG3 (e (1, 1))
  let G2 : (E × ℂ) × ℂ → ℂ → ℂ := fun p z10 => ampTaylorCoeff (G3 (p, z10)) (e (1, 1))
  obtain ⟨h2_eq, h2_diff⟩ := ampTaylorCoeff_param_circle
    ((hU.prod hB).prod hB) hρ hρ₁ G2 h3_diff (e (1, 0))
  let G1 : E × ℂ → ℂ → ℂ := fun p z01 => ampTaylorCoeff (G2 (p, z01)) (e (1, 0))
  obtain ⟨h1_eq, h1_diff⟩ := ampTaylorCoeff_param_circle
    (hU.prod hB) hρ hρ₁ G1 h2_diff (e (0, 1))
  let G0 : E → ℂ → ℂ := fun x z00 => ampTaylorCoeff (G1 (x, z00)) (e (0, 1))
  obtain ⟨h0_eq, h0_diff⟩ := ampTaylorCoeff_param_circle hU hρ hρ₁ G0 h1_diff (e (0, 0))
  refine ⟨?_, h0_diff⟩
  intro x hx
  have hsphere : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, w ∈ Metric.ball (0 : ℂ) ρ₁ := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hw]
    exact hρ₁
  change ampTaylorCoeff (G0 x) (e (0, 0)) = _
  rw [h0_eq x hx]
  unfold ft13CauchyCoeff4
  refine circleIntegral.integral_congr hρ.le fun w00 hw00 => ?_
  congr 1
  change ampTaylorCoeff (G1 (x, w00)) (e (0, 1)) = _
  rw [h1_eq (x, w00) ⟨hx, hsphere w00 hw00⟩]
  refine circleIntegral.integral_congr hρ.le fun w01 hw01 => ?_
  congr 1
  change ampTaylorCoeff (G2 ((x, w00), w01)) (e (1, 0)) = _
  rw [h2_eq ((x, w00), w01) ⟨⟨hx, hsphere w00 hw00⟩, hsphere w01 hw01⟩]
  refine circleIntegral.integral_congr hρ.le fun w10 hw10 => ?_
  congr 1
  exact h3_eq (((x, w00), w01), w10) ⟨⟨⟨hx, hsphere w00 hw00⟩, hsphere w01 hw01⟩, hsphere w10 hw10⟩


private theorem ft13_taylorCoeff4_eq_cauchyCoeff4 [FT13FlatNormalHyp T_6_jet_amp_coeff_circle] [FT13FlatNormalHyp T_holo_circle_integral_differentiable] {ρ ρ₁ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < ρ₁)
    {F : (Index → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 ρ₁)) (e : Index →₀ ℕ) :
    ft13TaylorCoeff4 F e = ft13CauchyCoeff4 ρ F e := by
  have hG : DifferentiableOn ℂ (fun p : ℂ × (Index → ℂ) => F p.2)
      (Set.univ ×ˢ Metric.ball 0 ρ₁) :=
    hF.comp differentiableOn_snd fun _ hp => hp.2
  exact (ft13_taylorCoeff4_param isOpen_univ hρ hρ₁ (fun (_ : ℂ) y => F y) hG e).1 0 (Set.mem_univ _)


private theorem circleIntegral_cauchy_norm_le {ρ M : ℝ} (hρ : 0 < ρ) (k : ℕ) {g : ℂ → ℂ}
    (hg : ∀ w : ℂ, ‖w‖ = ρ → ‖g w‖ ≤ M) :
    ‖circleIntegral (fun w => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w ^ (k + 1))⁻¹) * g w) 0 ρ‖ ≤
      (ρ⁻¹) ^ k * M := by
  have hnorm_pi : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I,
      Complex.norm_of_nonneg Real.pi_pos.le, mul_one]
  have hint : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
      ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w ^ (k + 1))⁻¹) * g w‖ ≤
        ((2 * Real.pi)⁻¹ * (ρ ^ (k + 1))⁻¹) * M := by
    intro w hw
    have hwn : ‖w‖ = ρ := mem_sphere_zero_iff_norm.mp hw
    rw [norm_mul, norm_mul, hnorm_pi, norm_inv, norm_pow, hwn]
    exact mul_le_mul_of_nonneg_left (hg w hwn) (by positivity)
  have hci := circleIntegral.norm_integral_le_of_norm_le_const hρ.le hint
  have hpi : 2 * Real.pi * (2 * Real.pi)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hρ_cancel : ρ * (ρ ^ (k + 1))⁻¹ = (ρ⁻¹) ^ k := by
    rw [pow_succ, mul_inv, inv_pow, ← mul_assoc, mul_comm ρ _, mul_assoc,
      mul_inv_cancel₀ hρ.ne', mul_one]
  calc ‖circleIntegral (fun w => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w ^ (k + 1))⁻¹) * g w) 0 ρ‖
      ≤ 2 * Real.pi * ρ * (((2 * Real.pi)⁻¹ * (ρ ^ (k + 1))⁻¹) * M) := hci
    _ = (2 * Real.pi * (2 * Real.pi)⁻¹) * (ρ * (ρ ^ (k + 1))⁻¹) * M := by ring
    _ = (ρ⁻¹) ^ k * M := by rw [hpi, hρ_cancel, one_mul]


private theorem degree_eq_sum4 (e : Index →₀ ℕ) :
    e.degree = e (0, 0) + e (0, 1) + e (1, 0) + e (1, 1) := by
  have hsum : e.degree = ∑ α : Index, e α := Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)
  rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

private theorem ft13_cauchyCoeff4_norm_le {ρ M : ℝ} (hρ : 0 < ρ) (F : (Index → ℂ) → ℂ) (e : Index →₀ ℕ)
    (hF : ∀ y : Index → ℂ, (∀ α, ‖y α‖ = ρ) → ‖F y‖ ≤ M) :
    ‖ft13CauchyCoeff4 ρ F e‖ ≤ M * (ρ⁻¹) ^ e.degree := by
  have hdeg : e.degree = e (0, 0) + e (0, 1) + e (1, 0) + e (1, 1) := degree_eq_sum4 e
  have h4 : ∀ w00 w01 w10 : ℂ, ‖w00‖ = ρ → ‖w01‖ = ρ → ‖w10‖ = ρ →
      ‖circleIntegral (fun w11 =>
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
          F (ft13Vec4 w00 w01 w10 w11)) 0 ρ‖ ≤ (ρ⁻¹) ^ e (1, 1) * M := by
    intro w00 w01 w10 h00 h01 h10
    refine circleIntegral_cauchy_norm_le hρ (e (1, 1)) fun w11 h11 => hF _ fun ⟨a, b⟩ => ?_
    fin_cases a <;> fin_cases b <;> assumption
  have h3 : ∀ w00 w01 : ℂ, ‖w00‖ = ρ → ‖w01‖ = ρ →
      ‖circleIntegral (fun w10 =>
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w10 ^ (e (1, 0) + 1))⁻¹) *
          circleIntegral (fun w11 =>
            ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
              F (ft13Vec4 w00 w01 w10 w11)) 0 ρ) 0 ρ‖ ≤
        (ρ⁻¹) ^ e (1, 0) * ((ρ⁻¹) ^ e (1, 1) * M) :=
    fun w00 w01 h00 h01 => circleIntegral_cauchy_norm_le hρ (e (1, 0)) fun w10 h10 =>
      h4 w00 w01 w10 h00 h01 h10
  have h2 : ∀ w00 : ℂ, ‖w00‖ = ρ →
      ‖circleIntegral (fun w01 =>
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w01 ^ (e (0, 1) + 1))⁻¹) *
          circleIntegral (fun w10 =>
            ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w10 ^ (e (1, 0) + 1))⁻¹) *
              circleIntegral (fun w11 =>
                ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                  F (ft13Vec4 w00 w01 w10 w11)) 0 ρ) 0 ρ) 0 ρ‖ ≤
        (ρ⁻¹) ^ e (0, 1) * ((ρ⁻¹) ^ e (1, 0) * ((ρ⁻¹) ^ e (1, 1) * M)) :=
    fun w00 h00 => circleIntegral_cauchy_norm_le hρ (e (0, 1)) fun w01 h01 => h3 w00 w01 h00 h01
  have h1 := circleIntegral_cauchy_norm_le hρ (e (0, 0)) h2
  calc ‖ft13CauchyCoeff4 ρ F e‖
      ≤ (ρ⁻¹) ^ e (0, 0) * ((ρ⁻¹) ^ e (0, 1) * ((ρ⁻¹) ^ e (1, 0) * ((ρ⁻¹) ^ e (1, 1) * M))) := h1
    _ = M * (ρ⁻¹) ^ e.degree := by
        rw [hdeg, pow_add, pow_add, pow_add]
        ring


private theorem circleIntegral_combine_cont {ρ : ℝ} (hρ : 0 < ρ) {f g : ℂ → ℂ} (c : ℂ)
    (hf : ContinuousOn f (Metric.sphere 0 ρ)) (hg : ContinuousOn g (Metric.sphere 0 ρ)) :
    circleIntegral (fun w => f w + c * g w) 0 ρ =
      circleIntegral f 0 ρ + c * circleIntegral g 0 ρ := by
  have hif : CircleIntegrable f 0 ρ := by
    apply ContinuousOn.circleIntegrable hρ.le
    simpa [abs_of_pos hρ] using hf
  have hig : CircleIntegrable g 0 ρ := by
    apply ContinuousOn.circleIntegrable hρ.le
    simpa [abs_of_pos hρ] using hg
  have hig' : CircleIntegrable (fun w => c * g w) 0 ρ := hig.const_smul (a := c)
  rw [circleIntegral.integral_add hif hig', circleIntegral.integral_const_mul]

set_option maxHeartbeats 600000 in
private theorem ft13_taylorCoeff4_combine [FT13FlatNormalHyp T_6_jet_amp_coeff_circle] [FT13FlatNormalHyp T_holo_circle_integral_differentiable] {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) {F G : (Index → ℂ) → ℂ} (c : ℂ)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 ρ₁))
    (hG : DifferentiableOn ℂ G (Metric.ball 0 ρ₁)) (e : Index →₀ ℕ) :
    ft13TaylorCoeff4 (fun y => F y + c * G y) e =
      ft13TaylorCoeff4 F e + c * ft13TaylorCoeff4 G e := by
  have hFG : DifferentiableOn ℂ (fun y => F y + c * G y) (Metric.ball 0 ρ₁) :=
    hF.add (hG.const_mul c)
  let ρ := ρ₁ / 2
  have hρ : 0 < ρ := half_pos hρ₁
  have hρ_lt : ρ < ρ₁ := half_lt_self hρ₁
  rw [ft13_taylorCoeff4_eq_cauchyCoeff4 hρ hρ_lt hFG,
    ft13_taylorCoeff4_eq_cauchyCoeff4 hρ hρ_lt hF,
    ft13_taylorCoeff4_eq_cauchyCoeff4 hρ hρ_lt hG]
  have hker : ∀ k : ℕ, ContinuousOn
      (fun w : ℂ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w ^ (k + 1))⁻¹) (Metric.sphere 0 ρ) := by
    intro k
    refine continuousOn_const.mul (ContinuousOn.inv₀ (continuousOn_id.pow (k + 1)) ?_)
    intro w hw
    exact pow_ne_zero _ (norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hw).symm ▸ hρ))
  have hcont_eval : ∀ {H : (Index → ℂ) → ℂ}, DifferentiableOn ℂ H (Metric.ball 0 ρ₁) →
      ∀ k : ℕ, ContinuousOn (fun p : ((ℂ × ℂ) × ℂ) × ℂ =>
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (p.2 ^ (k + 1))⁻¹) *
          H (ft13Vec4 p.1.1.1 p.1.1.2 p.1.2 p.2))
        (((Metric.sphere 0 ρ ×ˢ Metric.sphere 0 ρ) ×ˢ Metric.sphere 0 ρ) ×ˢ Metric.sphere 0 ρ) := by
    intro H hH k
    have hmaps : Set.MapsTo (fun p : ((ℂ × ℂ) × ℂ) × ℂ => ft13Vec4 p.1.1.1 p.1.1.2 p.1.2 p.2)
        (((Metric.sphere 0 ρ ×ˢ Metric.sphere 0 ρ) ×ˢ Metric.sphere 0 ρ) ×ˢ Metric.sphere 0 ρ)
        (Metric.ball 0 ρ₁) := by
      intro p hp
      rw [Metric.mem_ball, dist_zero_right]
      exact ft13_vec4_norm_lt hρ₁
        (by rw [mem_sphere_zero_iff_norm.mp hp.1.1.1]; exact hρ_lt)
        (by rw [mem_sphere_zero_iff_norm.mp hp.1.1.2]; exact hρ_lt)
        (by rw [mem_sphere_zero_iff_norm.mp hp.1.2]; exact hρ_lt)
        (by rw [mem_sphere_zero_iff_norm.mp hp.2]; exact hρ_lt)
    exact ((hker k).comp continuousOn_snd fun _ hp => hp.2).mul
      (hH.continuousOn.comp ft13_vec4_differentiable.continuous.continuousOn hmaps)
  have hstep : ∀ {H : (Index → ℂ) → ℂ}, DifferentiableOn ℂ H (Metric.ball 0 ρ₁) →
      (∀ w00 w01 w10, w00 ∈ Metric.sphere (0 : ℂ) ρ → w01 ∈ Metric.sphere (0 : ℂ) ρ →
        w10 ∈ Metric.sphere (0 : ℂ) ρ →
        ContinuousOn (fun w11 =>
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
            H (ft13Vec4 w00 w01 w10 w11)) (Metric.sphere 0 ρ)) ∧
      (∀ w00 w01, w00 ∈ Metric.sphere (0 : ℂ) ρ → w01 ∈ Metric.sphere (0 : ℂ) ρ →
        ContinuousOn (fun w10 =>
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w10 ^ (e (1, 0) + 1))⁻¹) *
            circleIntegral (fun w11 =>
              ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                H (ft13Vec4 w00 w01 w10 w11)) 0 ρ) (Metric.sphere 0 ρ)) ∧
      (∀ w00, w00 ∈ Metric.sphere (0 : ℂ) ρ →
        ContinuousOn (fun w01 =>
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w01 ^ (e (0, 1) + 1))⁻¹) *
            circleIntegral (fun w10 =>
              ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w10 ^ (e (1, 0) + 1))⁻¹) *
                circleIntegral (fun w11 =>
                  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                    H (ft13Vec4 w00 w01 w10 w11)) 0 ρ) 0 ρ) (Metric.sphere 0 ρ)) ∧
      ContinuousOn (fun w00 =>
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w00 ^ (e (0, 0) + 1))⁻¹) *
          circleIntegral (fun w01 =>
            ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w01 ^ (e (0, 1) + 1))⁻¹) *
              circleIntegral (fun w10 =>
                ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w10 ^ (e (1, 0) + 1))⁻¹) *
                  circleIntegral (fun w11 =>
                    ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                      H (ft13Vec4 w00 w01 w10 w11)) 0 ρ) 0 ρ) 0 ρ) (Metric.sphere 0 ρ) := by
    intro H hH
    have hB : IsOpen (Metric.ball (0 : ℂ) ρ₁) := Metric.isOpen_ball
    have hsB : Metric.sphere (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) ρ₁ := fun w hw => by
      rw [Metric.mem_ball, dist_zero_right, mem_sphere_zero_iff_norm.mp hw]; exact hρ_lt
    let H3 : (ℂ × ℂ) × ℂ → ℂ → ℂ := fun p z11 => H (ft13Vec4 p.1.1 p.1.2 p.2 z11)
    have hG3 : DifferentiableOn ℂ (fun p : ((ℂ × ℂ) × ℂ) × ℂ => H3 p.1 p.2)
        (((Metric.ball 0 ρ₁ ×ˢ Metric.ball 0 ρ₁) ×ˢ Metric.ball 0 ρ₁) ×ˢ Metric.ball 0 ρ₁) :=
      hH.comp ft13_vec4_differentiable.differentiableOn fun p hp => by
        rw [Metric.mem_ball, dist_zero_right]
        exact ft13_vec4_norm_lt hρ₁
          (by simpa [Metric.mem_ball, dist_zero_right] using hp.1.1.1)
          (by simpa [Metric.mem_ball, dist_zero_right] using hp.1.1.2)
          (by simpa [Metric.mem_ball, dist_zero_right] using hp.1.2)
          (by simpa [Metric.mem_ball, dist_zero_right] using hp.2)
    obtain ⟨h3eq, h3d⟩ := ampTaylorCoeff_param_circle ((hB.prod hB).prod hB) hρ hρ_lt H3 hG3 (e (1, 1))
    let H2 : ℂ × ℂ → ℂ → ℂ := fun p z10 => ampTaylorCoeff (H3 (p, z10)) (e (1, 1))
    obtain ⟨h2eq, h2d⟩ := ampTaylorCoeff_param_circle (hB.prod hB) hρ hρ_lt H2 h3d (e (1, 0))
    let H1 : ℂ → ℂ → ℂ := fun z00 z01 => ampTaylorCoeff (H2 (z00, z01)) (e (1, 0))
    obtain ⟨h1eq, h1d⟩ := ampTaylorCoeff_param_circle hB hρ hρ_lt H1 h2d (e (0, 1))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w00 w01 w10 h00 h01 h10
      have hp11 : ContinuousOn (fun w11 : ℂ => (((w00, w01), w10), w11)) (Metric.sphere 0 ρ) :=
        continuousOn_const.prodMk continuousOn_id
      exact (hcont_eval hH (e (1, 1))).comp hp11 fun w11 h11 => ⟨⟨⟨h00, h01⟩, h10⟩, h11⟩
    · intro w00 w01 h00 h01
      have hci : ContinuousOn (fun w10 => circleIntegral (fun w11 =>
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
            H (ft13Vec4 w00 w01 w10 w11)) 0 ρ) (Metric.sphere 0 ρ) := by
        have hp10 : ContinuousOn (fun w10 : ℂ => ((w00, w01), w10)) (Metric.sphere 0 ρ) :=
          continuousOn_const.prodMk continuousOn_id
        have hcomp : ContinuousOn (fun w10 => ampTaylorCoeff (H3 ((w00, w01), w10)) (e (1, 1)))
            (Metric.sphere 0 ρ) :=
          h3d.continuousOn.comp hp10 fun w10 h10 => ⟨⟨hsB h00, hsB h01⟩, hsB h10⟩
        exact hcomp.congr fun w10 h10 => (h3eq ((w00, w01), w10) ⟨⟨hsB h00, hsB h01⟩, hsB h10⟩).symm
      exact (hker (e (1, 0))).mul hci
    · intro w00 h00
      have hci : ContinuousOn (fun w01 => circleIntegral (fun w10 =>
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w10 ^ (e (1, 0) + 1))⁻¹) *
            circleIntegral (fun w11 =>
              ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                H (ft13Vec4 w00 w01 w10 w11)) 0 ρ) 0 ρ) (Metric.sphere 0 ρ) := by
        have hp01 : ContinuousOn (fun w01 : ℂ => (w00, w01)) (Metric.sphere 0 ρ) :=
          continuousOn_const.prodMk continuousOn_id
        have hcomp : ContinuousOn (fun w01 => ampTaylorCoeff (H2 (w00, w01)) (e (1, 0)))
            (Metric.sphere 0 ρ) :=
          h2d.continuousOn.comp hp01 fun w01 h01 => ⟨hsB h00, hsB h01⟩
        refine hcomp.congr fun w01 h01 => ?_
        dsimp only
        rw [h2eq (w00, w01) ⟨hsB h00, hsB h01⟩]
        refine circleIntegral.integral_congr hρ.le fun w10 h10 => ?_
        congr 1
        dsimp only [H2]
        exact (h3eq ((w00, w01), w10) ⟨⟨hsB h00, hsB h01⟩, hsB h10⟩).symm
      exact (hker (e (0, 1))).mul hci
    · have hci : ContinuousOn (fun w00 => circleIntegral (fun w01 =>
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w01 ^ (e (0, 1) + 1))⁻¹) *
            circleIntegral (fun w10 =>
              ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w10 ^ (e (1, 0) + 1))⁻¹) *
                circleIntegral (fun w11 =>
                  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                    H (ft13Vec4 w00 w01 w10 w11)) 0 ρ) 0 ρ) 0 ρ) (Metric.sphere 0 ρ) := by
        have hcomp : ContinuousOn (fun w00 => ampTaylorCoeff (H1 w00) (e (0, 1)))
            (Metric.sphere 0 ρ) :=
          h1d.continuousOn.mono hsB
        refine hcomp.congr fun w00 h00 => ?_
        dsimp only
        rw [h1eq w00 (hsB h00)]
        refine circleIntegral.integral_congr hρ.le fun w01 h01 => ?_
        congr 1
        dsimp only [H1]
        rw [h2eq (w00, w01) ⟨hsB h00, hsB h01⟩]
        refine circleIntegral.integral_congr hρ.le fun w10 h10 => ?_
        congr 1
        dsimp only [H2]
        exact (h3eq ((w00, w01), w10) ⟨⟨hsB h00, hsB h01⟩, hsB h10⟩).symm
      exact (hker (e (0, 0))).mul hci
  obtain ⟨hF1, hF2, hF3, hF4⟩ := hstep hF
  obtain ⟨hG1, hG2, hG3, hG4⟩ := hstep hG
  unfold ft13CauchyCoeff4
  have hrew : ∀ w00 ∈ Metric.sphere (0 : ℂ) ρ,
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w00 ^ (e (0, 0) + 1))⁻¹) *
        circleIntegral (fun w01 =>
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w01 ^ (e (0, 1) + 1))⁻¹) *
            circleIntegral (fun w10 =>
              ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w10 ^ (e (1, 0) + 1))⁻¹) *
                circleIntegral (fun w11 =>
                  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                    (F (ft13Vec4 w00 w01 w10 w11) + c * G (ft13Vec4 w00 w01 w10 w11)))
                  0 ρ) 0 ρ) 0 ρ =
      (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w00 ^ (e (0, 0) + 1))⁻¹) *
        circleIntegral (fun w01 =>
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w01 ^ (e (0, 1) + 1))⁻¹) *
            circleIntegral (fun w10 =>
              ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w10 ^ (e (1, 0) + 1))⁻¹) *
                circleIntegral (fun w11 =>
                  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                    F (ft13Vec4 w00 w01 w10 w11)) 0 ρ) 0 ρ) 0 ρ) +
      c * (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w00 ^ (e (0, 0) + 1))⁻¹) *
        circleIntegral (fun w01 =>
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w01 ^ (e (0, 1) + 1))⁻¹) *
            circleIntegral (fun w10 =>
              ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w10 ^ (e (1, 0) + 1))⁻¹) *
                circleIntegral (fun w11 =>
                  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                    G (ft13Vec4 w00 w01 w10 w11)) 0 ρ) 0 ρ) 0 ρ) := by
    intro w00 h00
    have hinner3 : ∀ w01 ∈ Metric.sphere (0 : ℂ) ρ,
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w01 ^ (e (0, 1) + 1))⁻¹) *
          circleIntegral (fun w10 =>
            ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w10 ^ (e (1, 0) + 1))⁻¹) *
              circleIntegral (fun w11 =>
                ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                  (F (ft13Vec4 w00 w01 w10 w11) + c * G (ft13Vec4 w00 w01 w10 w11)))
                0 ρ) 0 ρ =
        (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w01 ^ (e (0, 1) + 1))⁻¹) *
          circleIntegral (fun w10 =>
            ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w10 ^ (e (1, 0) + 1))⁻¹) *
              circleIntegral (fun w11 =>
                ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                  F (ft13Vec4 w00 w01 w10 w11)) 0 ρ) 0 ρ) +
        c * (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w01 ^ (e (0, 1) + 1))⁻¹) *
          circleIntegral (fun w10 =>
            ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w10 ^ (e (1, 0) + 1))⁻¹) *
              circleIntegral (fun w11 =>
                ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                  G (ft13Vec4 w00 w01 w10 w11)) 0 ρ) 0 ρ) := by
      intro w01 h01
      have hinner2 : ∀ w10 ∈ Metric.sphere (0 : ℂ) ρ,
          ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w10 ^ (e (1, 0) + 1))⁻¹) *
            circleIntegral (fun w11 =>
              ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                (F (ft13Vec4 w00 w01 w10 w11) + c * G (ft13Vec4 w00 w01 w10 w11))) 0 ρ =
          (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w10 ^ (e (1, 0) + 1))⁻¹) *
            circleIntegral (fun w11 =>
              ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                F (ft13Vec4 w00 w01 w10 w11)) 0 ρ) +
          c * (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w10 ^ (e (1, 0) + 1))⁻¹) *
            circleIntegral (fun w11 =>
              ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                G (ft13Vec4 w00 w01 w10 w11)) 0 ρ) := by
        intro w10 h10
        have h11 : circleIntegral (fun w11 =>
              ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                (F (ft13Vec4 w00 w01 w10 w11) + c * G (ft13Vec4 w00 w01 w10 w11))) 0 ρ =
            circleIntegral (fun w11 =>
              ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                F (ft13Vec4 w00 w01 w10 w11)) 0 ρ +
            c * circleIntegral (fun w11 =>
              ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                G (ft13Vec4 w00 w01 w10 w11)) 0 ρ := by
          rw [show (fun w11 => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
              (F (ft13Vec4 w00 w01 w10 w11) + c * G (ft13Vec4 w00 w01 w10 w11))) =
              fun w11 => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                F (ft13Vec4 w00 w01 w10 w11) +
              c * (((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (w11 ^ (e (1, 1) + 1))⁻¹) *
                G (ft13Vec4 w00 w01 w10 w11)) from funext fun _ => by ring]
          exact circleIntegral_combine_cont hρ c (hF1 w00 w01 w10 h00 h01 h10)
            (hG1 w00 w01 w10 h00 h01 h10)
        rw [h11]
        ring
      rw [circleIntegral.integral_congr hρ.le hinner2,
        circleIntegral_combine_cont hρ c (hF2 w00 w01 h00 h01) (hG2 w00 w01 h00 h01)]
      ring
    rw [circleIntegral.integral_congr hρ.le hinner3,
      circleIntegral_combine_cont hρ c (hF3 w00 h00) (hG3 w00 h00)]
    ring
  rw [circleIntegral.integral_congr hρ.le hrew, circleIntegral_combine_cont hρ c hF4 hG4]

private theorem ft13_taylorPoly4_hom (m : ℕ) (F : (Index → ℂ) → ℂ) :
    ft13TaylorPoly4 m F ∈ d5Hom m :=
  (d5Hom m).sum_mem fun _ he =>
    isHomogeneous_monomial _ ((Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp he)


private theorem ft13_taylorPoly4_coeff (m : ℕ) (F : (Index → ℂ) → ℂ) (e : Index →₀ ℕ) :
    (ft13TaylorPoly4 m F).coeff e =
      if e.degree = m then ft13TaylorCoeff4 F e else 0 := by
  classical
  have hmem : e ∈ (Finsupp.finite_of_degree_eq (σ := Index) m).toFinset ↔ e.degree = m :=
    (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset
  simp [ft13TaylorPoly4, coeff_monomial, hmem]

private def finsuppOf4R (p : ℕ × ℕ × ℕ × ℕ) : Index →₀ ℕ :=
  Finsupp.single (1, 1) p.1 + Finsupp.single (1, 0) p.2.1 +
    Finsupp.single (0, 1) p.2.2.1 + Finsupp.single (0, 0) p.2.2.2


private theorem finsuppOf4R_apply (p : ℕ × ℕ × ℕ × ℕ) :
    finsuppOf4R p (1, 1) = p.1 ∧ finsuppOf4R p (1, 0) = p.2.1 ∧
      finsuppOf4R p (0, 1) = p.2.2.1 ∧ finsuppOf4R p (0, 0) = p.2.2.2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [finsuppOf4R]


private theorem finsuppOf4R_degree (p : ℕ × ℕ × ℕ × ℕ) :
    (finsuppOf4R p).degree = p.1 + p.2.1 + p.2.2.1 + p.2.2.2 := by
  obtain ⟨h11, h10, h01, h00⟩ := finsuppOf4R_apply p
  rw [degree_eq_sum4, h00, h01, h10, h11]
  ring


private theorem finsuppOf4R_right_inv (e : Index →₀ ℕ) :
    finsuppOf4R (e (1, 1), e (1, 0), e (0, 1), e (0, 0)) = e := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [finsuppOf4R]


private theorem finsuppOf4R_left_inv (p : ℕ × ℕ × ℕ × ℕ) :
    (finsuppOf4R p (1, 1), finsuppOf4R p (1, 0), finsuppOf4R p (0, 1), finsuppOf4R p (0, 0)) = p := by
  obtain ⟨h11, h10, h01, h00⟩ := finsuppOf4R_apply p
  rcases p with ⟨a, b, c, d⟩
  simp only [h11, h10, h01, h00]


private theorem hasSum_ampTaylorCoeff {f : ℂ → ℂ} {R : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun k : ℕ => ampTaylorCoeff f k * z ^ k) (f z) := by
  have hmem : z ∈ Metric.ball (0 : ℂ) R := by rwa [Metric.mem_ball, dist_zero_right]
  have hT := Complex.hasSum_taylorSeries_on_ball hf hmem
  refine hT.congr_fun fun k => ?_
  simp only [sub_zero, ampTaylorCoeff, smul_eq_mul]
  ring


private theorem summable_geom4 {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun p : ℕ × ℕ × ℕ × ℕ => q ^ (p.1 + p.2.1 + p.2.2.1 + p.2.2.2)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  refine summable_of_sum_le (fun _ => by positivity) (c := ((1 - q)⁻¹) ^ 4) fun s => ?_
  let N := (s.image (fun p => p.1)).sup id + (s.image (fun p => p.2.1)).sup id +
    (s.image (fun p => p.2.2.1)).sup id + (s.image (fun p => p.2.2.2)).sup id + 1
  have hsub : s ⊆ Finset.range N ×ˢ (Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)) := by
    intro p hp
    have h1 : p.1 < N := by
      have := Finset.le_sup (f := id) (Finset.mem_image_of_mem (fun r : ℕ × ℕ × ℕ × ℕ => r.1) hp)
      dsimp only [id] at this; omega
    have h2 : p.2.1 < N := by
      have := Finset.le_sup (f := id) (Finset.mem_image_of_mem (fun r : ℕ × ℕ × ℕ × ℕ => r.2.1) hp)
      dsimp only [id] at this; omega
    have h3 : p.2.2.1 < N := by
      have := Finset.le_sup (f := id) (Finset.mem_image_of_mem (fun r : ℕ × ℕ × ℕ × ℕ => r.2.2.1) hp)
      dsimp only [id] at this; omega
    have h4 : p.2.2.2 < N := by
      have := Finset.le_sup (f := id) (Finset.mem_image_of_mem (fun r : ℕ × ℕ × ℕ × ℕ => r.2.2.2) hp)
      dsimp only [id] at this; omega
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr h2,
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr h3, Finset.mem_range.mpr h4⟩⟩⟩
  have hgeom : ∑ k ∈ Finset.range N, q ^ k ≤ (1 - q)⁻¹ := by
    have hs := summable_geometric_of_lt_one hq0 hq1
    calc ∑ k ∈ Finset.range N, q ^ k ≤ ∑' k : ℕ, q ^ k :=
          hs.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
      _ = (1 - q)⁻¹ := tsum_geometric_of_lt_one hq0 hq1
  calc ∑ p ∈ s, q ^ (p.1 + p.2.1 + p.2.2.1 + p.2.2.2)
      ≤ ∑ p ∈ Finset.range N ×ˢ (Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)),
          q ^ (p.1 + p.2.1 + p.2.2.1 + p.2.2.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (∑ k ∈ Finset.range N, q ^ k) ^ 4 := by
        simp only [Finset.sum_product, pow_add, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ ≤ ((1 - q)⁻¹) ^ 4 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hgeom 4

set_option maxHeartbeats 600000 in
private theorem ft13_taylorPoly4_hasSum [FT13FlatNormalHyp T_6_jet_amp_coeff_circle] [FT13FlatNormalHyp T_holo_circle_integral_differentiable] {ρ ρ₁ M : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < ρ₁) (hM : 0 ≤ M)
    {F : (Index → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 ρ₁))
    (hFb : ∀ y : Index → ℂ, (∀ α, ‖y α‖ = ρ) → ‖F y‖ ≤ M)
    {y : Index → ℂ} (hy : ‖y‖ < ρ) :
    HasSum (fun m : ℕ => eval y (ft13TaylorPoly4 m F)) (F y) := by
  let q : ℝ := ‖y‖ / ρ
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg y) hρ.le
  have hq1 : q < 1 := (div_lt_one hρ).mpr hy
  let c : ℕ × ℕ × ℕ × ℕ → ℂ := fun p =>
    ft13TaylorCoeff4 F (finsuppOf4R p) *
      (y (1, 1) ^ p.1 * y (1, 0) ^ p.2.1 * y (0, 1) ^ p.2.2.1 * y (0, 0) ^ p.2.2.2)
  have hc_bd : ∀ p : ℕ × ℕ × ℕ × ℕ, ‖c p‖ ≤ M * q ^ (p.1 + p.2.1 + p.2.2.1 + p.2.2.2) := by
    intro p
    have hcf : ‖ft13TaylorCoeff4 F (finsuppOf4R p)‖ ≤ M * (ρ⁻¹) ^ (p.1 + p.2.1 + p.2.2.1 + p.2.2.2) := by
      rw [ft13_taylorCoeff4_eq_cauchyCoeff4 hρ hρ₁ hF, ← finsuppOf4R_degree p]
      exact ft13_cauchyCoeff4_norm_le hρ F (finsuppOf4R p) hFb
    have hy4 : ‖y (1, 1) ^ p.1 * y (1, 0) ^ p.2.1 * y (0, 1) ^ p.2.2.1 * y (0, 0) ^ p.2.2.2‖ ≤
        ‖y‖ ^ (p.1 + p.2.1 + p.2.2.1 + p.2.2.2) := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow,
        pow_add, pow_add, pow_add]
      exact mul_le_mul (mul_le_mul (mul_le_mul
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y (1, 1)) _)
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y (1, 0)) _) (by positivity) (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y (0, 1)) _) (by positivity) (by positivity))
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm y (0, 0)) _) (by positivity) (by positivity)
    rw [norm_mul]
    calc ‖ft13TaylorCoeff4 F (finsuppOf4R p)‖ *
            ‖y (1, 1) ^ p.1 * y (1, 0) ^ p.2.1 * y (0, 1) ^ p.2.2.1 * y (0, 0) ^ p.2.2.2‖
        ≤ (M * (ρ⁻¹) ^ (p.1 + p.2.1 + p.2.2.1 + p.2.2.2)) *
            ‖y‖ ^ (p.1 + p.2.1 + p.2.2.1 + p.2.2.2) :=
          mul_le_mul hcf hy4 (norm_nonneg _) (by positivity)
      _ = M * q ^ (p.1 + p.2.1 + p.2.2.1 + p.2.2.2) := by
          dsimp [q]
          rw [div_eq_mul_inv, mul_pow, mul_comm (‖y‖ ^ _) _]
          ring
  have hc_sum : Summable c :=
    Summable.of_norm_bounded ((summable_geom4 hq0 hq1).mul_left M) hc_bd
  have htsum_eq : ∑' p : ℕ × ℕ × ℕ × ℕ, c p = F y := by
    have hB : IsOpen (Metric.ball (0 : ℂ) ρ₁) := Metric.isOpen_ball
    have hy_lt : ∀ α : Index, ‖y α‖ < ρ₁ := fun α => (norm_le_pi_norm y α).trans_lt (hy.trans hρ₁)
    let F3 : (ℂ × ℂ) × ℂ → ℂ → ℂ := fun p z11 => F (ft13Vec4 p.1.1 p.1.2 p.2 z11)
    have hG3 : DifferentiableOn ℂ (fun p : ((ℂ × ℂ) × ℂ) × ℂ => F3 p.1 p.2)
        (((Metric.ball 0 ρ₁ ×ˢ Metric.ball 0 ρ₁) ×ˢ Metric.ball 0 ρ₁) ×ˢ Metric.ball 0 ρ₁) :=
      hF.comp ft13_vec4_differentiable.differentiableOn fun p hp => by
        rw [Metric.mem_ball, dist_zero_right]
        exact ft13_vec4_norm_lt (hρ.trans hρ₁)
          (by simpa [Metric.mem_ball, dist_zero_right] using hp.1.1.1)
          (by simpa [Metric.mem_ball, dist_zero_right] using hp.1.1.2)
          (by simpa [Metric.mem_ball, dist_zero_right] using hp.1.2)
          (by simpa [Metric.mem_ball, dist_zero_right] using hp.2)
    have hpair11 : DifferentiableOn ℂ (fun z11 : ℂ => (((y (0, 0), y (0, 1)), y (1, 0)), z11))
        (Metric.ball 0 ρ₁) :=
      (differentiableOn_const ((y (0, 0), y (0, 1)), y (1, 0))).prodMk differentiableOn_id
    have hdiff11 : DifferentiableOn ℂ
        (fun z11 => F (ft13Vec4 (y (0, 0)) (y (0, 1)) (y (1, 0)) z11)) (Metric.ball 0 ρ₁) :=
      hG3.comp hpair11 fun z hz => ⟨⟨⟨by simpa [Metric.mem_ball, dist_zero_right] using hy_lt (0, 0),
        by simpa [Metric.mem_ball, dist_zero_right] using hy_lt (0, 1)⟩,
        by simpa [Metric.mem_ball, dist_zero_right] using hy_lt (1, 0)⟩, hz⟩
    have hsum11 := (hasSum_ampTaylorCoeff hdiff11 (hy_lt (1, 1))).tsum_eq
    rw [ft13_vec4_eta] at hsum11
    rw [hc_sum.tsum_prod, ← hsum11]
    congr 1
    funext k11
    have hc1 : Summable (fun p : ℕ × ℕ × ℕ => c (k11, p)) :=
      hc_sum.comp_injective fun _ _ h => (Prod.mk.inj h).2
    rw [hc1.tsum_prod]
    have h3d := (ampTaylorCoeff_param_circle ((hB.prod hB).prod hB) hρ hρ₁ F3 hG3 k11).2
    let F2 : ℂ × ℂ → ℂ → ℂ := fun p z10 => ampTaylorCoeff (F3 (p, z10)) k11
    have hpair10 : DifferentiableOn ℂ (fun z10 : ℂ => ((y (0, 0), y (0, 1)), z10))
        (Metric.ball 0 ρ₁) :=
      (differentiableOn_const (y (0, 0), y (0, 1))).prodMk differentiableOn_id
    have hdiff10 : DifferentiableOn ℂ
        (fun z10 => ampTaylorCoeff (fun z11 => F (ft13Vec4 (y (0, 0)) (y (0, 1)) z10 z11)) k11)
        (Metric.ball 0 ρ₁) :=
      h3d.comp hpair10 fun z hz => ⟨⟨by simpa [Metric.mem_ball, dist_zero_right] using hy_lt (0, 0),
        by simpa [Metric.mem_ball, dist_zero_right] using hy_lt (0, 1)⟩, hz⟩
    have hsum10 := (hasSum_ampTaylorCoeff hdiff10 (hy_lt (1, 0))).tsum_eq
    rw [← hsum10, ← tsum_mul_right]
    congr 1
    funext k10
    have hc2 : Summable (fun p : ℕ × ℕ => c (k11, k10, p)) :=
      hc1.comp_injective fun _ _ h => (Prod.mk.inj h).2
    rw [hc2.tsum_prod]
    have h2d := (ampTaylorCoeff_param_circle (hB.prod hB) hρ hρ₁ F2 h3d k10).2
    let F1 : ℂ → ℂ → ℂ := fun z00 z01 => ampTaylorCoeff (F2 (z00, z01)) k10
    have hpair01 : DifferentiableOn ℂ (fun z01 : ℂ => (y (0, 0), z01)) (Metric.ball 0 ρ₁) :=
      (differentiableOn_const (y (0, 0))).prodMk differentiableOn_id
    have hdiff01 : DifferentiableOn ℂ
        (fun z01 => ampTaylorCoeff (fun z10 =>
          ampTaylorCoeff (fun z11 => F (ft13Vec4 (y (0, 0)) z01 z10 z11)) k11) k10)
        (Metric.ball 0 ρ₁) :=
      h2d.comp hpair01 fun z hz => ⟨by simpa [Metric.mem_ball, dist_zero_right] using hy_lt (0, 0), hz⟩
    have hsum01 := (hasSum_ampTaylorCoeff hdiff01 (hy_lt (0, 1))).tsum_eq
    rw [← hsum01, ← tsum_mul_right, ← tsum_mul_right]
    congr 1
    funext k01
    have h1d := (ampTaylorCoeff_param_circle hB hρ hρ₁ F1 h2d k01).2
    have hsum00 := (hasSum_ampTaylorCoeff h1d (hy_lt (0, 0))).tsum_eq
    rw [← hsum00, ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_right]
    congr 1
    funext k00
    dsimp only [c, ft13TaylorCoeff4]
    obtain ⟨h11, h10, h01, h00⟩ := finsuppOf4R_apply (k11, k10, k01, k00)
    rw [h11, h10, h01, h00]
    ring
  let T : ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun N =>
    (Finset.range N ×ˢ (Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N))).filter
      fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 < N
  have hT_sum : ∀ N : ℕ, ∑ m ∈ Finset.range N, eval y (ft13TaylorPoly4 m F) = ∑ p ∈ T N, c p := by
    intro N
    have hdeg_term : ∀ m ∈ Finset.range N, eval y (ft13TaylorPoly4 m F) =
        ∑ p ∈ (T N).filter (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = m), c p := by
      intro m hm
      have hmN : m < N := Finset.mem_range.mp hm
      unfold ft13TaylorPoly4
      rw [map_sum]
      refine Finset.sum_bij (fun e _ => (e (1, 1), e (1, 0), e (0, 1), e (0, 0))) ?_ ?_ ?_ ?_
      · intro e he
        have hd : e.degree = m :=
          (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mp he
        have hsum : e (1, 1) + e (1, 0) + e (0, 1) + e (0, 0) = m := by
          have := degree_eq_sum4 e; omega
        simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩, hsum⟩
      · intro e₁ _ e₂ _ heq
        have h1 := congrArg finsuppOf4R heq
        simpa only [finsuppOf4R_right_inv] using h1
      · intro p hp
        simp only [T, Finset.mem_filter] at hp
        refine ⟨finsuppOf4R p, ?_, finsuppOf4R_left_inv p⟩
        refine (Finsupp.finite_of_degree_eq (σ := Index) m).mem_toFinset.mpr ?_
        change (finsuppOf4R p).degree = m
        rw [finsuppOf4R_degree, hp.2]
      · intro e _
        rw [eval_monomial]
        have hprod : (e.prod fun i k => y i ^ k) =
            y (1, 1) ^ e (1, 1) * y (1, 0) ^ e (1, 0) * y (0, 1) ^ e (0, 1) * y (0, 0) ^ e (0, 0) := by
          rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type,
            Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
          ring
        dsimp only [c]
        rw [finsuppOf4R_right_inv, hprod]
    rw [Finset.sum_congr rfl hdeg_term]
    exact Finset.sum_fiberwise_of_maps_to
      (g := fun p : ℕ × ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2.1 + p.2.2.2)
      (t := Finset.range N) (fun p hp => by
        simp only [T, Finset.mem_filter] at hp
        exact Finset.mem_range.mpr hp.2) c
  have hT_tendsto : Tendsto T atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro s
    let N := (s.image (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2)).sup id + 1
    refine ⟨N, fun M hM p hp => ?_⟩
    have hsum_le : p.1 + p.2.1 + p.2.2.1 + p.2.2.2 < M := by
      have := Finset.le_sup (f := id)
        (Finset.mem_image_of_mem (fun r : ℕ × ℕ × ℕ × ℕ => r.1 + r.2.1 + r.2.2.1 + r.2.2.2) hp)
      dsimp only [id] at this
      omega
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, hsum_le⟩
  have htend : Tendsto (fun N => ∑ m ∈ Finset.range N, eval y (ft13TaylorPoly4 m F))
      atTop (𝓝 (F y)) := by
    have h1 := hc_sum.hasSum.comp hT_tendsto
    rw [htsum_eq] at h1
    exact h1.congr fun N => (hT_sum N).symm
  have hnorm_sum : Summable (fun m : ℕ => ‖eval y (ft13TaylorPoly4 m F)‖) := by
    have hbd_m : ∀ m : ℕ, ‖eval y (ft13TaylorPoly4 m F)‖ ≤
        ∑ p ∈ (T (m + 1)).filter (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = m), ‖c p‖ := by
      intro m
      have heq_m : eval y (ft13TaylorPoly4 m F) =
          ∑ p ∈ (T (m + 1)).filter (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = m), c p := by
        have := hT_sum (m + 1)
        have hprev := hT_sum m
        rw [Finset.sum_range_succ, hprev] at this
        have hsub : T m ⊆ T (m + 1) := by
          intro p hp
          simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
          exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
        have hsdiff : T (m + 1) \ T m =
            (T (m + 1)).filter (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = m) := by
          ext p
          simp only [T, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          omega
        have hsplit := Finset.sum_sdiff hsub (f := c)
        rw [hsdiff] at hsplit
        linear_combination this - hsplit
      rw [heq_m]
      exact norm_sum_le _ _
    refine summable_of_sum_le (fun _ => norm_nonneg _) (c := ∑' p, ‖c p‖) fun s => ?_
    let N := s.sup id + 1
    have hs_sub : s ⊆ Finset.range N := fun m hm => by
      have := Finset.le_sup (f := id) hm
      dsimp only [id] at this
      exact Finset.mem_range.mpr (by omega)
    have hsum_norm_eq : ∀ m ∈ Finset.range N,
        ∑ p ∈ (T (m + 1)).filter (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = m), ‖c p‖ =
        ∑ p ∈ (T N).filter (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = m), ‖c p‖ := by
      intro m hm
      have hmN : m < N := Finset.mem_range.mp hm
      congr 1
      ext p
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    calc ∑ m ∈ s, ‖eval y (ft13TaylorPoly4 m F)‖
        ≤ ∑ m ∈ Finset.range N, ‖eval y (ft13TaylorPoly4 m F)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ => norm_nonneg _
      _ ≤ ∑ m ∈ Finset.range N,
            ∑ p ∈ (T (m + 1)).filter (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = m), ‖c p‖ :=
          Finset.sum_le_sum fun m _ => hbd_m m
      _ = ∑ m ∈ Finset.range N,
            ∑ p ∈ (T N).filter (fun p => p.1 + p.2.1 + p.2.2.1 + p.2.2.2 = m), ‖c p‖ :=
          Finset.sum_congr rfl hsum_norm_eq
      _ = ∑ p ∈ T N, ‖c p‖ :=
          Finset.sum_fiberwise_of_maps_to
            (g := fun p : ℕ × ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2.1 + p.2.2.2)
            (t := Finset.range N) (fun p hp => by
              simp only [T, Finset.mem_filter] at hp
              exact Finset.mem_range.mpr hp.2) (fun p => ‖c p‖)
      _ ≤ ∑' p, ‖c p‖ := hc_sum.norm.sum_le_tsum (T N) fun _ _ => norm_nonneg _
  have hsum_m : Summable (fun m : ℕ => eval y (ft13TaylorPoly4 m F)) :=
    Summable.of_norm hnorm_sum
  have heq_lim : ∑' m : ℕ, eval y (ft13TaylorPoly4 m F) = F y :=
    tendsto_nhds_unique hsum_m.hasSum.tendsto_sum_nat htend
  rw [← heq_lim]
  exact hsum_m.hasSum


private theorem hasSum_pow_bound_step {R r C : ℝ} {a : ℕ → ℂ} {k : ℕ}
    (hr : 0 < r) (hrR : r < R)
    (h : ∀ t : ℂ, ‖t‖ < R → HasSum (fun n : ℕ => a n * t ^ n) 0)
    (ih : ∀ m < k, a m = 0)
    (hC_bd : ∀ n : ℕ, ‖a n * (r : ℂ) ^ n‖ ≤ C)
    {s : ℝ} (hs : 0 < s) (hsr2 : s < r / 2) :
    ‖a k‖ ≤ 2 * C * (r⁻¹) ^ k * (s / r) := by
  have hsR : ‖(s : ℂ)‖ < R := by rw [Complex.norm_of_nonneg hs.le]; linarith
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have h1 := h (s : ℂ) hsR
  have hpref : ∑ j ∈ Finset.range k, a j * (s : ℂ) ^ j = 0 :=
    Finset.sum_eq_zero fun j hj => by rw [ih j (Finset.mem_range.mp hj), zero_mul]
  have h2 : HasSum (fun j : ℕ => a (j + k) * (s : ℂ) ^ (j + k)) 0 := by
    simpa [hpref] using (hasSum_nat_add_iff' k).mpr h1
  have h3 : HasSum (fun j : ℕ => a (j + k) * (s : ℂ) ^ j) 0 := by
    have hmul := h2.mul_left ((s : ℂ) ^ k)⁻¹
    rw [mul_zero] at hmul
    refine hmul.congr_fun fun j => ?_
    have hsk : (s : ℂ) ^ k ≠ 0 := pow_ne_zero k hs0
    rw [pow_add]
    field_simp [hsk]
  have h4 : HasSum (fun j : ℕ => a (j + 1 + k) * (s : ℂ) ^ (j + 1)) (-a k) := by
    have h' := (hasSum_nat_add_iff' 1).mpr h3
    simpa [Finset.sum_range_one, add_assoc] using h'
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC_bd 0)
  have htail_bd : ∀ j : ℕ, ‖a (j + 1 + k) * (s : ℂ) ^ (j + 1)‖ ≤
      C * (r⁻¹) ^ k * (s / r) * ((1 / 2 : ℝ) ^ j) := by
    intro j
    have hsr_le : s / r ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hr (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hpow_sr : (s / r) ^ j ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_left₀ (by positivity) hsr_le j
    have hrew : ‖a (j + 1 + k) * (s : ℂ) ^ (j + 1)‖ =
        ‖a (j + 1 + k) * (r : ℂ) ^ (j + 1 + k)‖ * (r⁻¹) ^ k * (s / r) * (s / r) ^ j := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_of_nonneg hs.le,
        Complex.norm_of_nonneg hr.le, pow_add r (j + 1) k, pow_succ s j,
        div_eq_mul_inv, mul_pow]
      have hrk : r ^ k * (r⁻¹) ^ k = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
      have hrj : r ^ j * (r⁻¹) ^ j = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
      have hr1 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
      calc ‖a (j + 1 + k)‖ * (s ^ j * s)
          = ‖a (j + 1 + k)‖ * (s ^ j * s) * (r ^ k * (r⁻¹) ^ k) * (r ^ j * (r⁻¹) ^ j) * (r * r⁻¹) := by
            rw [hrk, hrj, hr1, mul_one, mul_one, mul_one]
        _ = ‖a (j + 1 + k)‖ * (r ^ (j + 1) * r ^ k) * (r⁻¹) ^ k * (s * r⁻¹) * (s ^ j * (r⁻¹) ^ j) := by
            rw [pow_succ r j]; ring
    rw [hrew]
    have h1' : ‖a (j + 1 + k) * (r : ℂ) ^ (j + 1 + k)‖ ≤ C := hC_bd (j + 1 + k)
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1' (by positivity))
        (by positivity))
      hpow_sr (by positivity) (by positivity)
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h4_norm_sum : Summable (fun j : ℕ => ‖a (j + 1 + k) * (s : ℂ) ^ (j + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail_bd (hgeom.mul_left _)
  have htsum_geom : (∑' j : ℕ, (1 / 2 : ℝ) ^ j) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have htsum_rhs : (∑' j : ℕ, C * (r⁻¹) ^ k * (s / r) * ((1 / 2 : ℝ) ^ j)) =
      2 * C * (r⁻¹) ^ k * (s / r) := by
    rw [tsum_mul_left, htsum_geom]
    ring
  calc ‖a k‖ = ‖-a k‖ := (norm_neg (a k)).symm
    _ = ‖∑' j : ℕ, a (j + 1 + k) * (s : ℂ) ^ (j + 1)‖ := by rw [h4.tsum_eq]
    _ ≤ ∑' j : ℕ, ‖a (j + 1 + k) * (s : ℂ) ^ (j + 1)‖ :=
        norm_tsum_le_tsum_norm h4_norm_sum
    _ ≤ ∑' j : ℕ, C * (r⁻¹) ^ k * (s / r) * ((1 / 2 : ℝ) ^ j) :=
        h4_norm_sum.tsum_le_tsum htail_bd (hgeom.mul_left _)
    _ = 2 * C * (r⁻¹) ^ k * (s / r) := htsum_rhs


private theorem hasSum_pow_eq_zero {R : ℝ} (hR : 0 < R) {a : ℕ → ℂ}
    (h : ∀ t : ℂ, ‖t‖ < R → HasSum (fun k : ℕ => a k * t ^ k) 0) :
    ∀ k : ℕ, a k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let r : ℝ := R / 2
    have hr : 0 < r := half_pos hR
    have hrR : r < R := half_lt_self hR
    have hsum_r : Summable (fun n : ℕ => a n * (r : ℂ) ^ n) :=
      (h (r : ℂ) (by rw [Complex.norm_of_nonneg hr.le]; exact hrR)).summable
    have htend0 : Tendsto (fun n : ℕ => ‖a n * (r : ℂ) ^ n‖) atTop (𝓝 0) :=
      hsum_r.tendsto_atTop_zero.norm.trans (by simp)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend0) 1 zero_lt_one
    let C : ℝ := max 1 (∑ j ∈ Finset.range N, ‖a j * (r : ℂ) ^ j‖)
    have hC_bd : ∀ n : ℕ, ‖a n * (r : ℂ) ^ n‖ ≤ C := by
      intro n
      by_cases hn : n < N
      · exact (Finset.single_le_sum (f := fun j => ‖a j * (r : ℂ) ^ j‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
      · have hle : N ≤ n := Nat.le_of_not_lt hn
        have hlt := hN n hle
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
        exact hlt.le.trans (le_max_left _ _)
    by_contra hne
    have hpos : 0 < ‖a k‖ := norm_pos_iff.mpr hne
    have hC0 : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
    let s : ℝ := min (r / 4) (‖a k‖ * r / (4 * (C + 1) * (r⁻¹) ^ k))
    have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
    have hs_lt : s < r / 2 := (min_le_left _ _).trans_lt (by linarith)
    have hs_le2 : s ≤ ‖a k‖ * r / (4 * (C + 1) * (r⁻¹) ^ k) := min_le_right _ _
    have hbd := hasSum_pow_bound_step hr hrR h ih hC_bd hs_pos hs_lt
    have hcancel : 2 * (C + 1) * (r⁻¹) ^ k * (s / r) ≤ ‖a k‖ / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hs_le2
        (show 0 ≤ 2 * (C + 1) * (r⁻¹) ^ k / r by positivity)
      have hden : 4 * (C + 1) * (r⁻¹) ^ k ≠ 0 := by positivity
      have hrew1 : 2 * (C + 1) * (r⁻¹) ^ k / r * s = 2 * (C + 1) * (r⁻¹) ^ k * (s / r) := by ring
      have hrew2 : 2 * (C + 1) * (r⁻¹) ^ k / r * (‖a k‖ * r / (4 * (C + 1) * (r⁻¹) ^ k)) =
          ‖a k‖ / 2 := by
        field_simp [hr.ne', hden]
        ring
      linarith
    have hlt_c : 2 * C * (r⁻¹) ^ k * (s / r) ≤ 2 * (C + 1) * (r⁻¹) ^ k * (s / r) := by
      gcongr; linarith
    linarith


private theorem eval_hom_smul {m : ℕ} {p : D5Poly} (hp : p ∈ d5Hom m) (t : ℂ) (y : Index → ℂ) :
    eval (t • y) p = t ^ m * eval y p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hd : e.degree = m := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.mp he (hp.coeff_eq_zero hne)
  have hprod : ∏ i : Index, (t * y i) ^ e i = t ^ m * ∏ i : Index, y i ^ e i := by
    calc ∏ i : Index, (t * y i) ^ e i
        = ∏ i : Index, (t ^ e i * y i ^ e i) := Finset.prod_congr rfl fun i _ => mul_pow _ _ _
      _ = (∏ i : Index, t ^ e i) * ∏ i : Index, y i ^ e i := Finset.prod_mul_distrib
      _ = t ^ (∑ i : Index, e i) * ∏ i : Index, y i ^ e i := by rw [Finset.prod_pow_eq_pow_sum]
      _ = t ^ m * ∏ i : Index, y i ^ e i := by
          rw [← Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)]; exact congrArg (fun k => t ^ k * _) hd
  change p.coeff e * ∏ i : Index, (t * y i) ^ e i = t ^ m * (p.coeff e * ∏ i : Index, y i ^ e i)
  rw [hprod]
  ring

private theorem ft13_taylorPoly4_eval_eq_ampTaylorCoeff [FT13FlatNormalHyp T_6_jet_amp_coeff_circle] [FT13FlatNormalHyp T_holo_circle_integral_differentiable] {ρ ρ₁ M : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < ρ₁)
    (hM : 0 ≤ M) {F : (Index → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 ρ₁))
    (hFb : ∀ y : Index → ℂ, (∀ α, ‖y α‖ = ρ) → ‖F y‖ ≤ M)
    {y : Index → ℂ} (hy : ‖y‖ < ρ) (m : ℕ) :
    eval y (ft13TaylorPoly4 m F) = ampTaylorCoeff (fun t => F (t • y)) m := by
  have hdiff_t : DifferentiableOn ℂ (fun t : ℂ => F (t • y)) (Metric.ball 0 1) := by
    refine hF.comp (differentiable_id.smul_const y).differentiableOn fun t ht => ?_
    rw [Metric.mem_ball, dist_zero_right] at ht ⊢
    rw [norm_smul]
    calc ‖t‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
      _ = ‖y‖ := one_mul _
      _ < ρ₁ := hy.trans hρ₁
  have hzero : ∀ t : ℂ, ‖t‖ < 1 →
      HasSum (fun k : ℕ => (eval y (ft13TaylorPoly4 k F) -
        ampTaylorCoeff (fun s => F (s • y)) k) * t ^ k) 0 := by
    intro t ht
    have hty : ‖t • y‖ < ρ := by
      rw [norm_smul]
      calc ‖t‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
        _ = ‖y‖ := one_mul _
        _ < ρ := hy
    have h1 := ft13_taylorPoly4_hasSum hρ hρ₁ hM hF hFb hty
    have h1' : HasSum (fun k : ℕ => eval y (ft13TaylorPoly4 k F) * t ^ k) (F (t • y)) :=
      h1.congr_fun fun k => by rw [eval_hom_smul (ft13_taylorPoly4_hom k F), mul_comm]
    have h2 := hasSum_ampTaylorCoeff hdiff_t ht
    have hsub := h1'.sub h2
    rw [sub_self] at hsub
    exact hsub.congr_fun fun k => by ring
  exact sub_eq_zero.mp (hasSum_pow_eq_zero zero_lt_one hzero m)


private theorem ampTaylorCoeff_finset_poly (s : Finset ℕ) (c : ℕ → ℂ) (k : ℕ) :
    ampTaylorCoeff (fun z : ℂ => ∑ j ∈ s, c j * z ^ j) k = if k ∈ s then c k else 0 := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => ∑ j ∈ s, c j * z ^ j) (Metric.ball 0 1) :=
    (Differentiable.fun_sum fun j _ => (differentiable_const (c j)).mul (differentiable_id.pow j)).differentiableOn
  have hzero : ∀ t : ℂ, ‖t‖ < 1 →
      HasSum (fun n : ℕ => (ampTaylorCoeff (fun z : ℂ => ∑ j ∈ s, c j * z ^ j) n -
        (if n ∈ s then c n else 0)) * t ^ n) 0 := by
    intro t ht
    have h1 := hasSum_ampTaylorCoeff hdiff ht
    have h2 : HasSum (fun n : ℕ => (if n ∈ s then c n else 0) * t ^ n)
        (∑ j ∈ s, c j * t ^ j) := by
      have hfin : HasSum (fun n : ℕ => (if n ∈ s then c n else 0) * t ^ n)
          (∑ j ∈ s, (if j ∈ s then c j else 0) * t ^ j) :=
        hasSum_sum_of_ne_finset_zero fun n hn => by simp [hn]
      have hsum_eq : (∑ j ∈ s, (if j ∈ s then c j else 0) * t ^ j) = ∑ j ∈ s, c j * t ^ j :=
        Finset.sum_congr rfl fun j hj => by simp [hj]
      simpa only [hsum_eq] using hfin
    have hsub := h1.sub h2
    rw [sub_self] at hsub
    exact hsub.congr_fun fun n => by ring
  exact sub_eq_zero.mp (hasSum_pow_eq_zero zero_lt_one hzero k)


private theorem eval_poly_differentiable (p : D5Poly) :
    Differentiable ℂ (fun y : Index → ℂ => eval y p) := by
  have heq : (fun y : Index → ℂ => eval y p) =
      fun y => ∑ e ∈ p.support, p.coeff e *
        (y (0, 0) ^ e (0, 0) * y (0, 1) ^ e (0, 1) * y (1, 0) ^ e (1, 0) * y (1, 1) ^ e (1, 1)) := by
    funext y
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    ring
  rw [heq]
  exact Differentiable.fun_sum fun e _ => (differentiable_const _).mul
    (((((differentiable_apply (0, 0)).pow (e (0, 0))).mul
      ((differentiable_apply (0, 1)).pow (e (0, 1)))).mul
      ((differentiable_apply (1, 0)).pow (e (1, 0)))).mul
      ((differentiable_apply (1, 1)).pow (e (1, 1))))

private theorem ft13_taylorCoeff4_eval_poly (p : D5Poly) (e : Index →₀ ℕ) :
    ft13TaylorCoeff4 (fun y => eval y p) e = p.coeff e := by
  classical
  let S := p.support
  let M := S.sup (fun d => d.degree) + 1
  have hstep : ∀ z00 z01 z10 z11 : ℂ, eval (ft13Vec4 z00 z01 z10 z11) p =
      ∑ k00 ∈ Finset.range M,
        (∑ k01 ∈ Finset.range M,
          (∑ k10 ∈ Finset.range M,
            (∑ k11 ∈ Finset.range M,
              p.coeff (finsuppOf4R (k11, k10, k01, k00)) * z11 ^ k11) * z10 ^ k10) * z01 ^ k01) *
          z00 ^ k00 := by
    intro z00 z01 z10 z11
    rw [MvPolynomial.eval_eq']
    have hterm : ∀ d : Index →₀ ℕ,
        p.coeff d * ∏ i : Index, ft13Vec4 z00 z01 z10 z11 i ^ d i =
        p.coeff d * z11 ^ d (1, 1) * z10 ^ d (1, 0) * z01 ^ d (0, 1) * z00 ^ d (0, 0) := by
      intro d
      rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
      dsimp [ft13Vec4]
      ring
    simp_rw [hterm]
    simp only [Finset.sum_mul]
    rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
    let φ : (Index →₀ ℕ) → ((ℕ × ℕ) × ℕ) × ℕ := fun d => (((d (0, 0), d (0, 1)), d (1, 0)), d (1, 1))
    have hφ_inj : Function.Injective φ := by
      intro d₁ d₂ heq
      have h := congrArg (fun q : ((ℕ × ℕ) × ℕ) × ℕ => finsuppOf4R (q.2, q.1.2, q.1.1.2, q.1.1.1)) heq
      simpa only [φ, finsuppOf4R_right_inv] using h
    have hsub : S.image φ ⊆
        (((Finset.range M ×ˢ Finset.range M) ×ˢ Finset.range M) ×ˢ Finset.range M) := by
      intro q hq
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
      have hdeg : d.degree < M := by
        have := Finset.le_sup (f := fun d : Index →₀ ℕ => d.degree) hd
        omega
      have hle : ∀ α : Index, d α < M := fun α => by
        have hsum : d.degree = ∑ β : Index, d β :=
          Finsupp.sum_fintype d (fun _ k => k) (fun _ => rfl)
        have h1 : d α ≤ d.degree := by
          rw [hsum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)
        omega
      simp only [φ, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨⟨hle (0, 0), hle (0, 1)⟩, hle (1, 0)⟩, hle (1, 1)⟩
    symm
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun _ _ _ _ h => hφ_inj h)]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [φ]
      rw [finsuppOf4R_right_inv]
    · intro q _ hq_not
      have hnot : finsuppOf4R (q.2, q.1.2, q.1.1.2, q.1.1.1) ∉ S := by
        intro hmem
        apply hq_not
        refine Finset.mem_image.mpr ⟨finsuppOf4R (q.2, q.1.2, q.1.1.2, q.1.1.1), hmem, ?_⟩
        obtain ⟨h11, h10, h01, h00⟩ := finsuppOf4R_apply (q.2, q.1.2, q.1.1.2, q.1.1.1)
        rcases q with ⟨⟨⟨a, b⟩, c⟩, d⟩
        simp only [φ, h11, h10, h01, h00]
      have hc0 : p.coeff (finsuppOf4R (q.2, q.1.2, q.1.1.2, q.1.1.1)) = 0 := by
        by_contra hne
        exact hnot (MvPolynomial.mem_support_iff.mpr hne)
      simp [hc0]
  have h11 : ∀ z00 z01 z10 : ℂ,
      ampTaylorCoeff (fun z11 => eval (ft13Vec4 z00 z01 z10 z11) p) (e (1, 1)) =
      ∑ k00 ∈ Finset.range M,
        (∑ k01 ∈ Finset.range M,
          (∑ k10 ∈ Finset.range M,
            (if e (1, 1) ∈ Finset.range M then p.coeff (finsuppOf4R (e (1, 1), k10, k01, k00)) else 0) *
              z10 ^ k10) * z01 ^ k01) * z00 ^ k00 := by
    intro z00 z01 z10
    have hfun : (fun z11 : ℂ => eval (ft13Vec4 z00 z01 z10 z11) p) =
        fun z11 => ∑ k11 ∈ Finset.range M,
          (∑ k00 ∈ Finset.range M, (∑ k01 ∈ Finset.range M, (∑ k10 ∈ Finset.range M,
            p.coeff (finsuppOf4R (k11, k10, k01, k00)) * z10 ^ k10) * z01 ^ k01) * z00 ^ k00) *
            z11 ^ k11 := by
      funext z11
      rw [hstep z00 z01 z10 z11]
      have hs1 : ∀ k00 k01 : ℕ,
          ∑ k10 ∈ Finset.range M,
            (∑ k11 ∈ Finset.range M, p.coeff (finsuppOf4R (k11, k10, k01, k00)) * z11 ^ k11) * z10 ^ k10 =
          ∑ k11 ∈ Finset.range M,
            (∑ k10 ∈ Finset.range M, p.coeff (finsuppOf4R (k11, k10, k01, k00)) * z10 ^ k10) * z11 ^ k11 := by
        intro k00 k01
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k11 _ => Finset.sum_congr rfl fun k10 _ => by ring
      have hs2 : ∀ k00 : ℕ,
          ∑ k01 ∈ Finset.range M,
            (∑ k11 ∈ Finset.range M,
              (∑ k10 ∈ Finset.range M, p.coeff (finsuppOf4R (k11, k10, k01, k00)) * z10 ^ k10) * z11 ^ k11) *
              z01 ^ k01 =
          ∑ k11 ∈ Finset.range M,
            (∑ k01 ∈ Finset.range M,
              (∑ k10 ∈ Finset.range M, p.coeff (finsuppOf4R (k11, k10, k01, k00)) * z10 ^ k10) * z01 ^ k01) *
              z11 ^ k11 := by
        intro k00
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k11 _ => Finset.sum_congr rfl fun k01 _ =>
          Finset.sum_congr rfl fun k10 _ => by ring
      simp_rw [hs1, hs2, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k11 _ => Finset.sum_congr rfl fun k00 _ =>
        Finset.sum_congr rfl fun k01 _ => Finset.sum_congr rfl fun k10 _ => by ring
    rw [hfun, ampTaylorCoeff_finset_poly]
    by_cases hmem : e (1, 1) ∈ Finset.range M
    · simp [hmem]
    · simp [hmem]
  have h10 : ∀ z00 z01 : ℂ,
      ampTaylorCoeff (fun z10 =>
        ampTaylorCoeff (fun z11 => eval (ft13Vec4 z00 z01 z10 z11) p) (e (1, 1))) (e (1, 0)) =
      ∑ k00 ∈ Finset.range M,
        (∑ k01 ∈ Finset.range M,
          (if e (1, 0) ∈ Finset.range M ∧ e (1, 1) ∈ Finset.range M then
            p.coeff (finsuppOf4R (e (1, 1), e (1, 0), k01, k00)) else 0) * z01 ^ k01) * z00 ^ k00 := by
    intro z00 z01
    have hfun : (fun z10 : ℂ =>
        ampTaylorCoeff (fun z11 => eval (ft13Vec4 z00 z01 z10 z11) p) (e (1, 1))) =
        fun z10 => ∑ k10 ∈ Finset.range M,
          (∑ k00 ∈ Finset.range M, (∑ k01 ∈ Finset.range M,
            (if e (1, 1) ∈ Finset.range M then p.coeff (finsuppOf4R (e (1, 1), k10, k01, k00)) else 0) *
              z01 ^ k01) * z00 ^ k00) * z10 ^ k10 := by
      funext z10
      rw [h11 z00 z01 z10]
      have hs : ∀ k00 : ℕ,
          ∑ k01 ∈ Finset.range M,
            (∑ k10 ∈ Finset.range M,
              (if e (1, 1) ∈ Finset.range M then p.coeff (finsuppOf4R (e (1, 1), k10, k01, k00)) else 0) *
                z10 ^ k10) * z01 ^ k01 =
          ∑ k10 ∈ Finset.range M,
            (∑ k01 ∈ Finset.range M,
              (if e (1, 1) ∈ Finset.range M then p.coeff (finsuppOf4R (e (1, 1), k10, k01, k00)) else 0) *
                z01 ^ k01) * z10 ^ k10 := by
        intro k00
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k10 _ => Finset.sum_congr rfl fun k01 _ => by ring
      simp_rw [hs, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k10 _ => Finset.sum_congr rfl fun k00 _ =>
        Finset.sum_congr rfl fun k01 _ => by ring
    rw [hfun, ampTaylorCoeff_finset_poly]
    by_cases h10m : e (1, 0) ∈ Finset.range M <;> by_cases h11m : e (1, 1) ∈ Finset.range M <;>
      simp [h10m, h11m]
  have h01 : ∀ z00 : ℂ,
      ampTaylorCoeff (fun z01 => ampTaylorCoeff (fun z10 =>
        ampTaylorCoeff (fun z11 => eval (ft13Vec4 z00 z01 z10 z11) p) (e (1, 1))) (e (1, 0))) (e (0, 1)) =
      ∑ k00 ∈ Finset.range M,
        (if e (0, 1) ∈ Finset.range M ∧ e (1, 0) ∈ Finset.range M ∧ e (1, 1) ∈ Finset.range M then
          p.coeff (finsuppOf4R (e (1, 1), e (1, 0), e (0, 1), k00)) else 0) * z00 ^ k00 := by
    intro z00
    have hfun : (fun z01 : ℂ => ampTaylorCoeff (fun z10 =>
        ampTaylorCoeff (fun z11 => eval (ft13Vec4 z00 z01 z10 z11) p) (e (1, 1))) (e (1, 0))) =
        fun z01 => ∑ k01 ∈ Finset.range M,
          (∑ k00 ∈ Finset.range M,
            (if e (1, 0) ∈ Finset.range M ∧ e (1, 1) ∈ Finset.range M then
              p.coeff (finsuppOf4R (e (1, 1), e (1, 0), k01, k00)) else 0) * z00 ^ k00) * z01 ^ k01 := by
      funext z01
      rw [h10 z00 z01]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k01 _ => Finset.sum_congr rfl fun k00 _ => by ring
    rw [hfun, ampTaylorCoeff_finset_poly]
    by_cases h01m : e (0, 1) ∈ Finset.range M <;>
      by_cases h10m : e (1, 0) ∈ Finset.range M <;>
      by_cases h11m : e (1, 1) ∈ Finset.range M <;>
      simp [h01m, h10m, h11m]
  unfold ft13TaylorCoeff4
  have hfun00 : (fun z00 : ℂ => ampTaylorCoeff (fun z01 => ampTaylorCoeff (fun z10 =>
      ampTaylorCoeff (fun z11 => eval (ft13Vec4 z00 z01 z10 z11) p) (e (1, 1))) (e (1, 0))) (e (0, 1))) =
      fun z00 => ∑ k00 ∈ Finset.range M,
        (if e (0, 1) ∈ Finset.range M ∧ e (1, 0) ∈ Finset.range M ∧ e (1, 1) ∈ Finset.range M then
          p.coeff (finsuppOf4R (e (1, 1), e (1, 0), e (0, 1), k00)) else 0) * z00 ^ k00 :=
    funext h01
  rw [hfun00, ampTaylorCoeff_finset_poly]
  by_cases he : e ∈ S
  · have hdeg : e.degree < M := by
      have := Finset.le_sup (f := fun d : Index →₀ ℕ => d.degree) he
      omega
    have hle : ∀ α : Index, e α < M := fun α => by
      have hsum : e.degree = ∑ β : Index, e β :=
        Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)
      have h1 : e α ≤ e.degree := by
        rw [hsum]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ α)
      omega
    simp only [Finset.mem_range, hle, and_self, ↓reduceIte, finsuppOf4R_right_inv]
  · have h0 : p.coeff e = 0 := by
      by_contra hne
      exact he (MvPolynomial.mem_support_iff.mpr hne)
    split_ifs <;> simp [finsuppOf4R_right_inv, h0]

private theorem ft13_eval_zero_of_ball [FT13FlatNormalHyp T_6_jet_amp_coeff_circle] [FT13FlatNormalHyp T_holo_circle_integral_differentiable] {r : ℝ} (hr : 0 < r) {p : D5Poly}
    (hp : ∀ y : Index → ℂ, ‖y‖ < r → eval y p = 0) : p = 0 := by
  ext e
  rw [← ft13_taylorCoeff4_eval_poly p e, AddMonoidAlgebra.coeff_zero]
  have hdiff : DifferentiableOn ℂ (fun y => eval y p) (Metric.ball 0 r) :=
    (eval_poly_differentiable p).differentiableOn
  rw [ft13_taylorCoeff4_eq_cauchyCoeff4 (half_pos hr) (half_lt_self hr) hdiff]
  have hbd : ∀ y : Index → ℂ, (∀ α, ‖y α‖ = r / 2) → ‖eval y p‖ ≤ 0 := by
    intro y hy
    have hyn : ‖y‖ < r := by
      refine (pi_norm_lt_iff hr).mpr fun α => ?_
      rw [hy α]
      exact half_lt_self hr
    rw [hp y hyn, norm_zero]
  have hle := ft13_cauchyCoeff4_norm_le (half_pos hr) (fun y => eval y p) e hbd
  rw [zero_mul] at hle
  exact norm_le_zero_iff.mp hle

private theorem ft13_taylorPoly4_ray [FT13FlatNormalHyp T_5_trial_ray_derivative] [FT13FlatNormalHyp T_6_jet_amp_coeff_circle] [FT13FlatNormalHyp T_holo_circle_integral_differentiable] {ρ ρ₁ M : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < ρ₁) (hM : 0 ≤ M)
    (k : Index → ℂ) {F : (Index → ℂ) → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 ρ₁))
    (hFb : ∀ y : Index → ℂ, (∀ α, ‖y α‖ = ρ) → ‖F y‖ ≤ M)
    (hray : ∀ y : Index → ℂ, ∀ t : ℂ, ‖y‖ < ρ₁ → ‖y + t • k‖ < ρ₁ → F (y + t • k) = F y)
    (m : ℕ) : wRayD k (ft13TaylorPoly4 m F) = 0 := by
  let r₀ : ℝ := ρ / (2 * (1 + ‖k‖))
  have hr₀ : 0 < r₀ := by positivity
  have hr₀_lt : r₀ < ρ := by
    dsimp [r₀]
    rw [div_lt_iff₀ (by positivity : 0 < 2 * (1 + ‖k‖))]
    nlinarith [norm_nonneg k]
  refine ft13_eval_zero_of_ball hr₀ fun y hy => ?_
  have hconst : ∀ s : ℂ, ‖s‖ < r₀ →
      eval (wHitPoint y k s) (ft13TaylorPoly4 m F) = eval y (ft13TaylorPoly4 m F) := by
    intro s hs
    have hys : ‖y + s • k‖ < ρ := by
      have h1 : ‖y‖ + ‖s‖ * ‖k‖ < r₀ * (1 + ‖k‖) := by
        by_cases hk : ‖k‖ = 0
        · rw [hk, mul_zero, add_zero, add_zero, mul_one]; exact hy
        · have hkpos : 0 < ‖k‖ := lt_of_le_of_ne (norm_nonneg k) (Ne.symm hk)
          have hmul : ‖s‖ * ‖k‖ < r₀ * ‖k‖ := mul_lt_mul_of_pos_right hs hkpos
          linarith
      calc ‖y + s • k‖ ≤ ‖y‖ + ‖s • k‖ := norm_add_le _ _
        _ = ‖y‖ + ‖s‖ * ‖k‖ := by rw [norm_smul]
        _ < r₀ * (1 + ‖k‖) := h1
        _ = ρ / 2 := by dsimp [r₀]; field_simp [show (1 + ‖k‖) ≠ 0 by positivity]
        _ < ρ := half_lt_self hρ
    rw [ft13_wHitPoint_eq_add_smul,
      ft13_taylorPoly4_eval_eq_ampTaylorCoeff hρ hρ₁ hM hF hFb hys m,
      ft13_taylorPoly4_eval_eq_ampTaylorCoeff hρ hρ₁ hM hF hFb (hy.trans hr₀_lt) m]
    have hgerm : (fun t : ℂ => F (t • (y + s • k))) =ᶠ[𝓝 (0 : ℂ)] fun t => F (t • y) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with t ht
      rw [Metric.mem_ball, dist_zero_right] at ht
      have hty : ‖t • y‖ < ρ₁ := by
        rw [norm_smul]
        calc ‖t‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
          _ = ‖y‖ := one_mul _
          _ < ρ₁ := (hy.trans hr₀_lt).trans hρ₁
      have htys : ‖t • y + (t * s) • k‖ < ρ₁ := by
        rw [show t • y + (t * s) • k = t • (y + s • k) by rw [smul_add, smul_smul], norm_smul]
        calc ‖t‖ * ‖y + s • k‖ ≤ 1 * ‖y + s • k‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
          _ = ‖y + s • k‖ := one_mul _
          _ < ρ₁ := hys.trans hρ₁
      rw [(show t • (y + s • k) = t • y + (t * s) • k by rw [smul_add, smul_smul])]
      exact hray (t • y) (t * s) hty htys
    simp only [ampTaylorCoeff, hgerm.iteratedDeriv_eq m]
  have hd1 := C_5_trial_ray_derivative (ft13TaylorPoly4 m F) k y 0
  have hd2 : HasDerivAt (fun s : ℂ => eval (wHitPoint y k s) (ft13TaylorPoly4 m F)) 0 0 := by
    refine (hasDerivAt_const (0 : ℂ) (eval y (ft13TaylorPoly4 m F))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr₀] with s hs
    exact hconst s (by simpa [Metric.mem_ball, dist_zero_right] using hs)
  have heq := hd1.unique hd2
  rw [ft13_wHitPoint_eq_add_smul, zero_smul, add_zero] at heq
  exact heq


private theorem ampTaylorCoeff_mul_pow3_zero {G : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hG : DifferentiableOn ℂ G (Metric.ball 0 r)) {m : ℕ} (hm : m < 3) :
    ampTaylorCoeff (fun t : ℂ => t ^ 3 * G t) m = 0 := by
  have hdiff : DifferentiableOn ℂ (fun t : ℂ => t ^ 3 * G t) (Metric.ball 0 r) :=
    (differentiableOn_id.pow 3).mul hG
  let b : ℕ → ℂ := fun k => if k < 3 then 0 else ampTaylorCoeff G (k - 3)
  have hzero : ∀ t : ℂ, ‖t‖ < r →
      HasSum (fun k : ℕ => (ampTaylorCoeff (fun s => s ^ 3 * G s) k - b k) * t ^ k) 0 := by
    intro t ht
    have h1 := hasSum_ampTaylorCoeff hdiff ht
    have h2 : HasSum (fun k : ℕ => b k * t ^ k) (t ^ 3 * G t) := by
      have hGsum := (hasSum_ampTaylorCoeff hG ht).mul_left (t ^ 3)
      have hshift : HasSum (fun k : ℕ => b (k + 3) * t ^ (k + 3)) (t ^ 3 * G t) :=
        hGsum.congr_fun fun k => by
          simp only [b, show ¬(k + 3 < 3) by omega, ↓reduceIte, Nat.add_sub_cancel]
          rw [pow_add]; ring
      have hpref : ∑ k ∈ Finset.range 3, b k * t ^ k = 0 :=
        Finset.sum_eq_zero fun k hk => by simp [b, Finset.mem_range.mp hk]
      have hshift' : HasSum (fun k : ℕ => b (k + 3) * t ^ (k + 3))
          (t ^ 3 * G t - ∑ k ∈ Finset.range 3, b k * t ^ k) := by
        simpa [hpref] using hshift
      exact (hasSum_nat_add_iff' 3).mp hshift'
    have hsub := h1.sub h2
    rw [sub_self] at hsub
    exact hsub.congr_fun fun k => by ring
  have heq := sub_eq_zero.mp (hasSum_pow_eq_zero hr hzero m)
  simpa [b, hm] using heq

private theorem ft13_taylorPoly4_vanish_low [FT13FlatNormalHyp T_6_jet_amp_coeff_circle] [FT13FlatNormalHyp T_holo_circle_integral_differentiable] {ρ ρ₁ M : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ < ρ₁) (hM : 0 ≤ M)
    (σ : P1P1Chart) (q : ℂ × ℂ) (c : ℂ) {U : Set P9Pt} {h : P9Pt → ℂ}
    (hcubic : h ∈ k5CubicGauge U) (h0 : ft13FlatPt σ q 0 ∈ U)
    (hF : DifferentiableOn ℂ (fun y => c * h (ft13FlatPt σ q y)) (Metric.ball 0 ρ₁))
    (hFb : ∀ y : Index → ℂ, (∀ α, ‖y α‖ = ρ) → ‖c * h (ft13FlatPt σ q y)‖ ≤ M)
    {m : ℕ} (hm : m < 3) :
    ft13TaylorPoly4 m (fun y => c * h (ft13FlatPt σ q y)) = 0 := by
  obtain ⟨W, hW_open, h0W, _, hgen3⟩ := hcubic (ft13FlatPt σ q 0) h0
  obtain ⟨f₁, hf₁, heq₁⟩ := hgen3
  have hgen2 : ∀ i₁ ∈ k5NormalIdx, ∃ f₂ : Fin 5 → P9Pt → ℂ,
      (∀ i₂ ∈ k5NormalIdx, f₂ i₂ ∈ k5GenIdeal k5NormalIdx W 1) ∧
      Set.EqOn (f₁ i₁) (fun x => ∑ i₂ ∈ k5NormalIdx, x i₂ * f₂ i₂ x) W := fun i₁ hi₁ => hf₁ i₁ hi₁
  choose f₂ hf₂ heq₂ using hgen2
  have hgen1 : ∀ i₁ (hi₁ : i₁ ∈ k5NormalIdx) i₂ (hi₂ : i₂ ∈ k5NormalIdx),
      ∃ f₃ : Fin 5 → P9Pt → ℂ,
      (∀ i₃ ∈ k5NormalIdx, AnalyticOnNhd ℂ (f₃ i₃) W) ∧
      Set.EqOn (f₂ i₁ hi₁ i₂) (fun x => ∑ i₃ ∈ k5NormalIdx, x i₃ * f₃ i₃ x) W :=
    fun i₁ hi₁ i₂ hi₂ => hf₂ i₁ hi₁ i₂ hi₂
  choose f₃ hf₃ heq₃ using hgen1
  refine ft13_eval_zero_of_ball hρ fun y hy => ?_
  rw [ft13_taylorPoly4_eval_eq_ampTaylorCoeff hρ hρ₁ hM hF hFb hy m]
  have hcont_t : ContinuousAt (fun t : ℂ => ft13FlatPt σ q (t • y)) 0 :=
    ((ft13_flatPt_differentiable σ).continuous.comp
      (continuous_const.prodMk (continuous_id.smul continuous_const))).continuousAt
  have hmem_nhds : ∀ᶠ t : ℂ in 𝓝 0, ft13FlatPt σ q (t • y) ∈ W :=
    hcont_t.eventually (hW_open.mem_nhds (by simpa using h0W))
  obtain ⟨r, hr, hballW⟩ := Metric.eventually_nhds_iff_ball.mp hmem_nhds
  let G : ℂ → ℂ := fun t => c *
    ∑ i₁ ∈ k5NormalIdx.attach, ∑ i₂ ∈ k5NormalIdx.attach, ∑ i₃ ∈ k5NormalIdx.attach,
      ft13FlatPt σ q y i₁.1 * ft13FlatPt σ q y i₂.1 * ft13FlatPt σ q y i₃.1 *
        f₃ i₁.1 i₁.2 i₂.1 i₂.2 i₃.1 (ft13FlatPt σ q (t • y))
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 r) := by
    have hline : Differentiable ℂ (fun t : ℂ => ft13FlatPt σ q (t • y)) :=
      (ft13_flatPt_differentiable σ).comp
        ((differentiable_const q).prodMk (differentiable_id.smul_const y))
    refine (differentiableOn_const c).mul (DifferentiableOn.fun_sum fun i₁ _ =>
      DifferentiableOn.fun_sum fun i₂ _ => DifferentiableOn.fun_sum fun i₃ _ =>
        (differentiableOn_const _).mul ?_)
    intro t ht
    have htW : ft13FlatPt σ q (t • y) ∈ W := hballW t ht
    exact ((hf₃ i₁.1 i₁.2 i₂.1 i₂.2 i₃.1 i₃.2 _ htW).differentiableAt.comp t
      (hline.differentiableAt)).differentiableWithinAt
  have hgerm : (fun t : ℂ => c * h (ft13FlatPt σ q (t • y))) =ᶠ[𝓝 (0 : ℂ)]
      fun t => t ^ 3 * G t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with t ht
    have htW : ft13FlatPt σ q (t • y) ∈ W := hballW t ht
    have hx : h (ft13FlatPt σ q (t • y)) =
        ∑ i₁ ∈ k5NormalIdx.attach, ∑ i₂ ∈ k5NormalIdx.attach, ∑ i₃ ∈ k5NormalIdx.attach,
          (t ^ 3 * (ft13FlatPt σ q y i₁.1 * ft13FlatPt σ q y i₂.1 * ft13FlatPt σ q y i₃.1 *
            f₃ i₁.1 i₁.2 i₂.1 i₂.2 i₃.1 (ft13FlatPt σ q (t • y)))) := by
      rw [heq₁ htW]
      dsimp only
      rw [← Finset.sum_attach k5NormalIdx]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [heq₂ i₁.1 i₁.2 htW]
      dsimp only
      rw [← Finset.sum_attach k5NormalIdx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [heq₃ i₁.1 i₁.2 i₂.1 i₂.2 htW]
      dsimp only
      rw [← Finset.sum_attach k5NormalIdx, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₃ _ => ?_
      rw [ft13_flatPt_normal_smul σ q y t i₁.1 i₁.2,
        ft13_flatPt_normal_smul σ q y t i₂.1 i₂.2,
        ft13_flatPt_normal_smul σ q y t i₃.1 i₃.2]
      ring
    rw [hx]
    simp_rw [← Finset.mul_sum]
    dsimp only [G]
    ring
  have hamp : ampTaylorCoeff (fun t => c * h (ft13FlatPt σ q (t • y))) m =
      ampTaylorCoeff (fun t => t ^ 3 * G t) m := by
    simp only [ampTaylorCoeff, hgerm.iteratedDeriv_eq m]
  rw [hamp]
  exact ampTaylorCoeff_mul_pow3_zero hr hG_diff hm

private theorem ft13_flatPt_coords (σ : P1P1Chart) (q : ℂ × ℂ) (y : Index → ℂ) :
    (ft13FlatPt σ q y 2, ft13FlatPt σ q y 4) = q := by
  ext <;> rfl


private theorem ft13_isOpen_tripleTube (δ R : ℝ) (i j k : K5Chart) :
    IsOpen (ft13TripleTube δ R i j k) := by
  have hcont : Continuous (fun w : P9Pt => (w 2, w 4)) :=
    (continuous_apply 2).prodMk (continuous_apply 4)
  exact (ft13_isOpen_k5Tube δ R).inter
    ((ft13_isOpen_p1p1Overlap3 R k.swap j.swap i.swap).preimage hcont)


private theorem ft13_tripleTube_mono {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    (i j k : K5Chart) :
    ft13TripleTube δ₁ R₁ i j k ⊆ ft13TripleTube δ₂ R₂ i j k := by
  intro w hw
  refine ⟨⟨hw.1.1.trans_le hδ, hw.1.2.1.trans_le hδ, hw.1.2.2.1.trans_le hδ,
      hw.1.2.2.2.1.trans_le hR, hw.1.2.2.2.2.trans_le hR⟩,
    ⟨⟨hw.2.1.1.trans_le hR, fun h => (inv_anti₀ hR₁ hR).trans_lt (hw.2.1.2 h)⟩,
     ⟨hw.2.2.1.trans_le hR, fun h => (inv_anti₀ hR₁ hR).trans_lt (hw.2.2.2 h)⟩⟩⟩

private theorem ft13_normalPart_hom (m : ℕ) (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ)
    (σ τ υ : P1P1Chart) (q : ℂ × ℂ) :
    ft13NormalPart m h σ τ υ q ∈ d5Hom m :=
  ft13_taylorPoly4_hom m _


private theorem p1p1Overlap3_coord_mem {R : ℝ} (hR : 1 < R) {σ τ υ : P1P1Chart} {q : ℂ × ℂ}
    (hq : q ∈ p1p1Overlap3 R σ τ υ) :
    (σ.1 ≠ υ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ υ.2 → q.2 ≠ 0) ∧
    p1p1Coord σ υ q ∈ p1p1Overlap3 R υ τ σ := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hpos : 0 < R⁻¹ := inv_pos.mpr hR0
  have fac : ∀ (a b c : Bool) (z : ℂ),
      ‖z‖ < R ∧ ((a ≠ b ∨ a ≠ c) → R⁻¹ < ‖z‖) →
      (a ≠ c → z ≠ 0) ∧
        (‖p1FactorCoord a c z‖ < R ∧ ((c ≠ b ∨ c ≠ a) → R⁻¹ < ‖p1FactorCoord a c z‖)) := by
    intro a b c z ⟨h1, h2⟩
    refine ⟨fun hac => norm_pos_iff.mp (hpos.trans (h2 (Or.inr hac))), ?_⟩
    by_cases hac : a = c
    · subst hac
      simp only [p1FactorCoord, ↓reduceIte]
      exact ⟨h1, fun hcb => h2 (Or.inl (hcb.elim id fun h => absurd rfl h))⟩
    · have hz1 : R⁻¹ < ‖z‖ := h2 (Or.inr hac)
      have hz0 : 0 < ‖z‖ := hpos.trans hz1
      have hmul : 1 < ‖z‖ * R := by
        have := mul_lt_mul_of_pos_right hz1 hR0
        rwa [inv_mul_cancel₀ hR0.ne'] at this
      simp only [p1FactorCoord, hac, ↓reduceIte, norm_inv]
      refine ⟨by rw [inv_eq_one_div, div_lt_iff₀ hz0]; linarith, fun _ => ?_⟩
      rw [inv_eq_one_div, inv_eq_one_div, div_lt_div_iff₀ hR0 hz0]
      linarith
  obtain ⟨h1, hc1⟩ := fac σ.1 τ.1 υ.1 q.1 hq.1
  obtain ⟨h2, hc2⟩ := fac σ.2 τ.2 υ.2 q.2 hq.2
  exact ⟨h1, h2, hc1, hc2⟩


private theorem p1p1Overlap4_coord_mem_triples {R : ℝ} (hR : 1 < R) {σ τ υ ω : P1P1Chart}
    {q : ℂ × ℂ} (hq : q ∈ p1p1Overlap4 R σ τ υ ω) :
    p1p1Coord σ ω q ∈ p1p1Overlap3 R ω υ τ ∧
    p1p1Coord σ ω q ∈ p1p1Overlap3 R ω υ σ ∧
    p1p1Coord σ ω q ∈ p1p1Overlap3 R ω τ σ := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hpos : 0 < R⁻¹ := inv_pos.mpr hR0
  have fac : ∀ (a b c d : Bool) (z : ℂ),
      ‖z‖ < R ∧ ((a ≠ b ∨ a ≠ c ∨ a ≠ d) → R⁻¹ < ‖z‖) →
      (‖p1FactorCoord a d z‖ < R ∧ ((d ≠ c ∨ d ≠ b) → R⁻¹ < ‖p1FactorCoord a d z‖)) ∧
      (‖p1FactorCoord a d z‖ < R ∧ ((d ≠ c ∨ d ≠ a) → R⁻¹ < ‖p1FactorCoord a d z‖)) ∧
      (‖p1FactorCoord a d z‖ < R ∧ ((d ≠ b ∨ d ≠ a) → R⁻¹ < ‖p1FactorCoord a d z‖)) := by
    intro a b c d z ⟨h1, h2⟩
    by_cases had : a = d
    · subst had
      simp only [p1FactorCoord, ↓reduceIte]
      refine ⟨⟨h1, fun h => h2 (h.elim (fun h1 => Or.inr (Or.inl h1)) Or.inl)⟩,
        ⟨h1, fun h => h2 (Or.inr (Or.inl (h.elim id fun h' => absurd rfl h')))⟩,
        ⟨h1, fun h => h2 (Or.inl (h.elim id fun h' => absurd rfl h'))⟩⟩
    · have hz1 : R⁻¹ < ‖z‖ := h2 (Or.inr (Or.inr had))
      have hz0 : 0 < ‖z‖ := hpos.trans hz1
      have hmul : 1 < ‖z‖ * R := by
        have := mul_lt_mul_of_pos_right hz1 hR0
        rwa [inv_mul_cancel₀ hR0.ne'] at this
      have hlt : ‖z⁻¹‖ < R := by rw [norm_inv, inv_eq_one_div, div_lt_iff₀ hz0]; linarith
      have hgt : R⁻¹ < ‖z⁻¹‖ := by
        rw [norm_inv, inv_eq_one_div, inv_eq_one_div, div_lt_div_iff₀ hR0 hz0]; linarith
      simp only [p1FactorCoord, had, ↓reduceIte]
      exact ⟨⟨hlt, fun _ => hgt⟩, ⟨hlt, fun _ => hgt⟩, ⟨hlt, fun _ => hgt⟩⟩
  obtain ⟨f1a, f1b, f1c⟩ := fac σ.1 τ.1 υ.1 ω.1 q.1 hq.1
  obtain ⟨f2a, f2b, f2c⟩ := fac σ.2 τ.2 υ.2 ω.2 q.2 hq.2
  exact ⟨⟨f1a, f2a⟩, ⟨f1b, f2b⟩, ⟨f1c, f2c⟩⟩


private theorem ft13_sourceDefect_eq_on_overlap {R : ℝ} (hR : 1 < R)
    (h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ) (σ τ υ : P1P1Chart) {q : ℂ × ℂ}
    (hq : q ∈ p1p1Overlap3 R σ τ υ) (y : Index → ℂ) :
    ft13SourceDefect h σ τ υ q y =
      p1p1Mult 1 1 σ υ q * h σ.swap τ.swap υ.swap (ft13FlatPt υ (p1p1Coord σ υ q) y) := by
  obtain ⟨h1, h2, _⟩ := p1p1Overlap3_coord_mem hR hq
  unfold ft13SourceDefect
  rw [ft13_k5Multiplier_inv_eq_p1p1Mult, ft13_flatPt_transition σ υ q y h1 h2]
  simp [ft13FlatPt, Prod.swap_swap]


private theorem ft13_sourceDefect_diff {δ R ρ₁ : ℝ} (hR : 1 < R) (hρ₁ : (1 + R) * ρ₁ ≤ δ)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k))
    (σ τ υ : P1P1Chart) :
    DifferentiableOn ℂ (fun p : (ℂ × ℂ) × (Index → ℂ) => ft13SourceDefect h σ τ υ p.1 p.2)
      (p1p1Overlap3 R σ τ υ ×ˢ Metric.ball 0 ρ₁) := by
  have h1 : DifferentiableOn ℂ (fun p : (ℂ × ℂ) × (Index → ℂ) => p1p1Mult 1 1 σ υ p.1)
      (p1p1Overlap3 R σ τ υ ×ˢ Metric.ball 0 ρ₁) := by
    have fac : ∀ (a b : Bool) (g : (ℂ × ℂ) × (Index → ℂ) → ℂ), Differentiable ℂ g →
        Differentiable ℂ (fun p => p1FactorMult 1 a b (g p)) := by
      intro a b g hg
      by_cases hab : a = b
      · simp [p1FactorMult, hab]
      · simp [p1FactorMult, hab]; exact hg
    have hq1 : Differentiable ℂ (fun p : (ℂ × ℂ) × (Index → ℂ) => p.1.1) :=
      differentiable_fst.comp differentiable_fst
    have hq2 : Differentiable ℂ (fun p : (ℂ × ℂ) × (Index → ℂ) => p.1.2) :=
      differentiable_snd.comp differentiable_fst
    exact ((fac σ.1 υ.1 _ hq1).mul (fac σ.2 υ.2 _ hq2)).differentiableOn
  have hcoord : DifferentiableOn ℂ (fun p : (ℂ × ℂ) × (Index → ℂ) => p1p1Coord σ υ p.1)
      (p1p1Overlap3 R σ τ υ ×ˢ Metric.ball 0 ρ₁) := by
    have hq1 : DifferentiableOn ℂ (fun p : (ℂ × ℂ) × (Index → ℂ) => p.1.1)
        (p1p1Overlap3 R σ τ υ ×ˢ Metric.ball 0 ρ₁) :=
      (differentiable_fst.comp differentiable_fst).differentiableOn
    have hq2 : DifferentiableOn ℂ (fun p : (ℂ × ℂ) × (Index → ℂ) => p.1.2)
        (p1p1Overlap3 R σ τ υ ×ˢ Metric.ball 0 ρ₁) :=
      (differentiable_snd.comp differentiable_fst).differentiableOn
    refine DifferentiableOn.prodMk ?_ ?_
    · by_cases hab : σ.1 = υ.1
      · simp only [p1FactorCoord, hab, ↓reduceIte]
        exact hq1
      · simp only [p1FactorCoord, hab, ↓reduceIte]
        exact hq1.inv fun p hp => (p1p1Overlap3_coord_mem hR hp.1).1 hab
    · by_cases hab : σ.2 = υ.2
      · simp only [p1FactorCoord, hab, ↓reduceIte]
        exact hq2
      · simp only [p1FactorCoord, hab, ↓reduceIte]
        exact hq2.inv fun p hp => (p1p1Overlap3_coord_mem hR hp.1).2.1 hab
  have hflat : DifferentiableOn ℂ
      (fun p : (ℂ × ℂ) × (Index → ℂ) => ft13FlatPt υ (p1p1Coord σ υ p.1) p.2)
      (p1p1Overlap3 R σ τ υ ×ˢ Metric.ball 0 ρ₁) :=
    (ft13_flatPt_differentiable υ).comp_differentiableOn (hcoord.prodMk differentiableOn_snd)
  have hmaps : Set.MapsTo (fun p : (ℂ × ℂ) × (Index → ℂ) => ft13FlatPt υ (p1p1Coord σ υ p.1) p.2)
      (p1p1Overlap3 R σ τ υ ×ˢ Metric.ball 0 ρ₁) (ft13TripleTube δ R σ.swap τ.swap υ.swap) := by
    intro p hp
    obtain ⟨_, _, htr⟩ := p1p1Overlap3_coord_mem hR hp.1
    refine ⟨ft13_flatPt_mem_tube hρ₁ υ _ htr.1.1 htr.2.1 p.2
      (by simpa [Metric.mem_ball, dist_zero_right] using hp.2), ?_⟩
    rw [ft13_flatPt_coords]
    simpa only [Prod.swap_swap] using htr
  exact (h1.mul ((hh σ.swap τ.swap υ.swap).comp hflat hmaps)).congr fun p hp =>
    ft13_sourceDefect_eq_on_overlap hR h σ τ υ hp.1 p.2

set_option maxHeartbeats 600000 in
private theorem ft13_sourceDefect_slice_diff {δ R ρ₁ : ℝ} (hR : 1 < R) (hρ₁ : (1 + R) * ρ₁ ≤ δ)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k))
    (σ τ υ : P1P1Chart) {q : ℂ × ℂ} (hq : q ∈ p1p1Overlap3 R σ τ υ) :
    DifferentiableOn ℂ (ft13SourceDefect h σ τ υ q) (Metric.ball 0 ρ₁) := by
  have hpair : DifferentiableOn ℂ (fun y : Index → ℂ => (q, y)) (Metric.ball 0 ρ₁) :=
    (differentiableOn_const q).prodMk differentiableOn_id
  have hcomp := (ft13_sourceDefect_diff hR hρ₁ hh σ τ υ).comp hpair fun y hy => ⟨hq, hy⟩
  exact hcomp.congr fun _ _ => rfl


private theorem ft13_sourceDefect_slice_bd {δ R ρ ρ₁ M : ℝ} (hR : 1 < R) (hρ : 0 < ρ)
    (hρ_ρ₁ : ρ < ρ₁) (hρ₁ : (1 + R) * ρ₁ ≤ δ)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hb : ∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M)
    (σ τ υ : P1P1Chart) {q : ℂ × ℂ} (hq : q ∈ p1p1Overlap3 R σ τ υ) :
    ∀ y : Index → ℂ, (∀ α, ‖y α‖ = ρ) → ‖ft13SourceDefect h σ τ υ q y‖ ≤ R ^ 2 * M := by
  intro y hy
  obtain ⟨_, _, htr⟩ := p1p1Overlap3_coord_mem hR hq
  rw [ft13_sourceDefect_eq_on_overlap hR h σ τ υ hq y, norm_mul]
  have hyn : ‖y‖ < ρ₁ := (pi_norm_lt_iff (hρ.trans hρ_ρ₁)).mpr fun α => by rw [hy α]; exact hρ_ρ₁
  have hmem : ft13FlatPt υ (p1p1Coord σ υ q) y ∈ ft13TripleTube δ R σ.swap τ.swap υ.swap := by
    refine ⟨ft13_flatPt_mem_tube hρ₁ υ _ htr.1.1 htr.2.1 y hyn, ?_⟩
    rw [ft13_flatPt_coords]
    simpa only [Prod.swap_swap] using htr
  have hmult : ‖p1p1Mult 1 1 σ υ q‖ ≤ R ^ 2 := by
    have fac : ∀ (a b : Bool) (z : ℂ), ‖z‖ < R → ‖p1FactorMult 1 a b z‖ ≤ R := by
      intro a b z hz
      by_cases hab : a = b
      · simp [p1FactorMult, hab, hR.le]
      · simp [p1FactorMult, hab, hz.le]
    rw [p1p1Mult, norm_mul, sq]
    exact mul_le_mul (fac σ.1 υ.1 q.1 hq.1.1) (fac σ.2 υ.2 q.2 hq.2.1) (norm_nonneg _)
      (zero_lt_one.trans hR).le
  exact mul_le_mul hmult (hb _ _ _ _ hmem) (norm_nonneg _) (sq_nonneg R)

private theorem ft13_normalPart_props [FT13FlatNormalHyp T_5_trial_ray_derivative] [FT13FlatNormalHyp T_6_jet_amp_coeff_circle] [FT13FlatNormalHyp T_holo_circle_integral_differentiable] {δ R ρ M : ℝ} (hR : 1 < R) (hρ : 0 < ρ)
    (hρ_lt : (1 + R) * ρ < δ) (hM : 0 ≤ M)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k))
    (hb : ∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M) (m : ℕ) :
    (∀ e, IsP1P1Cochain2 R (fun σ τ υ q => (ft13NormalPart m h σ τ υ q).coeff e)) ∧
    (∀ e σ τ υ q, q ∈ p1p1Overlap3 R σ τ υ →
      ‖(ft13NormalPart m h σ τ υ q).coeff e‖ ≤ (R ^ 2 * M) * (ρ⁻¹) ^ m) ∧
    (∀ σ τ υ q, q ∈ p1p1Overlap3 R σ τ υ →
      wRayD (wNullFrame σ q) (ft13NormalPart m h σ τ υ q) = 0) := by
  let ρ₁ : ℝ := δ / (1 + R)
  have hρ₁_eq : (1 + R) * ρ₁ = δ := mul_div_cancel₀ δ (by positivity)
  have hρ_ρ₁ : ρ < ρ₁ := by
    dsimp [ρ₁]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro e σ τ υ
    have hcoeff : (fun q => (ft13NormalPart m h σ τ υ q).coeff e) =
        fun q => if e.degree = m then ft13TaylorCoeff4 (ft13SourceDefect h σ τ υ q) e else 0 :=
      funext fun q => ft13_taylorPoly4_coeff m _ e
    dsimp only
    rw [hcoeff]
    by_cases hdeg : e.degree = m
    · simp only [hdeg, ↓reduceIte]
      exact (ft13_taylorCoeff4_param (ft13_isOpen_p1p1Overlap3 R σ τ υ) hρ hρ_ρ₁
        (ft13SourceDefect h σ τ υ) (ft13_sourceDefect_diff hR hρ₁_eq.le hh σ τ υ) e).2
    · simp only [hdeg, ↓reduceIte]
      exact differentiableOn_const 0
  · intro e σ τ υ q hq
    rw [ft13NormalPart, ft13_taylorPoly4_coeff]
    split_ifs with hdeg
    · rw [ft13_taylorCoeff4_eq_cauchyCoeff4 hρ hρ_ρ₁
        (ft13_sourceDefect_slice_diff hR hρ₁_eq.le hh σ τ υ hq), ← hdeg]
      exact ft13_cauchyCoeff4_norm_le hρ _ e
        (ft13_sourceDefect_slice_bd hR hρ hρ_ρ₁ hρ₁_eq.le hb σ τ υ hq)
    · rw [norm_zero]
      exact mul_nonneg (mul_nonneg (sq_nonneg R) hM) (pow_nonneg (inv_nonneg.mpr hρ.le) m)
  · intro σ τ υ q hq
    refine ft13_taylorPoly4_ray hρ hρ_ρ₁ (mul_nonneg (sq_nonneg R) hM) (wNullFrame σ q)
      (ft13_sourceDefect_slice_diff hR hρ₁_eq.le hh σ τ υ hq)
      (ft13_sourceDefect_slice_bd hR hρ hρ_ρ₁ hρ₁_eq.le hb σ τ υ hq) ?_ m
    intro y t _ _
    simp only [ft13SourceDefect, ft13_flatPt_ray]

private theorem ft13_normalPart_hasSum [FT13FlatNormalHyp T_6_jet_amp_coeff_circle] [FT13FlatNormalHyp T_holo_circle_integral_differentiable] {δ R ρ M : ℝ} (hR : 1 < R) (hρ : 0 < ρ)
    (hρ_lt : (1 + R) * ρ < δ) (hM : 0 ≤ M)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k))
    (hb : ∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M)
    (σ τ υ : P1P1Chart) {q : ℂ × ℂ} (hq : q ∈ p1p1Overlap3 R σ τ υ)
    {y : Index → ℂ} (hy : ‖y‖ < ρ) :
    HasSum (fun m : ℕ => eval y (ft13NormalPart m h σ τ υ q)) (ft13SourceDefect h σ τ υ q y) := by
  let ρ₁ : ℝ := δ / (1 + R)
  have hρ₁_eq : (1 + R) * ρ₁ = δ := mul_div_cancel₀ δ (by positivity)
  have hρ_ρ₁ : ρ < ρ₁ := by dsimp [ρ₁]; rw [lt_div_iff₀ (by positivity)]; linarith
  exact ft13_taylorPoly4_hasSum hρ hρ_ρ₁ (mul_nonneg (sq_nonneg R) hM)
    (ft13_sourceDefect_slice_diff hR hρ₁_eq.le hh σ τ υ hq)
    (ft13_sourceDefect_slice_bd hR hρ hρ_ρ₁ hρ₁_eq.le hb σ τ υ hq) hy

private theorem ft13_normalPart_combine [FT13FlatNormalHyp T_6_jet_amp_coeff_circle] [FT13FlatNormalHyp T_holo_circle_integral_differentiable] {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R)
    {h₁ h₂ : K5Chart → K5Chart → K5Chart → P9Pt → ℂ} (c : ℂ)
    (hh₁ : ∀ i j k, DifferentiableOn ℂ (h₁ i j k) (ft13TripleTube δ R i j k))
    (hh₂ : ∀ i j k, DifferentiableOn ℂ (h₂ i j k) (ft13TripleTube δ R i j k))
    (m : ℕ) (σ τ υ : P1P1Chart) {q : ℂ × ℂ} (hq : q ∈ p1p1Overlap3 R σ τ υ) :
    ft13NormalPart m (fun i j k w => h₁ i j k w + c * h₂ i j k w) σ τ υ q =
      ft13NormalPart m h₁ σ τ υ q + c • ft13NormalPart m h₂ σ τ υ q := by
  let ρ₁ : ℝ := δ / (1 + R)
  have hρ₁ : 0 < ρ₁ := by dsimp [ρ₁]; positivity
  have hρ₁_eq : (1 + R) * ρ₁ = δ := mul_div_cancel₀ δ (by positivity)
  have hd1 := ft13_sourceDefect_slice_diff hR hρ₁_eq.le hh₁ σ τ υ hq
  have hd2 := ft13_sourceDefect_slice_diff hR hρ₁_eq.le hh₂ σ τ υ hq
  have hcomb : ft13SourceDefect (fun i j k w => h₁ i j k w + c * h₂ i j k w) σ τ υ q =
      fun y => ft13SourceDefect h₁ σ τ υ q y + c * ft13SourceDefect h₂ σ τ υ q y := by
    funext y
    simp only [ft13SourceDefect]
    ring
  ext e
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_smul, smul_eq_mul, ft13NormalPart,
    ft13NormalPart, ft13NormalPart, ft13_taylorPoly4_coeff, ft13_taylorPoly4_coeff,
    ft13_taylorPoly4_coeff]
  split_ifs
  · rw [hcomb]
    exact ft13_taylorCoeff4_combine hρ₁ c hd1 hd2 e
  · ring

private theorem ft13_normalPart_cocycle [FT13FlatNormalHyp T_5_flat_charts_cocycle] [FT13FlatNormalHyp T_6_jet_amp_coeff_circle] [FT13FlatNormalHyp T_holo_circle_integral_differentiable] {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k))
    (hcoc : ∀ i j k l : K5Chart, ∀ z : P9Pt,
      z ∈ k5Overlap i j → z ∈ k5Overlap i k → z ∈ k5Overlap i l →
      k5Transition i l z ∈ ft13TripleTube δ R j k l →
      k5Transition i l z ∈ ft13TripleTube δ R i k l →
      k5Transition i l z ∈ ft13TripleTube δ R i j l →
      k5Transition i k z ∈ ft13TripleTube δ R i j k →
      h j k l (k5Transition i l z) - h i k l (k5Transition i l z) +
        h i j l (k5Transition i l z) -
        k5Multiplier k l (k5Transition i k z) * h i j k (k5Transition i k z) = 0)
    (m : ℕ) (e : Index →₀ ℕ) :
    IsP1P1Cocycle2 1 1 R (fun σ τ υ q => (ft13NormalPart m h σ τ υ q).coeff e) := by
  intro σ τ υ ω q hq
  by_cases hdeg : e.degree = m
  · let ρ₁ : ℝ := δ / (1 + R)
    have hρ₁ : 0 < ρ₁ := by dsimp [ρ₁]; positivity
    have hρ₁_eq : (1 + R) * ρ₁ = δ := mul_div_cancel₀ δ (by positivity)
    have hR0 : 0 < R := zero_lt_one.trans hR
    have hpos : 0 < R⁻¹ := inv_pos.mpr hR0
    have hq_stu : q ∈ p1p1Overlap3 R σ τ υ :=
      ⟨⟨hq.1.1, fun hc => hq.1.2 (by rcases hc with hc | hc; exact Or.inl hc; exact Or.inr (Or.inl hc))⟩,
       ⟨hq.2.1, fun hc => hq.2.2 (by rcases hc with hc | hc; exact Or.inl hc; exact Or.inr (Or.inl hc))⟩⟩
    have hq_stw : q ∈ p1p1Overlap3 R σ τ ω :=
      ⟨⟨hq.1.1, fun hc => hq.1.2 (by rcases hc with hc | hc; exact Or.inl hc; exact Or.inr (Or.inr hc))⟩,
       ⟨hq.2.1, fun hc => hq.2.2 (by rcases hc with hc | hc; exact Or.inl hc; exact Or.inr (Or.inr hc))⟩⟩
    have hq_suw : q ∈ p1p1Overlap3 R σ υ ω :=
      ⟨⟨hq.1.1, fun hc => hq.1.2 (by rcases hc with hc | hc; exact Or.inr (Or.inl hc); exact Or.inr (Or.inr hc))⟩,
       ⟨hq.2.1, fun hc => hq.2.2 (by rcases hc with hc | hc; exact Or.inr (Or.inl hc); exact Or.inr (Or.inr hc))⟩⟩
    have hq_tuw : p1p1Coord σ τ q ∈ p1p1Overlap3 R τ υ ω := by
      have fac : ∀ (a b c d : Bool) (z : ℂ),
          ‖z‖ < R ∧ ((a ≠ b ∨ a ≠ c ∨ a ≠ d) → R⁻¹ < ‖z‖) →
          ‖p1FactorCoord a b z‖ < R ∧ ((b ≠ c ∨ b ≠ d) → R⁻¹ < ‖p1FactorCoord a b z‖) := by
        intro a b c d z ⟨h1, h2⟩
        by_cases hab : a = b
        · subst hab
          simp only [p1FactorCoord, ↓reduceIte]
          exact ⟨h1, fun hcd => h2 (by rcases hcd with hcd | hcd; exact Or.inr (Or.inl hcd); exact Or.inr (Or.inr hcd))⟩
        · have hz1 : R⁻¹ < ‖z‖ := h2 (Or.inl hab)
          have hz0 : 0 < ‖z‖ := hpos.trans hz1
          have hmul : 1 < ‖z‖ * R := by
            have := mul_lt_mul_of_pos_right hz1 hR0
            rwa [inv_mul_cancel₀ hR0.ne'] at this
          simp only [p1FactorCoord, hab, ↓reduceIte, norm_inv]
          refine ⟨by rw [inv_eq_one_div, div_lt_iff₀ hz0]; linarith, fun _ => ?_⟩
          rw [inv_eq_one_div, inv_eq_one_div, div_lt_div_iff₀ hR0 hz0]; linarith
      exact ⟨fac σ.1 τ.1 υ.1 ω.1 q.1 hq.1, fac σ.2 τ.2 υ.2 ω.2 q.2 hq.2⟩
    obtain ⟨hq_wut, hq_wus, hq_wts⟩ := p1p1Overlap4_coord_mem_triples hR hq
    obtain ⟨_, _, hq_uts⟩ := p1p1Overlap3_coord_mem hR hq_stu
    have hsum_zero : ∀ y ∈ Metric.ball (0 : Index → ℂ) ρ₁,
        p1p1Mult 1 1 σ τ q * ft13SourceDefect h τ υ ω (p1p1Coord σ τ q) y -
          ft13SourceDefect h σ υ ω q y + ft13SourceDefect h σ τ ω q y -
          ft13SourceDefect h σ τ υ q y = 0 := by
      intro y hy
      have hyn : ‖y‖ < ρ₁ := by simpa [Metric.mem_ball, dist_zero_right] using hy
      let z := ft13FlatPt σ q y
      have hov_st : z ∈ k5Overlap σ.swap τ.swap :=
        ⟨fun h => norm_pos_iff.mp (hpos.trans (hq.2.2 (Or.inl h))),
         fun h => norm_pos_iff.mp (hpos.trans (hq.1.2 (Or.inl h)))⟩
      have hov_su : z ∈ k5Overlap σ.swap υ.swap :=
        ⟨fun h => norm_pos_iff.mp (hpos.trans (hq.2.2 (Or.inr (Or.inl h)))),
         fun h => norm_pos_iff.mp (hpos.trans (hq.1.2 (Or.inr (Or.inl h))))⟩
      have hov_sw : z ∈ k5Overlap σ.swap ω.swap :=
        ⟨fun h => norm_pos_iff.mp (hpos.trans (hq.2.2 (Or.inr (Or.inr h)))),
         fun h => norm_pos_iff.mp (hpos.trans (hq.1.2 (Or.inr (Or.inr h))))⟩
      have hov_tw : k5Transition σ.swap τ.swap z ∈ k5Overlap τ.swap ω.swap := by
        rw [ft13_flatPt_transition σ τ q y hov_st.2 hov_st.1]
        exact ⟨fun h => norm_pos_iff.mp (hpos.trans (hq_tuw.2.2 (Or.inr h))),
               fun h => norm_pos_iff.mp (hpos.trans (hq_tuw.1.2 (Or.inr h)))⟩
      have hov_uw : k5Transition σ.swap υ.swap z ∈ k5Overlap υ.swap ω.swap := by
        have htr := ft13_flatPt_transition σ υ q y hov_su.2 hov_su.1
        have hq_uw : p1p1Coord σ υ q ∈ p1p1Overlap3 R υ ω ω := by
          have fac : ∀ (a b c : Bool) (w : ℂ),
              ‖w‖ < R ∧ ((a ≠ b ∨ a ≠ c) → R⁻¹ < ‖w‖) →
              ‖p1FactorCoord a b w‖ < R ∧ ((b ≠ c ∨ b ≠ c) → R⁻¹ < ‖p1FactorCoord a b w‖) := by
            intro a b c w ⟨h1, h2⟩
            by_cases hab : a = b
            · subst hab
              simp only [p1FactorCoord, ↓reduceIte]
              exact ⟨h1, fun hbc => h2 (Or.inr (by rcases hbc with hbc | hbc <;> exact hbc))⟩
            · have hw1 : R⁻¹ < ‖w‖ := h2 (Or.inl hab)
              have hw0 : 0 < ‖w‖ := hpos.trans hw1
              have hmul : 1 < ‖w‖ * R := by
                have := mul_lt_mul_of_pos_right hw1 hR0
                rwa [inv_mul_cancel₀ hR0.ne'] at this
              simp only [p1FactorCoord, hab, ↓reduceIte, norm_inv]
              refine ⟨by rw [inv_eq_one_div, div_lt_iff₀ hw0]; linarith, fun _ => ?_⟩
              rw [inv_eq_one_div, inv_eq_one_div, div_lt_div_iff₀ hR0 hw0]; linarith
          exact ⟨fac σ.1 υ.1 ω.1 q.1 hq_suw.1, fac σ.2 υ.2 ω.2 q.2 hq_suw.2⟩
        rw [htr]
        exact ⟨fun h => norm_pos_iff.mp (hpos.trans (hq_uw.2.2 (Or.inl h))),
               fun h => norm_pos_iff.mp (hpos.trans (hq_uw.1.2 (Or.inl h)))⟩
      have ht_sw_tube : k5Transition σ.swap ω.swap z ∈ k5Tube δ R := by
        rw [ft13_flatPt_transition σ ω q y hov_sw.2 hov_sw.1]
        exact ft13_flatPt_mem_tube hρ₁_eq.le ω _ hq_wut.1.1 hq_wut.2.1 y hyn
      have ht_sw_tuw : k5Transition σ.swap ω.swap z ∈ ft13TripleTube δ R τ.swap υ.swap ω.swap := by
        refine ⟨ht_sw_tube, ?_⟩
        rw [ft13_flatPt_transition σ ω q y hov_sw.2 hov_sw.1, ft13_flatPt_coords]
        simpa only [Prod.swap_swap] using hq_wut
      have ht_sw_suw : k5Transition σ.swap ω.swap z ∈ ft13TripleTube δ R σ.swap υ.swap ω.swap := by
        refine ⟨ht_sw_tube, ?_⟩
        rw [ft13_flatPt_transition σ ω q y hov_sw.2 hov_sw.1, ft13_flatPt_coords]
        simpa only [Prod.swap_swap] using hq_wus
      have ht_sw_stw : k5Transition σ.swap ω.swap z ∈ ft13TripleTube δ R σ.swap τ.swap ω.swap := by
        refine ⟨ht_sw_tube, ?_⟩
        rw [ft13_flatPt_transition σ ω q y hov_sw.2 hov_sw.1, ft13_flatPt_coords]
        simpa only [Prod.swap_swap] using hq_wts
      have ht_su_stu : k5Transition σ.swap υ.swap z ∈ ft13TripleTube δ R σ.swap τ.swap υ.swap := by
        rw [ft13_flatPt_transition σ υ q y hov_su.2 hov_su.1]
        refine ⟨ft13_flatPt_mem_tube hρ₁_eq.le υ _ hq_uts.1.1 hq_uts.2.1 y hyn, ?_⟩
        rw [ft13_flatPt_coords]
        simpa only [Prod.swap_swap] using hq_uts
      have hcoc_z := hcoc σ.swap τ.swap υ.swap ω.swap z hov_st hov_su hov_sw
        ht_sw_tuw ht_sw_suw ht_sw_stw ht_su_stu
      have hcoc_tw := C_5_flat_charts_cocycle.2.2.1 σ.swap τ.swap ω.swap z hov_st hov_tw
      have hcoc_uw := C_5_flat_charts_cocycle.2.2.1 σ.swap υ.swap ω.swap z hov_su hov_uw
      have hms_st : (k5Multiplier σ.swap τ.swap z)⁻¹ = p1p1Mult 1 1 σ τ q := by
        have := ft13_k5Multiplier_inv_eq_p1p1Mult σ.swap τ.swap z
        simpa [z, ft13FlatPt, Prod.swap_swap] using this
      have h1_eq : p1p1Mult 1 1 σ τ q * ft13SourceDefect h τ υ ω (p1p1Coord σ τ q) y =
          (k5Multiplier σ.swap ω.swap z)⁻¹ * h τ.swap υ.swap ω.swap (k5Transition σ.swap ω.swap z) := by
        have htr : ft13FlatPt τ (p1p1Coord σ τ q) y = k5Transition σ.swap τ.swap z :=
          (ft13_flatPt_transition σ τ q y hov_st.2 hov_st.1).symm
        unfold ft13SourceDefect
        rw [htr, hcoc_tw.2.1, ← hms_st, ← hcoc_tw.2.2, mul_inv]
        ring
      have h4_eq : ft13SourceDefect h σ τ υ q y =
          (k5Multiplier σ.swap ω.swap z)⁻¹ *
            (k5Multiplier υ.swap ω.swap (k5Transition σ.swap υ.swap z) *
              h σ.swap τ.swap υ.swap (k5Transition σ.swap υ.swap z)) := by
        unfold ft13SourceDefect
        rw [← hcoc_uw.2.2, mul_inv]
        have hmuw_ne : k5Multiplier υ.swap ω.swap (k5Transition σ.swap υ.swap z) ≠ 0 :=
          ft13_k5Multiplier_ne_zero hov_uw
        field_simp [hmuw_ne]
        rfl
      rw [h1_eq, h4_eq]
      change (k5Multiplier σ.swap ω.swap z)⁻¹ * h τ.swap υ.swap ω.swap (k5Transition σ.swap ω.swap z) -
          (k5Multiplier σ.swap ω.swap z)⁻¹ * h σ.swap υ.swap ω.swap (k5Transition σ.swap ω.swap z) +
          (k5Multiplier σ.swap ω.swap z)⁻¹ * h σ.swap τ.swap ω.swap (k5Transition σ.swap ω.swap z) -
          (k5Multiplier σ.swap ω.swap z)⁻¹ *
            (k5Multiplier υ.swap ω.swap (k5Transition σ.swap υ.swap z) *
              h σ.swap τ.swap υ.swap (k5Transition σ.swap υ.swap z)) = 0
      linear_combination (k5Multiplier σ.swap ω.swap z)⁻¹ * hcoc_z
    have hd_tuw := ft13_sourceDefect_slice_diff hR hρ₁_eq.le hh τ υ ω hq_tuw
    have hd_suw := ft13_sourceDefect_slice_diff hR hρ₁_eq.le hh σ υ ω hq_suw
    have hd_stw := ft13_sourceDefect_slice_diff hR hρ₁_eq.le hh σ τ ω hq_stw
    have hd_stu := ft13_sourceDefect_slice_diff hR hρ₁_eq.le hh σ τ υ hq_stu
    have hzero_coeff : ft13TaylorCoeff4 (fun y =>
        p1p1Mult 1 1 σ τ q * ft13SourceDefect h τ υ ω (p1p1Coord σ τ q) y -
          ft13SourceDefect h σ υ ω q y + ft13SourceDefect h σ τ ω q y -
          ft13SourceDefect h σ τ υ q y) e = 0 := by
      have hdiff_comb : DifferentiableOn ℂ (fun y =>
          p1p1Mult 1 1 σ τ q * ft13SourceDefect h τ υ ω (p1p1Coord σ τ q) y -
            ft13SourceDefect h σ υ ω q y + ft13SourceDefect h σ τ ω q y -
            ft13SourceDefect h σ τ υ q y) (Metric.ball 0 ρ₁) :=
        (((hd_tuw.const_mul (p1p1Mult 1 1 σ τ q)).sub hd_suw).add hd_stw).sub hd_stu
      rw [ft13_taylorCoeff4_eq_cauchyCoeff4 (half_pos hρ₁) (half_lt_self hρ₁) hdiff_comb]
      have hbd : ∀ y : Index → ℂ, (∀ α, ‖y α‖ = ρ₁ / 2) →
          ‖p1p1Mult 1 1 σ τ q * ft13SourceDefect h τ υ ω (p1p1Coord σ τ q) y -
            ft13SourceDefect h σ υ ω q y + ft13SourceDefect h σ τ ω q y -
            ft13SourceDefect h σ τ υ q y‖ ≤ 0 := by
        intro y hy
        have hmem : y ∈ Metric.ball (0 : Index → ℂ) ρ₁ := by
          rw [Metric.mem_ball, dist_zero_right]
          exact (pi_norm_lt_iff hρ₁).mpr fun α => by rw [hy α]; exact half_lt_self hρ₁
        rw [hsum_zero y hmem, norm_zero]
      have hle := ft13_cauchyCoeff4_norm_le (half_pos hρ₁) _ e hbd
      rw [zero_mul] at hle
      exact norm_le_zero_iff.mp hle
    have hlin1 := ft13_taylorCoeff4_combine hρ₁ (-1)
      (F := fun y => p1p1Mult 1 1 σ τ q * ft13SourceDefect h τ υ ω (p1p1Coord σ τ q) y -
        ft13SourceDefect h σ υ ω q y + ft13SourceDefect h σ τ ω q y)
      (G := ft13SourceDefect h σ τ υ q)
      (((hd_tuw.const_mul (p1p1Mult 1 1 σ τ q)).sub hd_suw).add hd_stw) hd_stu e
    have hlin2 := ft13_taylorCoeff4_combine hρ₁ 1
      (F := fun y => p1p1Mult 1 1 σ τ q * ft13SourceDefect h τ υ ω (p1p1Coord σ τ q) y -
        ft13SourceDefect h σ υ ω q y)
      (G := ft13SourceDefect h σ τ ω q)
      ((hd_tuw.const_mul (p1p1Mult 1 1 σ τ q)).sub hd_suw) hd_stw e
    have hlin3 := ft13_taylorCoeff4_combine hρ₁ (-1)
      (F := fun y => p1p1Mult 1 1 σ τ q * ft13SourceDefect h τ υ ω (p1p1Coord σ τ q) y)
      (G := ft13SourceDefect h σ υ ω q)
      (hd_tuw.const_mul (p1p1Mult 1 1 σ τ q)) hd_suw e
    have hlin4 := ft13_taylorCoeff4_combine hρ₁ (p1p1Mult 1 1 σ τ q)
      (differentiableOn_const (0 : ℂ)) hd_tuw e
    have h0_c : ft13TaylorCoeff4 (fun _ => (0 : ℂ)) e = 0 := by
      rw [ft13_taylorCoeff4_eq_cauchyCoeff4 (half_pos hρ₁) (half_lt_self hρ₁) (differentiableOn_const 0)]
      have hle := ft13_cauchyCoeff4_norm_le (M := 0) (half_pos hρ₁) (fun _ => (0 : ℂ)) e fun _ _ => by simp
      rw [zero_mul] at hle
      exact norm_le_zero_iff.mp hle
    simp only [zero_add] at hlin4
    rw [h0_c, zero_add] at hlin4
    simp only [p1p1CechDelta2, p1p1Read, ft13NormalPart, ft13_taylorPoly4_coeff, hdeg, ↓reduceIte]
    have hrew_sub : ∀ (A B : (Index → ℂ) → ℂ),
        (fun y => A y + (-1 : ℂ) * B y) = fun y => A y - B y := fun _ _ => funext fun _ => by ring
    have hrew_add1 : ∀ (A B : (Index → ℂ) → ℂ),
        (fun y => A y + (1 : ℂ) * B y) = fun y => A y + B y := fun _ _ => funext fun _ => by ring
    rw [hrew_sub] at hlin1 hlin3
    rw [hrew_add1] at hlin2
    rw [hlin1, hlin2, hlin3, hlin4] at hzero_coeff
    linear_combination hzero_coeff
  · simp [p1p1CechDelta2, p1p1Read, ft13NormalPart, ft13_taylorPoly4_coeff, hdeg]

private theorem ft13_normalPart_vanish_low [FT13FlatNormalHyp T_6_jet_amp_coeff_circle] [FT13FlatNormalHyp T_holo_circle_integral_differentiable] {δ R M : ℝ} (hδ : 0 < δ) (hR : 1 < R) (hM : 0 ≤ M)
    {h : K5Chart → K5Chart → K5Chart → P9Pt → ℂ}
    (hh : ∀ i j k, DifferentiableOn ℂ (h i j k) (ft13TripleTube δ R i j k))
    (hb : ∀ i j k, ∀ w ∈ ft13TripleTube δ R i j k, ‖h i j k w‖ ≤ M)
    (hcubic : ∀ i j k, h i j k ∈ k5CubicGauge (ft13TripleTube δ R i j k))
    (σ τ υ : P1P1Chart) {q : ℂ × ℂ} (hq : q ∈ p1p1Overlap3 R σ τ υ) {m : ℕ} (hm : m < 3) :
    ft13NormalPart m h σ τ υ q = 0 := by
  let ρ₁ : ℝ := δ / (1 + R)
  have hρ₁ : 0 < ρ₁ := by dsimp [ρ₁]; positivity
  have hρ₁_eq : (1 + R) * ρ₁ = δ := mul_div_cancel₀ δ (by positivity)
  let ρ : ℝ := ρ₁ / 2
  have hρ : 0 < ρ := half_pos hρ₁
  have hρ_lt : ρ < ρ₁ := half_lt_self hρ₁
  obtain ⟨_, _, htr⟩ := p1p1Overlap3_coord_mem hR hq
  have h0 : ft13FlatPt υ (p1p1Coord σ υ q) 0 ∈ ft13TripleTube δ R σ.swap τ.swap υ.swap := by
    refine ⟨ft13_flatPt_mem_tube hρ₁_eq.le υ _ htr.1.1 htr.2.1 0 (by simpa using hρ₁), ?_⟩
    rw [ft13_flatPt_coords]
    simpa only [Prod.swap_swap] using htr
  have hdef_eq : ft13SourceDefect h σ τ υ q =
      fun y => p1p1Mult 1 1 σ υ q * h σ.swap τ.swap υ.swap (ft13FlatPt υ (p1p1Coord σ υ q) y) :=
    funext fun y => ft13_sourceDefect_eq_on_overlap hR h σ τ υ hq y
  have hdiff := ft13_sourceDefect_slice_diff hR hρ₁_eq.le hh σ τ υ hq
  have hbd := ft13_sourceDefect_slice_bd hR hρ hρ_lt hρ₁_eq.le hb σ τ υ hq
  unfold ft13NormalPart
  rw [hdef_eq] at hdiff hbd ⊢
  exact ft13_taylorPoly4_vanish_low hρ hρ_lt (mul_nonneg (sq_nonneg R) hM) υ (p1p1Coord σ υ q)
    (p1p1Mult 1 1 σ υ q) (hcubic σ.swap τ.swap υ.swap) h0 hdiff hbd hm

@[expose] public section

theorem S_5_ft13_flat_normal_v1_v1
    (h_1 : T_5_flat_charts_cocycle)
    (h_2 : T_5_trial_ray_derivative)
    (h_3 : T_6_jet_amp_coeff_circle)
    (h_4 : T_holo_circle_integral_differentiable) :
    T_5_ft13_flat_normal_v1 := by
  have : FT13FlatNormalHyp T_5_flat_charts_cocycle := ⟨h_1⟩
  have : FT13FlatNormalHyp T_5_trial_ray_derivative := ⟨h_2⟩
  have : FT13FlatNormalHyp T_6_jet_amp_coeff_circle := ⟨h_3⟩
  have : FT13FlatNormalHyp T_holo_circle_integral_differentiable := ⟨h_4⟩
  exact ⟨
    ft13_cutPoint_norm_le,
    ft13_flatPt_cutPoint,
    ft13_flatPt_ray,
    ft13_flatPt_transition,
    ft13_cutPoint_transition,
    ft13_wNullFrame_transition,
    ft13_k5Multiplier_inv_eq_p1p1Mult,
    ft13_eval_rayInvariant_shift,
    ft13_flatPt_mem_tube,
    ft13_cutPoint_differentiable,
    ft13_isOpen_k5Tube,
    ft13_k5Multiplier_ne_zero,
    ft13_taylorCoeff4_eq_cauchyCoeff4,
    ft13_cauchyCoeff4_norm_le,
    ft13_taylorCoeff4_eval_poly,
    ft13_isOpen_tripleTube,
    ft13_tripleTube_mono,
    ft13_normalPart_hom,
    ft13_normalPart_props,
    ft13_normalPart_hasSum,
    ft13_normalPart_combine,
    ft13_normalPart_cocycle,
    ft13_normalPart_vanish_low⟩

end

end ProjectiveTwistorEinsteinGerms.Cards

end
