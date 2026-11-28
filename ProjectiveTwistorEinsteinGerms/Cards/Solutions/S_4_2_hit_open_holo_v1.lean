module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_open_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_implicit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix

theorem S_4_2_hit_open_holo_v1.other_ne_hat (a : Bool) : p1Other a ≠ p1Hat a := by
  cases a <;> simp [p1Hat, p1Other]

theorem S_4_2_hit_open_holo_v1.hat_or_other (a : Bool) (s : SpinIndex) :
    s = p1Hat a ∨ s = p1Other a := by
  cases a <;> fin_cases s <;> simp [p1Hat, p1Other]

theorem S_4_2_hit_open_holo_v1.hitBase_hat (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c w (p1Hat c.1, p1Hat c.2) = 0 := by
  simp [hitBase]

theorem S_4_2_hit_open_holo_v1.hitBase_eq (a b : Bool) (y : Point) (w : Fin 5 → ℂ)
    (hy : y (p1Hat a, p1Hat b) = 0) (h0 : w 0 = y (p1Other a, p1Hat b))
    (h1 : w 1 = y (p1Hat a, p1Other b)) (h2 : w 2 = y (p1Other a, p1Other b)) :
    hitBase (a, b) w = y := by
  have hna := S_4_2_hit_open_holo_v1.other_ne_hat a
  have hnb := S_4_2_hit_open_holo_v1.other_ne_hat b
  funext p
  obtain ⟨p₁, p₂⟩ := p
  rcases S_4_2_hit_open_holo_v1.hat_or_other a p₁ with e1 | e1 <;>
    rcases S_4_2_hit_open_holo_v1.hat_or_other b p₂ with e2 | e2 <;>
    subst e1 e2 <;> simp [hitBase, hna, hnb, Ne.symm hna, hy, h0, h1, h2]

theorem S_4_2_hit_open_holo_v1.nullDir_hat (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Hat c.2) = 1 := by
  simp [nullDir, p1Spinor]

theorem S_4_2_hit_open_holo_v1.nullDir_1 (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Other c.1, p1Hat c.2) = z.1 := by
  have h1 := S_4_2_hit_open_holo_v1.other_ne_hat c.1
  simp [nullDir, p1Spinor, h1]

theorem S_4_2_hit_open_holo_v1.nullDir_2 (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Other c.2) = z.2 := by
  have h2 := S_4_2_hit_open_holo_v1.other_ne_hat c.2
  simp [nullDir, p1Spinor, h2]

theorem S_4_2_hit_open_holo_v1.pair_frame (A M : Matrix Index Index ℂ) (u w : Point) :
    metricPair (Aᵀ * M * A) u w = metricPair M (A.mulVec u) (A.mulVec w) := by
  unfold metricPair
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem S_4_2_hit_open_holo_v1.det_ne (A M : Matrix Index Index ℂ) (h : Aᵀ * M * A = metric) :
    A.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hd
  exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero hd.symm

theorem S_4_2_hit_open_holo_v1.hitBase_diff (c : Bool × Bool) :
    Differentiable ℂ (hitBase c) := by
  intro w
  rw [differentiableAt_pi]
  intro p
  have hl : ∀ i : Fin 5, DifferentiableAt ℂ (fun w : Fin 5 → ℂ => w i) w :=
    fun i => differentiableAt_pi.mp differentiableAt_id i
  show DifferentiableAt ℂ (fun w : Fin 5 → ℂ =>
    if p = (p1Hat c.1, p1Hat c.2) then (0 : ℂ)
    else if p = (p1Other c.1, p1Hat c.2) then w 0
    else if p = (p1Hat c.1, p1Other c.2) then w 1 else w 2) w
  split_ifs
  · exact differentiableAt_const 0
  · exact hl 0
  · exact hl 1
  · exact hl 2

theorem S_4_2_hit_open_holo_v1.nullDir_diff (c : Bool × Bool) :
    Differentiable ℂ (fun w : Fin 5 → ℂ => nullDir c (w 3, w 4)) := by
  have hs : ∀ (a : Bool) (s : SpinIndex), Differentiable ℂ (fun ζ : ℂ => p1Spinor a ζ s) := by
    intro a s
    unfold p1Spinor
    split_ifs <;> fun_prop
  have hl : ∀ i : Fin 5, Differentiable ℂ (fun w : Fin 5 → ℂ => w i) :=
    fun i w => differentiableAt_pi.mp differentiableAt_id i
  intro w
  rw [differentiableAt_pi]
  intro p
  exact ((hs c.1 p.1 (w 3)).comp w (hl 3 w)).mul ((hs c.2 p.2 (w 4)).comp w (hl 4 w))

theorem S_4_2_hit_open_holo_v1.canonDir_diff (g : MetricField)
    (F : Point → Matrix Index Index ℂ) (R : ℝ) (hF : IsRadialFrameOn g R F) (c : Bool × Bool)
    (w : Fin 5 → ℂ) (hw : ‖hitBase c w‖ < R) : DifferentiableAt ℂ (canonDir F c) w := by
  have hfun : canonDir F c = fun w => (F (hitBase c w)).mulVec (nullDir c (w 3, w 4)) := rfl
  rw [hfun, differentiableAt_pi]
  intro m
  simp only [Matrix.mulVec, dotProduct]
  apply DifferentiableAt.fun_sum
  intro b _
  have h1 := ((hF.2 _ (mem_ball_zero_iff.mpr hw)).1 m b).differentiableAt.comp w
    (S_4_2_hit_open_holo_v1.hitBase_diff c w)
  have h2 := differentiableAt_pi.mp (S_4_2_hit_open_holo_v1.nullDir_diff c w) b
  exact h1.mul h2

/-- The chart point read off from a hit point `y` (on the hyperplane of `d`) and the frame
components `u` of the velocity there. -/
def S_4_2_hit_open_holo_v1.read (d : Bool × Bool) (y u : Point) : Fin 5 → ℂ :=
  ![y (p1Other d.1, p1Hat d.2), y (p1Hat d.1, p1Other d.2), y (p1Other d.1, p1Other d.2),
    u (p1Other d.1, p1Hat d.2) / u (p1Hat d.1, p1Hat d.2),
    u (p1Hat d.1, p1Other d.2) / u (p1Hat d.1, p1Hat d.2)]

theorem S_4_2_hit_open_holo_v1.read_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (d : Bool × Bool) (Y U : E → Point) (q : E) (hY : DifferentiableAt ℂ Y q)
    (hU : DifferentiableAt ℂ U q) (hne : U q (p1Hat d.1, p1Hat d.2) ≠ 0) :
    DifferentiableAt ℂ (fun q => S_4_2_hit_open_holo_v1.read d (Y q) (U q)) q := by
  have dY := differentiableAt_pi.mp hY
  have dU := differentiableAt_pi.mp hU
  have ddiv : ∀ p : Index, DifferentiableAt ℂ (fun q => U q p / U q (p1Hat d.1, p1Hat d.2)) q := by
    intro p
    have h := (dU p).mul ((dU (p1Hat d.1, p1Hat d.2)).inv hne)
    have heq : (fun q => U q p / U q (p1Hat d.1, p1Hat d.2)) =
        (fun q => U q p) * (fun q => U q (p1Hat d.1, p1Hat d.2))⁻¹ := by
      funext q
      simp [div_eq_mul_inv]
    rw [heq]
    exact h
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · exact dY (p1Other d.1, p1Hat d.2)
  · exact dY (p1Hat d.1, p1Other d.2)
  · exact dY (p1Other d.1, p1Other d.2)
  · exact ddiv (p1Other d.1, p1Hat d.2)
  · exact ddiv (p1Hat d.1, p1Other d.2)

theorem S_4_2_hit_open_holo_v1.hitBase_0 (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c w (p1Other c.1, p1Hat c.2) = w 0 := by
  have h1 := S_4_2_hit_open_holo_v1.other_ne_hat c.1
  simp [hitBase, h1]

theorem S_4_2_hit_open_holo_v1.hitBase_1 (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c w (p1Hat c.1, p1Other c.2) = w 1 := by
  have h1 := S_4_2_hit_open_holo_v1.other_ne_hat c.1
  have h2 := S_4_2_hit_open_holo_v1.other_ne_hat c.2
  simp [hitBase, h2, Ne.symm h1]

theorem S_4_2_hit_open_holo_v1.hitBase_2 (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c w (p1Other c.1, p1Other c.2) = w 2 := by
  have h1 := S_4_2_hit_open_holo_v1.other_ne_hat c.1
  have h2 := S_4_2_hit_open_holo_v1.other_ne_hat c.2
  simp [hitBase, h1, h2]

/-- Reading back the chart point of a hit: free coordinates of the hit point and direction
ratios of `s · nullDir d z`. -/
theorem S_4_2_hit_open_holo_v1.read_hit (d : Bool × Bool) (w : Fin 5 → ℂ) (s : ℂ) (hs : s ≠ 0) :
    S_4_2_hit_open_holo_v1.read d (hitBase d w) (s • nullDir d (w 3, w 4)) = w := by
  funext k
  fin_cases k
  · exact S_4_2_hit_open_holo_v1.hitBase_0 d w
  · exact S_4_2_hit_open_holo_v1.hitBase_1 d w
  · exact S_4_2_hit_open_holo_v1.hitBase_2 d w
  · show (s • nullDir d (w 3, w 4)) (p1Other d.1, p1Hat d.2) /
      (s • nullDir d (w 3, w 4)) (p1Hat d.1, p1Hat d.2) = w 3
    rw [Pi.smul_apply, Pi.smul_apply, S_4_2_hit_open_holo_v1.nullDir_1,
      S_4_2_hit_open_holo_v1.nullDir_hat, smul_eq_mul, smul_eq_mul, mul_one,
      mul_div_cancel_left₀ _ hs]
  · show (s • nullDir d (w 3, w 4)) (p1Hat d.1, p1Other d.2) /
      (s • nullDir d (w 3, w 4)) (p1Hat d.1, p1Hat d.2) = w 4
    rw [Pi.smul_apply, Pi.smul_apply, S_4_2_hit_open_holo_v1.nullDir_2,
      S_4_2_hit_open_holo_v1.nullDir_hat, smul_eq_mul, smul_eq_mul, mul_one,
      mul_div_cancel_left₀ _ hs]

/-- The chart direction of a read-off chart point. -/
theorem S_4_2_hit_open_holo_v1.canonDir_read (F : Point → Matrix Index Index ℂ) (d : Bool × Bool)
    (y u : Point) (h : hitBase d (S_4_2_hit_open_holo_v1.read d y u) = y) :
    canonDir F d (S_4_2_hit_open_holo_v1.read d y u) =
      (F y).mulVec (nullDir d (u (p1Other d.1, p1Hat d.2) / u (p1Hat d.1, p1Hat d.2),
        u (p1Hat d.1, p1Other d.2) / u (p1Hat d.1, p1Hat d.2))) :=
  congrArg (fun y' => (F y').mulVec (nullDir d (S_4_2_hit_open_holo_v1.read d y u 3,
    S_4_2_hit_open_holo_v1.read d y u 4))) h

theorem S_4_2_hit_open_holo_v1 (hE : T_4_2_hit_estimates) (hHI : T_4_2_hit_implicit)
    (hN : T_4_2_null_readout) : T_4_2_hit_open_holo := by
  unfold T_4_2_hit_open_holo
  intro g F γ ρ₀ R K T r Tm ι e φ hD _hr hrR _h3r hTm hφ i j
  have hE' := hE
  unfold T_4_2_hit_estimates at hE'
  obtain ⟨hE1, -, hE3⟩ := hE' g F γ ρ₀ R K T hD
  have hN' := hN
  unfold T_4_2_null_readout at hN'
  obtain ⟨hnull, hread⟩ := hN'
  have hHI' := hHI
  unfold T_4_2_hit_implicit at hHI'
  obtain ⟨-, -, -, -, -, hF, -, -, -, hγa, -, hvel, -⟩ := hD
  have hφij : ∀ w ∈ hitOverlap F γ Tm r (e i) (e j), φ i j w ∈ canonChart r (e j) ∧
      ∃ s τ : ℂ,
        canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w) s τ ∧
        ∀ (w' : Fin 5 → ℂ) (s' τ' : ℂ), w' ∈ canonChart r (e j) →
          canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) w' s' τ' →
            w' = φ i j w ∧ τ' = τ := hφ i j
  clear hφ
  generalize φ i j = f at hφij ⊢
  generalize e i = c at hφij ⊢
  generalize e j = d at hφij ⊢
  have hderiv : ∀ (x' k' : Point) (t' : ℂ), ((x', k', t') : Point × Point × ℂ) ∈ flowDom R K T →
      HasDerivAt (γ x' k') (fderiv ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
        (x', k', t') ((0 : Point), (0 : Point), (1 : ℂ))) t' := by
    intro x' k' t' hq
    exact (hγa _ hq).differentiableAt.hasFDerivAt.comp_hasDerivAt t'
      ((hasDerivAt_const t' x').prodMk ((hasDerivAt_const t' k').prodMk (hasDerivAt_id t')))
  have hUo : IsOpen (canonChart r c) := by
    unfold canonChart
    exact (isOpen_lt (continuous_norm.comp (S_4_2_hit_open_holo_v1.hitBase_diff c).continuous)
      continuous_const).inter ((isOpen_lt (continuous_norm.comp (continuous_apply 3))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const))
  have hinU : ∀ w ∈ canonChart r c, ‖hitBase c w‖ < R ∧ ‖canonDir F c w‖ < K := by
    intro w hw
    obtain ⟨h1, h3, h4⟩ := hw
    have h1R : ‖hitBase c w‖ < R := lt_of_lt_of_le h1 hrR
    exact ⟨h1R, (hE1 c w h1R h3 h4).2.2⟩
  -- the main local statement
  have key : ∀ w₀ ∈ hitOverlap F γ Tm r c d, ∃ Ψ : (Fin 5 → ℂ) → (Fin 5 → ℂ),
      DifferentiableAt ℂ Ψ w₀ ∧
      ∀ᶠ w in 𝓝 w₀, w ∈ hitOverlap F γ Tm r c d ∧ f w = Ψ w := by
    intro w₀ hw₀
    have hw₀' := hw₀
    obtain ⟨hw0U, -⟩ := hw₀'
    obtain ⟨hw1U, s₀, τ₀, hhit0, -⟩ := hφij w₀ hw₀
    obtain ⟨-, hs₀, -, hkp0⟩ := hE3 r Tm hrR hTm c d w₀ (f w₀) s₀ τ₀ hw0U hw1U hhit0
    obtain ⟨hτ₀, hpos0, hvel0⟩ := hhit0
    have hτ₀T : ‖τ₀‖ < T := lt_of_lt_of_le hτ₀ hTm
    have hs0 : s₀ ≠ 0 := by
      intro h
      rw [h, norm_zero] at hs₀
      norm_num at hs₀
    obtain ⟨T', hT'⟩ : ∃ T' : ℝ, T' = T - ‖τ₀‖ := ⟨_, rfl⟩
    have hT'pos : 0 < T' := by rw [hT']; linarith
    have hK0 := hinU w₀ hw0U
    have dK0 := S_4_2_hit_open_holo_v1.canonDir_diff g F R hF c w₀ hK0.1
    have hΦ0 : γ (hitBase c w₀) (canonDir F c w₀) (τ₀ + 0) (p1Hat d.1, p1Hat d.2) = 0 := by
      rw [add_zero, hpos0, S_4_2_hit_open_holo_v1.hitBase_hat]
    have hm00 : ((hitBase c w₀, canonDir F c w₀, τ₀ + 0) : Point × Point × ℂ) ∈
        flowDom R K T := ⟨hK0.1, hK0.2, by rw [add_zero]; exact hτ₀T⟩
    have hΦc : ContinuousAt (fun w =>
        γ (hitBase c w) (canonDir F c w) (τ₀ + 0) (p1Hat d.1, p1Hat d.2)) w₀ := by
      have h1 := (hγa _ hm00).continuousAt.comp (x := w₀)
        (f := fun w => ((hitBase c w, canonDir F c w, τ₀ + 0) : Point × Point × ℂ))
        ((S_4_2_hit_open_holo_v1.hitBase_diff c w₀).continuousAt.prodMk
          (dK0.continuousAt.prodMk continuousAt_const))
      exact ((continuous_apply (p1Hat d.1, p1Hat d.2)).continuousAt).comp h1
    have hac : ContinuousAt (fun w => ‖canonDir F c w (p1Hat d.1, p1Hat d.2)‖) w₀ :=
      continuous_norm.continuousAt.comp
        (((continuous_apply (p1Hat d.1, p1Hat d.2)).continuousAt).comp dK0.continuousAt)
    have e1 : ∀ᶠ w in 𝓝 w₀, w ∈ canonChart r c := hUo.mem_nhds hw0U
    have e2 : ∀ᶠ w in 𝓝 w₀, 1 / 10 < ‖canonDir F c w (p1Hat d.1, p1Hat d.2)‖ :=
      hac.tendsto.eventually_mem (Ioi_mem_nhds
        (show (1 : ℝ) / 10 < ‖canonDir F c w₀ (p1Hat d.1, p1Hat d.2)‖ by linarith))
    have e3 : ∀ᶠ w in 𝓝 w₀,
        2 * ‖γ (hitBase c w) (canonDir F c w) (τ₀ + 0) (p1Hat d.1, p1Hat d.2)‖ <
          ‖canonDir F c w (p1Hat d.1, p1Hat d.2)‖ * T' := by
      have hcont : ContinuousAt (fun w => ‖canonDir F c w (p1Hat d.1, p1Hat d.2)‖ * T' -
          2 * ‖γ (hitBase c w) (canonDir F c w) (τ₀ + 0) (p1Hat d.1, p1Hat d.2)‖) w₀ :=
        (hac.mul continuousAt_const).sub
          (continuousAt_const.mul (continuous_norm.continuousAt.comp hΦc))
      have hpos : (0 : ℝ) < ‖canonDir F c w₀ (p1Hat d.1, p1Hat d.2)‖ * T' -
          2 * ‖γ (hitBase c w₀) (canonDir F c w₀) (τ₀ + 0) (p1Hat d.1, p1Hat d.2)‖ := by
        rw [hΦ0, norm_zero, mul_zero, sub_zero]
        exact mul_pos (by linarith) hT'pos
      filter_upwards [hcont.tendsto.eventually_mem (Ioi_mem_nhds hpos)] with w hw
      have h : 0 < ‖canonDir F c w (p1Hat d.1, p1Hat d.2)‖ * T' -
          2 * ‖γ (hitBase c w) (canonDir F c w) (τ₀ + 0) (p1Hat d.1, p1Hat d.2)‖ := hw
      linarith
    obtain ⟨W, hWP, hWo, hw₀W⟩ := _root_.eventually_nhds_iff.mp (e1.and (e2.and e3))
    -- the hit time near `w₀`
    have hτT : ∀ t : ℂ, ‖t‖ < T' → ‖τ₀ + t‖ < T := by
      intro t ht
      calc ‖τ₀ + t‖ ≤ ‖τ₀‖ + ‖t‖ := norm_add_le _ _
        _ < T := by linarith
    have hdiffΦ : ∀ q ∈ W, ∀ t : ℂ, ‖t‖ < T' → DifferentiableAt ℂ
        (fun z : (Fin 5 → ℂ) × ℂ =>
          γ (hitBase c z.1) (canonDir F c z.1) (τ₀ + z.2) (p1Hat d.1, p1Hat d.2)) (q, t) := by
      intro q hq t ht
      obtain ⟨hqU, -, -⟩ := hWP q hq
      obtain ⟨hqR, hqK⟩ := hinU q hqU
      have hm : ((hitBase c q, canonDir F c q, τ₀ + t) : Point × Point × ℂ) ∈ flowDom R K T :=
        ⟨hqR, hqK, hτT t ht⟩
      have d1 : DifferentiableAt ℂ (fun z : (Fin 5 → ℂ) × ℂ => hitBase c z.1) (q, t) := by
        have h := ((S_4_2_hit_open_holo_v1.hitBase_diff c).comp
          (differentiable_fst (𝕜 := ℂ) (E := Fin 5 → ℂ) (F := ℂ))) (q, t)
        exact h
      have d2 : DifferentiableAt ℂ (fun z : (Fin 5 → ℂ) × ℂ => canonDir F c z.1) (q, t) := by
        have hc := S_4_2_hit_open_holo_v1.canonDir_diff g F R hF c q hqR
        have hf : DifferentiableAt ℂ (fun z : (Fin 5 → ℂ) × ℂ => z.1) (q, t) :=
          differentiableAt_fst
        have h := hc.comp (q, t) hf
        exact h
      have d3 : DifferentiableAt ℂ (fun z : (Fin 5 → ℂ) × ℂ => τ₀ + z.2) (q, t) :=
        (differentiableAt_const τ₀).add differentiableAt_snd
      have hin : DifferentiableAt ℂ (fun z : (Fin 5 → ℂ) × ℂ =>
          ((hitBase c z.1, canonDir F c z.1, τ₀ + z.2) : Point × Point × ℂ)) (q, t) :=
        d1.prodMk (d2.prodMk d3)
      have h0 : DifferentiableAt ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
          (hitBase c q, canonDir F c q, τ₀ + t) := (hγa _ hm).differentiableAt
      have h1 := h0.comp (q, t) hin
      exact (differentiableAt_pi.mp h1) (p1Hat d.1, p1Hat d.2)
    have hdΦ : ∀ q ∈ W, ∀ t : ℂ, ‖t‖ < T' →
        HasDerivAt (fun s => γ (hitBase c q) (canonDir F c q) (τ₀ + s) (p1Hat d.1, p1Hat d.2))
          (deriv (γ (hitBase c q) (canonDir F c q)) (τ₀ + t) (p1Hat d.1, p1Hat d.2)) t := by
      intro q hq t ht
      obtain ⟨hqU, -, -⟩ := hWP q hq
      obtain ⟨hqR, hqK⟩ := hinU q hqU
      have h1 : HasDerivAt (γ (hitBase c q) (canonDir F c q))
          (deriv (γ (hitBase c q) (canonDir F c q)) (τ₀ + t)) (τ₀ + t) :=
        (hderiv _ _ _ ⟨hqR, hqK, hτT t ht⟩).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun s : ℂ => τ₀ + s) 1 t := (hasDerivAt_id' t).const_add τ₀
      have h3 := h1.scomp t h2
      rw [one_smul] at h3
      exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ)
        (p1Hat d.1, p1Hat d.2)).hasFDerivAt.comp_hasDerivAt t h3
    have hbound : ∀ q ∈ W, ∀ t : ℂ, ‖t‖ < T' →
        ‖deriv (fun s => γ (hitBase c q) (canonDir F c q) (τ₀ + s) (p1Hat d.1, p1Hat d.2)) t -
          canonDir F c q (p1Hat d.1, p1Hat d.2)‖ ≤
          ‖canonDir F c q (p1Hat d.1, p1Hat d.2)‖ / 2 := by
      intro q hq t ht
      obtain ⟨hqU, hq2, -⟩ := hWP q hq
      obtain ⟨hqR, hqK⟩ := hinU q hqU
      rw [(hdΦ q hq t ht).deriv]
      have h1 := (norm_le_pi_norm (deriv (γ (hitBase c q) (canonDir F c q)) (τ₀ + t) -
        canonDir F c q) (p1Hat d.1, p1Hat d.2)).trans (hvel _ _ _ hqR hqK (hτT t ht)).1
      rw [Pi.sub_apply] at h1
      linarith
    obtain ⟨τt, hτd, hτt⟩ := (hHI' (Fin 5 → ℂ) W
      (fun z : (Fin 5 → ℂ) × ℂ =>
        γ (hitBase c z.1) (canonDir F c z.1) (τ₀ + z.2) (p1Hat d.1, p1Hat d.2))
      (fun q => canonDir F c q (p1Hat d.1, p1Hat d.2)) T' (1 / 10)
      hWo (by norm_num) hdiffΦ (fun q hq => (hWP q hq).2.1.le) hbound).2
      (fun q hq => (hWP q hq).2.2)
    have hτt0 : τt w₀ = 0 := by
      have h := (hτt w₀ hw₀W).1
      have h' : ‖τt w₀‖ ≤ 2 * ‖γ (hitBase c w₀) (canonDir F c w₀) (τ₀ + 0)
          (p1Hat d.1, p1Hat d.2)‖ / ‖canonDir F c w₀ (p1Hat d.1, p1Hat d.2)‖ := h
      rw [hΦ0, norm_zero, mul_zero, zero_div] at h'
      exact norm_le_zero_iff.mp h'
    -- the hit data near `w₀`
    have dτ : DifferentiableAt ℂ τt w₀ := hτd.differentiableAt (hWo.mem_nhds hw₀W)
    have dtt : DifferentiableAt ℂ (fun w => τ₀ + τt w) w₀ := (differentiableAt_const τ₀).add dτ
    have hm0 : ((hitBase c w₀, canonDir F c w₀, τ₀ + τt w₀) : Point × Point × ℂ) ∈
        flowDom R K T := ⟨hK0.1, hK0.2, by rw [hτt0, add_zero]; exact hτ₀T⟩
    have dinner : DifferentiableAt ℂ (fun w =>
        ((hitBase c w, canonDir F c w, τ₀ + τt w) : Point × Point × ℂ)) w₀ :=
      (S_4_2_hit_open_holo_v1.hitBase_diff c w₀).prodMk (dK0.prodMk dtt)
    have dγ0 : DifferentiableAt ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
        (hitBase c w₀, canonDir F c w₀, τ₀ + τt w₀) := (hγa _ hm0).differentiableAt
    have dy : DifferentiableAt ℂ (fun w => γ (hitBase c w) (canonDir F c w) (τ₀ + τt w)) w₀ := by
      have h := dγ0.comp w₀ dinner
      exact h
    have htc : ∀ᶠ w in 𝓝 w₀, ‖τ₀ + τt w‖ < Tm :=
      (continuous_norm.continuousAt.comp dtt.continuousAt).tendsto.eventually_mem
        (Iio_mem_nhds (show ‖τ₀ + τt w₀‖ < Tm by rw [hτt0, add_zero]; exact hτ₀))
    have dve : DifferentiableAt ℂ
        (fun w => deriv (γ (hitBase c w) (canonDir F c w)) (τ₀ + τt w)) w₀ := by
      have hf0 : DifferentiableAt ℂ (fderiv ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2))
          (hitBase c w₀, canonDir F c w₀, τ₀ + τt w₀) := (hγa.fderiv _ hm0).differentiableAt
      have h0 := hf0.comp w₀ dinner
      have h1 := (ContinuousLinearMap.apply ℂ Point
          ((0 : Point), (0 : Point), (1 : ℂ))).differentiableAt.comp w₀ h0
      apply h1.congr_of_eventuallyEq
      filter_upwards [hWo.mem_nhds hw₀W, htc] with w hw hwt
      obtain ⟨hwU, -, -⟩ := hWP w hw
      obtain ⟨hwR, hwK⟩ := hinU w hwU
      exact (hderiv _ _ _ ⟨hwR, hwK, lt_of_lt_of_le hwt hTm⟩).deriv
    -- the hit point and the frame components of the velocity at `w₀`
    have hy0 : γ (hitBase c w₀) (canonDir F c w₀) (τ₀ + τt w₀) = hitBase d (f w₀) := by
      rw [hτt0, add_zero, hpos0]
    have hw1U' := hw1U
    obtain ⟨hw1r, hw13, hw14⟩ := hw1U'
    have hy0R : ‖hitBase d (f w₀)‖ < R := lt_of_lt_of_le hw1r hrR
    have hFy0 := hF.2 _ (mem_ball_zero_iff.mpr hy0R)
    have hdet0 : (F (hitBase d (f w₀))).det ≠ 0 := S_4_2_hit_open_holo_v1.det_ne _ _ hFy0.2.1
    have hA : ∀ m' b' : Index, AnalyticAt ℂ (fun y => F y m' b')
        (γ (hitBase c w₀) (canonDir F c w₀) (τ₀ + τt w₀)) := by
      rw [hy0]
      exact hFy0.1
    have hdet' : (F (γ (hitBase c w₀) (canonDir F c w₀) (τ₀ + τt w₀))).det ≠ 0 := by
      rw [hy0]
      exact hdet0
    have du : DifferentiableAt ℂ (fun w =>
        ((F (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w)))⁻¹).mulVec
          (deriv (γ (hitBase c w) (canonDir F c w)) (τ₀ + τt w))) w₀ := by
      rw [differentiableAt_pi]
      intro m
      simp only [Matrix.mulVec, dotProduct]
      apply DifferentiableAt.fun_sum
      intro b _
      exact ((AnalyticMatrixInverse.analyticAt_inverse_component F hA hdet' m b
        ).differentiableAt.comp w₀ dy).mul (differentiableAt_pi.mp dve b)
    have hu0 : ((F (γ (hitBase c w₀) (canonDir F c w₀) (τ₀ + τt w₀)))⁻¹).mulVec
        (deriv (γ (hitBase c w₀) (canonDir F c w₀)) (τ₀ + τt w₀)) =
        s₀ • nullDir d (f w₀ 3, f w₀ 4) := by
      rw [hy0, hτt0, add_zero, hvel0]
      unfold canonDir hitDir
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet0), Matrix.one_mulVec]
    have hup0 : ((F (γ (hitBase c w₀) (canonDir F c w₀) (τ₀ + τt w₀)))⁻¹).mulVec
        (deriv (γ (hitBase c w₀) (canonDir F c w₀)) (τ₀ + τt w₀)) (p1Hat d.1, p1Hat d.2) = s₀ := by
      rw [hu0, Pi.smul_apply, S_4_2_hit_open_holo_v1.nullDir_hat, smul_eq_mul, mul_one]
    have dΨ := S_4_2_hit_open_holo_v1.read_diff d _ _ w₀ dy du
      (by simp only [hup0]; exact hs0)
    have hΨ0 : S_4_2_hit_open_holo_v1.read d (γ (hitBase c w₀) (canonDir F c w₀) (τ₀ + τt w₀))
        (((F (γ (hitBase c w₀) (canonDir F c w₀) (τ₀ + τt w₀)))⁻¹).mulVec
          (deriv (γ (hitBase c w₀) (canonDir F c w₀)) (τ₀ + τt w₀))) = f w₀ := by
      rw [hu0, hy0]
      exact S_4_2_hit_open_holo_v1.read_hit d (f w₀) s₀ hs0
    refine ⟨_, dΨ, ?_⟩
    -- the conditions near `w₀`
    have cΨ := dΨ.continuousAt
    have f3 : ∀ᶠ w in 𝓝 w₀, ‖γ (hitBase c w) (canonDir F c w) (τ₀ + τt w)‖ < r :=
      (continuous_norm.continuousAt.comp dy.continuousAt).tendsto.eventually_mem
        (Iio_mem_nhds (show ‖γ (hitBase c w₀) (canonDir F c w₀) (τ₀ + τt w₀)‖ < r by
          rw [hy0]; exact hw1r))
    have f4 : ∀ᶠ w in 𝓝 w₀, ‖S_4_2_hit_open_holo_v1.read d
        (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w))
        (((F (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w)))⁻¹).mulVec
          (deriv (γ (hitBase c w) (canonDir F c w)) (τ₀ + τt w))) 3‖ < 2 :=
      (continuous_norm.continuousAt.comp ((continuous_apply 3).continuousAt.comp cΨ)
        ).tendsto.eventually_mem
        (Iio_mem_nhds (by simp only [Function.comp_apply, hΨ0]; exact hw13))
    have f5 : ∀ᶠ w in 𝓝 w₀, ‖S_4_2_hit_open_holo_v1.read d
        (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w))
        (((F (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w)))⁻¹).mulVec
          (deriv (γ (hitBase c w) (canonDir F c w)) (τ₀ + τt w))) 4‖ < 2 :=
      (continuous_norm.continuousAt.comp ((continuous_apply 4).continuousAt.comp cΨ)
        ).tendsto.eventually_mem
        (Iio_mem_nhds (by simp only [Function.comp_apply, hΨ0]; exact hw14))
    have f6 : ∀ᶠ w in 𝓝 w₀, ((F (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w)))⁻¹).mulVec
        (deriv (γ (hitBase c w) (canonDir F c w)) (τ₀ + τt w)) (p1Hat d.1, p1Hat d.2) ≠ 0 :=
      (((continuous_apply (p1Hat d.1, p1Hat d.2)).continuousAt).comp du.continuousAt).eventually_ne
        (by simp only [Function.comp_apply, hup0]; exact hs0)
    filter_upwards [hWo.mem_nhds hw₀W, htc, f3, f4, f5, f6] with w hwW htw hyw h3w h4w huw
    obtain ⟨hwU, -, -⟩ := hWP w hwW
    obtain ⟨hwR, hwK⟩ := hinU w hwU
    have htT : ‖τ₀ + τt w‖ < T := lt_of_lt_of_le htw hTm
    have hyp0 : γ (hitBase c w) (canonDir F c w) (τ₀ + τt w) (p1Hat d.1, p1Hat d.2) = 0 :=
      (hτt w hwW).2
    have hbase : hitBase d (S_4_2_hit_open_holo_v1.read d
        (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w))
        (((F (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w)))⁻¹).mulVec
          (deriv (γ (hitBase c w) (canonDir F c w)) (τ₀ + τt w)))) =
        γ (hitBase c w) (canonDir F c w) (τ₀ + τt w) :=
      S_4_2_hit_open_holo_v1.hitBase_eq d.1 d.2 _ _ hyp0 rfl rfl rfl
    have hyR : ‖γ (hitBase c w) (canonDir F c w) (τ₀ + τt w)‖ < R := lt_of_lt_of_le hyw hrR
    have hFy := hF.2 _ (mem_ball_zero_iff.mpr hyR)
    have hFx := hF.2 _ (mem_ball_zero_iff.mpr hwR)
    have hdet : (F (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w))).det ≠ 0 :=
      S_4_2_hit_open_holo_v1.det_ne _ _ hFy.2.1
    have hFv : (F (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w))).mulVec
        (((F (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w)))⁻¹).mulVec
          (deriv (γ (hitBase c w) (canonDir F c w)) (τ₀ + τt w))) =
        deriv (γ (hitBase c w) (canonDir F c w)) (τ₀ + τt w) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    have hnl : metricPair metric
        (((F (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w)))⁻¹).mulVec
          (deriv (γ (hitBase c w) (canonDir F c w)) (τ₀ + τt w)))
        (((F (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w)))⁻¹).mulVec
          (deriv (γ (hitBase c w) (canonDir F c w)) (τ₀ + τt w))) = 0 := by
      rw [← hFy.2.1, S_4_2_hit_open_holo_v1.pair_frame, hFv, (hvel _ _ _ hwR hwK htT).2]
      show metricPair (g (hitBase c w)) ((F (hitBase c w)).mulVec (nullDir c (w 3, w 4)))
        ((F (hitBase c w)).mulVec (nullDir c (w 3, w 4))) = 0
      rw [← S_4_2_hit_open_holo_v1.pair_frame, hFx.2.1]
      exact hnull c (w 3, w 4)
    have hrd := hread d _ hnl huw
    have hhit : canonHitAt F γ Tm (hitBase c w) (canonDir F c w) d
        (S_4_2_hit_open_holo_v1.read d (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w))
          (((F (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w)))⁻¹).mulVec
            (deriv (γ (hitBase c w) (canonDir F c w)) (τ₀ + τt w))))
        (((F (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w)))⁻¹).mulVec
          (deriv (γ (hitBase c w) (canonDir F c w)) (τ₀ + τt w)) (p1Hat d.1, p1Hat d.2))
        (τ₀ + τt w) := by
      refine ⟨htw, hbase.symm, ?_⟩
      rw [S_4_2_hit_open_holo_v1.canonDir_read F d _ _ hbase, ← Matrix.mulVec_smul, ← hrd, hFv]
    have hΨU : S_4_2_hit_open_holo_v1.read d (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w))
        (((F (γ (hitBase c w) (canonDir F c w) (τ₀ + τt w)))⁻¹).mulVec
          (deriv (γ (hitBase c w) (canonDir F c w)) (τ₀ + τt w))) ∈ canonChart r d :=
      ⟨by rw [hbase]; exact hyw, h3w, h4w⟩
    have hwO : w ∈ hitOverlap F γ Tm r c d := ⟨hwU, _, hΨU, _, _, hhit⟩
    obtain ⟨-, _, _, -, huniq⟩ := hφij w hwO
    exact ⟨hwO, ((huniq _ _ _ hΨU hhit).1).symm⟩
  refine ⟨?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro w₀ hw₀
    obtain ⟨Ψ, -, hev⟩ := key w₀ hw₀
    filter_upwards [hev] with w hw
    exact hw.1
  · intro w₀ hw₀
    obtain ⟨Ψ, dΨ, hev⟩ := key w₀ hw₀
    exact (dΨ.congr_of_eventuallyEq (hev.mono fun w hw => hw.2)).differentiableWithinAt

end ProjectiveTwistorEinsteinGerms.Cards
