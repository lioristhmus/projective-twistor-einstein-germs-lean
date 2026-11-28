module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_nondeg
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_form_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped BigOperators Matrix

theorem S_4_2_hilbert_nondeg_v1.other_ne_hat (a : Bool) : p1Other a ≠ p1Hat a := by
  cases a <;> simp [p1Hat, p1Other]

theorem S_4_2_hilbert_nondeg_v1.hat_or_other (a : Bool) (s : SpinIndex) :
    s = p1Hat a ∨ s = p1Other a := by
  cases a <;> fin_cases s <;> simp [p1Hat, p1Other]

/-- Every index is one of the four hat/other indices of the chart. -/
theorem S_4_2_hilbert_nondeg_v1.idx_cases (c : Bool × Bool) (p : Index) :
    p = (p1Hat c.1, p1Hat c.2) ∨ p = (p1Other c.1, p1Hat c.2) ∨
      p = (p1Hat c.1, p1Other c.2) ∨ p = (p1Other c.1, p1Other c.2) := by
  obtain ⟨p₁, p₂⟩ := p
  rcases S_4_2_hilbert_nondeg_v1.hat_or_other c.1 p₁ with h1 | h1 <;>
    rcases S_4_2_hilbert_nondeg_v1.hat_or_other c.2 p₂ with h2 | h2 <;>
    simp [h1, h2]

/-- The sign of the fixed metric in hat/other coordinates. -/
def S_4_2_hilbert_nondeg_v1.sgn (c : Bool × Bool) : ℂ := if c.1 = c.2 then 1 else -1

theorem S_4_2_hilbert_nondeg_v1.sgn_ne (c : Bool × Bool) : S_4_2_hilbert_nondeg_v1.sgn c ≠ 0 := by
  unfold S_4_2_hilbert_nondeg_v1.sgn
  split_ifs <;> norm_num

/-- The fixed metric in the hat/other coordinates of the chart `c`. -/
theorem S_4_2_hilbert_nondeg_v1.eta_hat (c : Bool × Bool) (u x : Point) :
    metricPair metric u x = S_4_2_hilbert_nondeg_v1.sgn c *
      (u (p1Hat c.1, p1Hat c.2) * x (p1Other c.1, p1Other c.2) +
        u (p1Other c.1, p1Other c.2) * x (p1Hat c.1, p1Hat c.2) -
        u (p1Other c.1, p1Hat c.2) * x (p1Hat c.1, p1Other c.2) -
        u (p1Hat c.1, p1Other c.2) * x (p1Other c.1, p1Hat c.2)) := by
  obtain ⟨a, b⟩ := c
  cases a <;> cases b <;>
    simp [metricPair, dotProduct, Matrix.mulVec, metric, epsilonLower, Fintype.sum_prod_type,
      Fin.sum_univ_two, p1Hat, p1Other, S_4_2_hilbert_nondeg_v1.sgn] <;> ring

/-- The derivative of the chart null direction in the direction `(a, b)` of `(z₁, z₂)`. -/
def S_4_2_hilbert_nondeg_v1.Dn (c : Bool × Bool) (z : ℂ × ℂ) (a b : ℂ) : Point := fun p =>
  if p = (p1Other c.1, p1Hat c.2) then a
  else if p = (p1Hat c.1, p1Other c.2) then b
  else if p = (p1Other c.1, p1Other c.2) then a * z.2 + b * z.1 else 0

theorem S_4_2_hilbert_nondeg_v1.Dn_comp (c : Bool × Bool) (z : ℂ × ℂ) (a b : ℂ) :
    S_4_2_hilbert_nondeg_v1.Dn c z a b (p1Hat c.1, p1Hat c.2) = 0 ∧
    S_4_2_hilbert_nondeg_v1.Dn c z a b (p1Other c.1, p1Hat c.2) = a ∧
    S_4_2_hilbert_nondeg_v1.Dn c z a b (p1Hat c.1, p1Other c.2) = b ∧
    S_4_2_hilbert_nondeg_v1.Dn c z a b (p1Other c.1, p1Other c.2) = a * z.2 + b * z.1 := by
  have h1 := S_4_2_hilbert_nondeg_v1.other_ne_hat c.1
  have h2 := S_4_2_hilbert_nondeg_v1.other_ne_hat c.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [S_4_2_hilbert_nondeg_v1.Dn, h1, h2, Ne.symm h1, Ne.symm h2]

theorem S_4_2_hilbert_nondeg_v1.n_comp (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Hat c.2) = 1 ∧ nullDir c z (p1Other c.1, p1Hat c.2) = z.1 ∧
    nullDir c z (p1Hat c.1, p1Other c.2) = z.2 ∧
    nullDir c z (p1Other c.1, p1Other c.2) = z.1 * z.2 := by
  have h1 := S_4_2_hilbert_nondeg_v1.other_ne_hat c.1
  have h2 := S_4_2_hilbert_nondeg_v1.other_ne_hat c.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [nullDir, p1Spinor, h1, h2]

/-- The fixed-metric pairings of the null direction and its derivatives. -/
theorem S_4_2_hilbert_nondeg_v1.pairings (c : Bool × Bool) (z : ℂ × ℂ) (a b : ℂ) :
    metricPair metric (S_4_2_hilbert_nondeg_v1.Dn c z a b) (S_4_2_hilbert_nondeg_v1.Dn c z 1 0) =
      -(S_4_2_hilbert_nondeg_v1.sgn c) * b ∧
    metricPair metric (S_4_2_hilbert_nondeg_v1.Dn c z a b) (S_4_2_hilbert_nondeg_v1.Dn c z 0 1) =
      -(S_4_2_hilbert_nondeg_v1.sgn c) * a ∧
    metricPair metric (S_4_2_hilbert_nondeg_v1.Dn c z a b) (nullDir c z) = 0 ∧
    metricPair metric (nullDir c z) (S_4_2_hilbert_nondeg_v1.Dn c z a b) = 0 ∧
    metricPair metric (nullDir c z) (nullDir c z) = 0 := by
  obtain ⟨d0, d1, d2, d3⟩ := S_4_2_hilbert_nondeg_v1.Dn_comp c z a b
  obtain ⟨e0, e1, e2, e3⟩ := S_4_2_hilbert_nondeg_v1.Dn_comp c z 1 0
  obtain ⟨f0, f1, f2, f3⟩ := S_4_2_hilbert_nondeg_v1.Dn_comp c z 0 1
  obtain ⟨n0, n1, n2, n3⟩ := S_4_2_hilbert_nondeg_v1.n_comp c z
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [S_4_2_hilbert_nondeg_v1.eta_hat c] <;>
    simp only [d0, d1, d2, d3, e0, e1, e2, e3, f0, f1, f2, f3, n0, n1, n2, n3] <;> ring

/-- The fixed-metric orthogonal complement of the null direction and its two derivatives is the
null line. -/
theorem S_4_2_hilbert_nondeg_v1.perp (c : Bool × Bool) (z : ℂ × ℂ) (x : Point)
    (h1 : metricPair metric (nullDir c z) x = 0)
    (h2 : metricPair metric (S_4_2_hilbert_nondeg_v1.Dn c z 1 0) x = 0)
    (h3 : metricPair metric (S_4_2_hilbert_nondeg_v1.Dn c z 0 1) x = 0) :
    x = x (p1Hat c.1, p1Hat c.2) • nullDir c z := by
  obtain ⟨e0, e1, e2, e3⟩ := S_4_2_hilbert_nondeg_v1.Dn_comp c z 1 0
  obtain ⟨f0, f1, f2, f3⟩ := S_4_2_hilbert_nondeg_v1.Dn_comp c z 0 1
  obtain ⟨n0, n1, n2, n3⟩ := S_4_2_hilbert_nondeg_v1.n_comp c z
  have hs := S_4_2_hilbert_nondeg_v1.sgn_ne c
  rw [S_4_2_hilbert_nondeg_v1.eta_hat c] at h1 h2 h3
  simp only [e0, e1, e2, e3, f0, f1, f2, f3, n0, n1, n2, n3] at h1 h2 h3
  have g2 := (mul_eq_zero.mp h2).resolve_left hs
  have g3 := (mul_eq_zero.mp h3).resolve_left hs
  have g1 := (mul_eq_zero.mp h1).resolve_left hs
  funext p
  rw [Pi.smul_apply, smul_eq_mul]
  rcases S_4_2_hilbert_nondeg_v1.idx_cases c p with rfl | rfl | rfl | rfl
  · rw [n0, mul_one]
  · rw [n1]
    linear_combination (-1 : ℂ) * g3
  · rw [n2]
    linear_combination (-1 : ℂ) * g2
  · rw [n3]
    linear_combination g1 - z.2 * g3 - z.1 * g2

/-- The derivative of the chart null direction along a line in `(z₁, z₂)`. -/
theorem S_4_2_hilbert_nondeg_v1.nullDir_line (c : Bool × Bool) (z : ℂ × ℂ) (a b : ℂ) :
    HasDerivAt (fun t : ℂ => nullDir c (z.1 + t * a, z.2 + t * b))
      (S_4_2_hilbert_nondeg_v1.Dn c z a b) 0 := by
  have hl1 : HasDerivAt (fun t : ℂ => z.1 + t * a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const a).const_add z.1
  have hl2 : HasDerivAt (fun t : ℂ => z.2 + t * b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const b).const_add z.2
  obtain ⟨d0, d1, d2, d3⟩ := S_4_2_hilbert_nondeg_v1.Dn_comp c z a b
  rw [hasDerivAt_pi]
  intro p
  have hn := fun t : ℂ => S_4_2_hilbert_nondeg_v1.n_comp c (z.1 + t * a, z.2 + t * b)
  rcases S_4_2_hilbert_nondeg_v1.idx_cases c p with rfl | rfl | rfl | rfl
  · rw [d0]
    simp only [fun t => (hn t).1]
    exact hasDerivAt_const 0 1
  · rw [d1]
    simp only [fun t => (hn t).2.1]
    exact hl1
  · rw [d2]
    simp only [fun t => (hn t).2.2.1]
    exact hl2
  · rw [d3]
    simp only [fun t => (hn t).2.2.2]
    have h := hl1.mul hl2
    simp only [zero_mul, add_zero] at h
    exact h.congr_deriv (by ring)

/-- The derivative of a frame pairing along a curve. -/
theorem S_4_2_hilbert_nondeg_v1.pair_line (M A : Matrix Index Index ℂ) (ξ : Point) (V : ℂ → Point)
    (V' : Point) (hV : HasDerivAt V V' 0) :
    HasDerivAt (fun t => metricPair M (A.mulVec (V t)) ξ) (metricPair M (A.mulVec V') ξ) 0 := by
  have hc := hasDerivAt_pi.mp hV
  simp only [metricPair, dotProduct, Matrix.mulVec]
  apply HasDerivAt.fun_sum
  intro a _
  apply HasDerivAt.mul_const
  apply HasDerivAt.fun_sum
  intro p _
  exact (hc p).const_mul (A a p)

theorem S_4_2_hilbert_nondeg_v1.pair_frame (A M : Matrix Index Index ℂ) (u w : Point) :
    metricPair (Aᵀ * M * A) u w = metricPair M (A.mulVec u) (A.mulVec w) := by
  unfold metricPair
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem S_4_2_hilbert_nondeg_v1.hitBase_eq (c : Bool × Bool) (y : Point)
    (hy : y (p1Hat c.1, p1Hat c.2) = 0) :
    hitBase c ![y (p1Other c.1, p1Hat c.2), y (p1Hat c.1, p1Other c.2),
      y (p1Other c.1, p1Other c.2), 0, 0] = y := by
  have hna := S_4_2_hilbert_nondeg_v1.other_ne_hat c.1
  have hnb := S_4_2_hilbert_nondeg_v1.other_ne_hat c.2
  funext p
  rcases S_4_2_hilbert_nondeg_v1.idx_cases c p with rfl | rfl | rfl | rfl <;>
    simp [hitBase, hna, hnb, Ne.symm hna, hy]

/-- `metricPair` is linear in its second argument. -/
theorem S_4_2_hilbert_nondeg_v1.lin (M : Matrix Index Index ℂ) (u v w : Point) (s t : ℂ) :
    metricPair M u (s • v - t • w) = s * metricPair M u v - t * metricPair M u w := by
  simp only [metricPair, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]

/-- The vector with a single `1` in the component `(other, other)`. -/
def S_4_2_hilbert_nondeg_v1.nt (c : Bool × Bool) : Point := fun p =>
  if p = (p1Other c.1, p1Other c.2) then 1 else 0

theorem S_4_2_hilbert_nondeg_v1.nt_pair (c : Bool × Bool) (z : ℂ × ℂ) :
    metricPair metric (nullDir c z) (S_4_2_hilbert_nondeg_v1.nt c) = S_4_2_hilbert_nondeg_v1.sgn c := by
  have h1 := S_4_2_hilbert_nondeg_v1.other_ne_hat c.1
  have h2 := S_4_2_hilbert_nondeg_v1.other_ne_hat c.2
  obtain ⟨n0, n1, n2, n3⟩ := S_4_2_hilbert_nondeg_v1.n_comp c z
  rw [S_4_2_hilbert_nondeg_v1.eta_hat c, n0, n1, n2, n3]
  simp [S_4_2_hilbert_nondeg_v1.nt, Ne.symm h1, Ne.symm h2]

/-- A test vector `k^{p̂} • a - a^{p̂} • k` lies in the hyperplane `{ξ^{p̂} = 0}`. -/
theorem S_4_2_hilbert_nondeg_v1.test_hat (c : Bool × Bool) (k a : Point) :
    (k (p1Hat c.1, p1Hat c.2) • a - a (p1Hat c.1, p1Hat c.2) • k) (p1Hat c.1, p1Hat c.2) = 0 := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem S_4_2_hilbert_nondeg_v1.hitBase_read (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c w (p1Hat c.1, p1Hat c.2) = 0 ∧ hitBase c w (p1Other c.1, p1Hat c.2) = w 0 ∧
    hitBase c w (p1Hat c.1, p1Other c.2) = w 1 ∧
    hitBase c w (p1Other c.1, p1Other c.2) = w 2 := by
  have h1 := S_4_2_hilbert_nondeg_v1.other_ne_hat c.1
  have h2 := S_4_2_hilbert_nondeg_v1.other_ne_hat c.2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hitBase, h1, h2, Ne.symm h1]

/-- The tangent vector `(0, 0, 0, a, b)` (a direction change at a fixed base point). -/
def S_4_2_hilbert_nondeg_v1.zdir (a b : ℂ) : Fin 5 → ℂ := ![0, 0, 0, a, b]

theorem S_4_2_hilbert_nondeg_v1.hitBase_zdir (c : Bool × Bool) (a b : ℂ) :
    hitBase c (S_4_2_hilbert_nondeg_v1.zdir a b) = 0 := by
  funext p
  simp [hitBase, S_4_2_hilbert_nondeg_v1.zdir]

/-- A form-valued map whose values all kill `δ` has derivative killing `δ`. -/
theorem S_4_2_hilbert_nondeg_v1.deriv_kill (α : (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (w δ v : Fin 5 → ℂ) (hα : DifferentiableAt ℂ α w) (h0 : ∀ w', α w' δ = 0) :
    fderiv ℂ α w v δ = 0 := by
  have h1 := (ContinuousLinearMap.apply ℂ ℂ δ).hasFDerivAt.comp w hα.hasFDerivAt
  have hfun : (⇑(ContinuousLinearMap.apply ℂ ℂ δ) ∘ α) = fun _ => (0 : ℂ) := by
    funext w'
    exact h0 w'
  rw [hfun] at h1
  have h2 := h1.unique (hasFDerivAt_const (0 : ℂ) w)
  have h3 := congrArg (fun L : (Fin 5 → ℂ) →L[ℂ] ℂ => L v) h2
  simpa using h3

theorem S_4_2_hilbert_nondeg_v1 (hFH : T_4_2_hilbert_form_holo) (hE : T_4_2_hit_estimates) :
    T_4_2_hilbert_nondeg := by
  unfold T_4_2_hilbert_nondeg
  intro g F γ ρ₀ R K T r ι e hD hrR i w hw
  have hFH' := hFH
  unfold T_4_2_hilbert_form_holo at hFH'
  obtain ⟨heval, hdiffα⟩ := hFH' g F γ ρ₀ R K T r ι e hD hrR
  have hE' := hE
  unfold T_4_2_hit_estimates at hE'
  obtain ⟨hE1, -, -⟩ := hE' g F γ ρ₀ R K T hD
  obtain ⟨-, -, -, -, -, hF, -⟩ := hD
  have hwR : ‖hitBase (e i) w‖ < R := lt_of_lt_of_le hw.1 hrR
  obtain ⟨-, hk1, -⟩ := hE1 (e i) w hwR hw.2.1 hw.2.2
  have hkp : canonDir F (e i) w (p1Hat (e i).1, p1Hat (e i).2) ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at hk1
    norm_num at hk1
  have hFy := hF.2 _ (mem_ball_zero_iff.mpr hwR)
  have hframe := hFy.2.1
  have hdet : (F (hitBase (e i) w)).det ≠ 0 := by
    intro h0
    have hd := congrArg Matrix.det hframe
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hd
    exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero hd.symm
  have hpair : ∀ u x : Point, metricPair (g (hitBase (e i) w)) ((F (hitBase (e i) w)).mulVec u)
      ((F (hitBase (e i) w)).mulVec x) = metricPair metric u x := by
    intro u x
    rw [← S_4_2_hilbert_nondeg_v1.pair_frame, hframe]
  have hUo : IsOpen (canonChart r (e i)) := by
    unfold canonChart
    have hb : Continuous (hitBase (e i)) := by
      apply continuous_pi
      intro p
      unfold hitBase
      split_ifs
      · exact continuous_const
      · exact continuous_apply 0
      · exact continuous_apply 1
      · exact continuous_apply 2
    exact (isOpen_lt (continuous_norm.comp hb) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_apply 3)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_apply 4)) continuous_const))
  have hdα : DifferentiableAt ℂ (hilbertForm g F e i) w :=
    (hdiffα i w hw).differentiableAt (hUo.mem_nhds hw)
  generalize hA : F (hitBase (e i) w) = A at hpair hdet
  generalize hM : g (hitBase (e i) w) = M at hpair
  have hk : canonDir F (e i) w = A.mulVec (nullDir (e i) (w 3, w 4)) := by
    rw [← hA]
    rfl
  rw [hk] at hkp
  have hα : ∀ u, hilbertForm g F e i w u =
      metricPair M (A.mulVec (nullDir (e i) (w 3, w 4))) (hitBase (e i) u) := by
    intro u
    rw [heval, hk, hM]
  have hkill : ∀ a b v, fderiv ℂ (hilbertForm g F e i) w v (S_4_2_hilbert_nondeg_v1.zdir a b) = 0 :=
    fun a b v => S_4_2_hilbert_nondeg_v1.deriv_kill _ w _ v hdα (fun w' => by
      rw [heval, S_4_2_hilbert_nondeg_v1.hitBase_zdir]
      simp [metricPair])
  have hdz : ∀ a b δ, fderiv ℂ (hilbertForm g F e i) w (S_4_2_hilbert_nondeg_v1.zdir a b) δ =
      metricPair M (A.mulVec (S_4_2_hilbert_nondeg_v1.Dn (e i) (w 3, w 4) a b))
        (hitBase (e i) δ) := by
    intro a b δ
    have hline : HasDerivAt (fun t : ℂ => w + t • S_4_2_hilbert_nondeg_v1.zdir a b)
        (S_4_2_hilbert_nondeg_v1.zdir a b) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (S_4_2_hilbert_nondeg_v1.zdir a b)).const_add w
    have h1 := hdα.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have h2 := (ContinuousLinearMap.apply ℂ ℂ δ).hasFDerivAt.comp_hasDerivAt 0 h1
    have hfun : (⇑(ContinuousLinearMap.apply ℂ ℂ δ) ∘ (hilbertForm g F e i ∘
        fun t : ℂ => w + t • S_4_2_hilbert_nondeg_v1.zdir a b)) = fun t : ℂ =>
        metricPair M (A.mulVec (nullDir (e i) ((w 3, w 4).1 + t * a, (w 3, w 4).2 + t * b)))
          (hitBase (e i) δ) := by
      funext t
      have hb : hitBase (e i) (w + t • S_4_2_hilbert_nondeg_v1.zdir a b) = hitBase (e i) w := by
        funext p
        simp [hitBase, S_4_2_hilbert_nondeg_v1.zdir]
      have h3 : (w + t • S_4_2_hilbert_nondeg_v1.zdir a b) 3 = w 3 + t * a := by
        simp [S_4_2_hilbert_nondeg_v1.zdir]
      have h4 : (w + t • S_4_2_hilbert_nondeg_v1.zdir a b) 4 = w 4 + t * b := by
        simp [S_4_2_hilbert_nondeg_v1.zdir]
      show hilbertForm g F e i (w + t • S_4_2_hilbert_nondeg_v1.zdir a b) δ = _
      rw [heval]
      unfold canonDir hitDir
      rw [hb, h3, h4, hA, hM]
    rw [hfun] at h2
    exact h2.unique (S_4_2_hilbert_nondeg_v1.pair_line M A (hitBase (e i) δ) _ _
      (S_4_2_hilbert_nondeg_v1.nullDir_line (e i) (w 3, w 4) a b))
  obtain ⟨-, -, -, hnD, hnn⟩ := S_4_2_hilbert_nondeg_v1.pairings (e i) (w 3, w 4) 1 0
  obtain ⟨-, -, -, hnD2, -⟩ := S_4_2_hilbert_nondeg_v1.pairings (e i) (w 3, w 4) 0 1
  have hs := S_4_2_hilbert_nondeg_v1.sgn_ne (e i)
  -- test vectors in the kernel of `α` with no direction part
  have htest : ∀ D : Point, ∃ u : Fin 5 → ℂ, hitBase (e i) u =
      (A.mulVec (nullDir (e i) (w 3, w 4))) (p1Hat (e i).1, p1Hat (e i).2) • A.mulVec D -
        (A.mulVec D) (p1Hat (e i).1, p1Hat (e i).2) • A.mulVec (nullDir (e i) (w 3, w 4)) :=
    fun D => ⟨_, S_4_2_hilbert_nondeg_v1.hitBase_eq (e i) _
      (S_4_2_hilbert_nondeg_v1.test_hat (e i) _ _)⟩
  refine ⟨?_, ?_⟩
  · intro hzero
    obtain ⟨u, hu⟩ := htest (S_4_2_hilbert_nondeg_v1.nt (e i))
    have h0 : hilbertForm g F e i w u = 0 := by rw [hzero]; rfl
    rw [hα, hu, S_4_2_hilbert_nondeg_v1.lin, hpair, hpair, hnn,
      S_4_2_hilbert_nondeg_v1.nt_pair, mul_zero, sub_zero] at h0
    exact (mul_ne_zero hkp hs) h0
  · intro v hv hdv
    have hfd : ∀ u, hilbertForm g F e i w u = 0 →
        fderiv ℂ (hilbertForm g F e i) w v u - fderiv ℂ (hilbertForm g F e i) w u v = 0 := by
      intro u hu
      have h := hdv u hu
      unfold formDeriv at h
      exact h
    have hz0 : ∀ a b, hilbertForm g F e i w (S_4_2_hilbert_nondeg_v1.zdir a b) = 0 := by
      intro a b
      rw [hα, S_4_2_hilbert_nondeg_v1.hitBase_zdir]
      simp [metricPair]
    -- step 1: the base part of `v` vanishes
    obtain ⟨x, hx⟩ : ∃ x : Point, A.mulVec x = hitBase (e i) v :=
      ⟨A⁻¹.mulVec (hitBase (e i) v), by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec]⟩
    have h1 : metricPair metric (nullDir (e i) (w 3, w 4)) x = 0 := by
      rw [← hpair, hx, ← hα]
      exact hv
    have hD : ∀ a b, metricPair metric (S_4_2_hilbert_nondeg_v1.Dn (e i) (w 3, w 4) a b) x = 0 := by
      intro a b
      have h := hfd _ (hz0 a b)
      rw [hkill, hdz, ← hx, hpair, zero_sub, neg_eq_zero] at h
      exact h
    have hxn := S_4_2_hilbert_nondeg_v1.perp (e i) (w 3, w 4) x h1 (hD 1 0) (hD 0 1)
    obtain ⟨r0, r1, r2, r3⟩ := S_4_2_hilbert_nondeg_v1.hitBase_read (e i) v
    have hξ : hitBase (e i) v = x (p1Hat (e i).1, p1Hat (e i).2) •
        A.mulVec (nullDir (e i) (w 3, w 4)) := by
      rw [← hx, ← Matrix.mulVec_smul, ← hxn]
    have hx0 : x (p1Hat (e i).1, p1Hat (e i).2) = 0 := by
      have h := congrFun hξ (p1Hat (e i).1, p1Hat (e i).2)
      rw [r0, Pi.smul_apply, smul_eq_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hkp
    rw [hx0, zero_smul] at hξ
    have hv0 : v 0 = 0 := by rw [← r1, hξ]; rfl
    have hv1 : v 1 = 0 := by rw [← r2, hξ]; rfl
    have hv2 : v 2 = 0 := by rw [← r3, hξ]; rfl
    have hvz : v = S_4_2_hilbert_nondeg_v1.zdir (v 3) (v 4) := by
      funext m
      fin_cases m
      · exact hv0
      · exact hv1
      · exact hv2
      · rfl
      · rfl
    -- step 2: the direction part of `v` vanishes
    have hstep : ∀ D : Point, metricPair metric (nullDir (e i) (w 3, w 4)) D = 0 →
        (A.mulVec (nullDir (e i) (w 3, w 4))) (p1Hat (e i).1, p1Hat (e i).2) *
          metricPair metric (S_4_2_hilbert_nondeg_v1.Dn (e i) (w 3, w 4) (v 3) (v 4)) D = 0 := by
      intro D hnD0
      obtain ⟨u, hu⟩ := htest D
      have hu0 : hilbertForm g F e i w u = 0 := by
        rw [hα, hu, S_4_2_hilbert_nondeg_v1.lin, hpair, hpair, hnD0, hnn, mul_zero, mul_zero,
          sub_zero]
      have h := hfd u hu0
      have e1 : fderiv ℂ (hilbertForm g F e i) w v u =
          fderiv ℂ (hilbertForm g F e i) w (S_4_2_hilbert_nondeg_v1.zdir (v 3) (v 4)) u := by
        rw [← hvz]
      have e2 : fderiv ℂ (hilbertForm g F e i) w u v =
          fderiv ℂ (hilbertForm g F e i) w u (S_4_2_hilbert_nondeg_v1.zdir (v 3) (v 4)) := by
        rw [← hvz]
      rw [e1, e2, hkill, sub_zero, hdz, hu, S_4_2_hilbert_nondeg_v1.lin, hpair, hpair,
        (S_4_2_hilbert_nondeg_v1.pairings (e i) (w 3, w 4) (v 3) (v 4)).2.2.1, mul_zero,
        sub_zero] at h
      exact h
    have hD1 := hstep _ hnD
    have hD2 := hstep _ hnD2
    rw [(S_4_2_hilbert_nondeg_v1.pairings (e i) (w 3, w 4) (v 3) (v 4)).1] at hD1
    rw [(S_4_2_hilbert_nondeg_v1.pairings (e i) (w 3, w 4) (v 3) (v 4)).2.1] at hD2
    have hv4 : v 4 = 0 := by
      have h := (mul_eq_zero.mp hD1).resolve_left hkp
      exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hs)
    have hv3 : v 3 = 0 := by
      have h := (mul_eq_zero.mp hD2).resolve_left hkp
      exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hs)
    rw [hvz, hv3, hv4]
    funext m
    fin_cases m <;> rfl

end ProjectiveTwistorEinsteinGerms.Cards
