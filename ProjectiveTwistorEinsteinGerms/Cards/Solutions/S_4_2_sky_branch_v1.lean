module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_implicit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators Matrix

theorem S_4_2_sky_branch_v1.hat_or_other (a : Bool) (s : SpinIndex) :
    s = p1Hat a ∨ s = p1Other a := by
  cases a <;> fin_cases s <;> simp [p1Hat, p1Other]

theorem S_4_2_sky_branch_v1.other_ne_hat (a : Bool) : p1Other a ≠ p1Hat a := by
  cases a <;> simp [p1Hat, p1Other]

theorem S_4_2_sky_branch_v1.spin_hat (a : Bool) (ζ : ℂ) : p1Spinor a ζ (p1Hat a) = 1 := by
  simp [p1Spinor]

theorem S_4_2_sky_branch_v1.spin_other (a : Bool) (ζ : ℂ) : p1Spinor a ζ (p1Other a) = ζ := by
  simp [p1Spinor, S_4_2_sky_branch_v1.other_ne_hat a]

/-- A matrix entrywise `ε`-close to the identity moves vectors by at most `4 ε ‖v‖`. -/
theorem S_4_2_sky_branch_v1.matvec_close (M : Matrix Index Index ℂ) (v : Point) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ a b, ‖M a b - (1 : Matrix Index Index ℂ) a b‖ ≤ ε) :
    ‖M.mulVec v - v‖ ≤ 4 * ε * ‖v‖ := by
  have he : M.mulVec v - v = (M - 1).mulVec v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [he]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  calc ‖(M - 1).mulVec v m‖ = ‖∑ b, (M - 1) m b * v b‖ := rfl
    _ ≤ ∑ b, ‖(M - 1) m b * v b‖ := norm_sum_le _ _
    _ ≤ ∑ _b : Index, ε * ‖v‖ := by
        apply Finset.sum_le_sum
        intro b _
        rw [norm_mul]
        exact mul_le_mul (h m b) (norm_le_pi_norm v b) (norm_nonneg _) hε
    _ = 4 * ε * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

theorem S_4_2_sky_branch_v1.spin_norm (a : Bool) (ζ : ℂ) (s : SpinIndex) (B : ℝ) (hB : 1 ≤ B)
    (hζ : ‖ζ‖ ≤ B) : ‖p1Spinor a ζ s‖ ≤ B := by
  unfold p1Spinor
  split_ifs
  · rw [norm_one]
    exact hB
  · exact hζ

theorem S_4_2_sky_branch_v1.nullDir_norm (c : Bool × Bool) (z : ℂ × ℂ) (B : ℝ) (hB : 1 ≤ B)
    (h1 : ‖z.1‖ ≤ B) (h2 : ‖z.2‖ ≤ B) : ‖nullDir c z‖ ≤ B * B := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
  rw [show nullDir c z p = p1Spinor c.1 z.1 p.1 * p1Spinor c.2 z.2 p.2 from rfl, norm_mul]
  exact mul_le_mul (S_4_2_sky_branch_v1.spin_norm _ _ _ B hB h1)
    (S_4_2_sky_branch_v1.spin_norm _ _ _ B hB h2) (norm_nonneg _) (by linarith)

theorem S_4_2_sky_branch_v1.pair_frame (A M : Matrix Index Index ℂ) (u w : Point) :
    metricPair (Aᵀ * M * A) u w = metricPair M (A.mulVec u) (A.mulVec w) := by
  unfold metricPair
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem S_4_2_sky_branch_v1.det_ne (A M : Matrix Index Index ℂ) (h : Aᵀ * M * A = metric) :
    A.det ≠ 0 := by
  intro h0
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hd
  exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero hd.symm

theorem S_4_2_sky_branch_v1.hitBase_eq (a b : Bool) (y : Point) (w : Fin 5 → ℂ)
    (hy : y (p1Hat a, p1Hat b) = 0) (h0 : w 0 = y (p1Other a, p1Hat b))
    (h1 : w 1 = y (p1Hat a, p1Other b)) (h2 : w 2 = y (p1Other a, p1Other b)) :
    hitBase (a, b) w = y := by
  have hna := S_4_2_sky_branch_v1.other_ne_hat a
  have hnb := S_4_2_sky_branch_v1.other_ne_hat b
  funext p
  obtain ⟨p₁, p₂⟩ := p
  rcases S_4_2_sky_branch_v1.hat_or_other a p₁ with e1 | e1 <;>
    rcases S_4_2_sky_branch_v1.hat_or_other b p₂ with e2 | e2 <;>
    subst e1 e2 <;> simp [hitBase, hna, hnb, Ne.symm hna, hy, h0, h1, h2]

theorem S_4_2_sky_branch_v1.nullDir_diff (c : Bool × Bool) :
    Differentiable ℂ (fun z : ℂ × ℂ => nullDir c z) := by
  have hs : ∀ (a : Bool) (s : SpinIndex), Differentiable ℂ (fun ζ : ℂ => p1Spinor a ζ s) := by
    intro a s
    unfold p1Spinor
    split_ifs <;> fun_prop
  intro z
  rw [differentiableAt_pi]
  intro p
  exact ((hs c.1 p.1 z.1).comp z differentiableAt_fst).mul
    ((hs c.2 p.2 z.2).comp z differentiableAt_snd)

theorem S_4_2_sky_branch_v1.hitBase_hat (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c w (p1Hat c.1, p1Hat c.2) = 0 := by
  simp [hitBase]

theorem S_4_2_sky_branch_v1.hitBase_apply (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c w (p1Other c.1, p1Hat c.2) = w 0 ∧ hitBase c w (p1Hat c.1, p1Other c.2) = w 1 ∧
    hitBase c w (p1Other c.1, p1Other c.2) = w 2 := by
  have hna := S_4_2_sky_branch_v1.other_ne_hat c.1
  have hnb := S_4_2_sky_branch_v1.other_ne_hat c.2
  refine ⟨?_, ?_, ?_⟩ <;> simp [hitBase, hna, hnb, Ne.symm hna]

theorem S_4_2_sky_branch_v1.nullDir_apply (c : Bool × Bool) (z : ℂ × ℂ) :
    nullDir c z (p1Hat c.1, p1Hat c.2) = 1 ∧ nullDir c z (p1Other c.1, p1Hat c.2) = z.1 ∧
    nullDir c z (p1Hat c.1, p1Other c.2) = z.2 := by
  refine ⟨?_, ?_, ?_⟩
  · show p1Spinor c.1 z.1 (p1Hat c.1) * p1Spinor c.2 z.2 (p1Hat c.2) = 1
    rw [S_4_2_sky_branch_v1.spin_hat, S_4_2_sky_branch_v1.spin_hat, mul_one]
  · show p1Spinor c.1 z.1 (p1Other c.1) * p1Spinor c.2 z.2 (p1Hat c.2) = z.1
    rw [S_4_2_sky_branch_v1.spin_other, S_4_2_sky_branch_v1.spin_hat, mul_one]
  · show p1Spinor c.1 z.1 (p1Hat c.1) * p1Spinor c.2 z.2 (p1Other c.2) = z.2
    rw [S_4_2_sky_branch_v1.spin_other, S_4_2_sky_branch_v1.spin_hat, one_mul]

/-- Hit times on the flow domain (from `T_4_2_hit_implicit`). -/
theorem S_4_2_sky_branch_v1.hit_times (hC : T_4_2_hit_implicit) (γ : Point → Point → ℂ → Point)
    (R K T : ℝ) (hgeo0 : ∀ x k : Point, ‖x‖ < R → ‖k‖ < K → γ x k 0 = x)
    (hanal : AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T))
    (hvel : ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
      ‖deriv (γ x k) t - k‖ ≤ 1 / 100) :
    ∃ τ : Index → Point → Point → ℂ, ∀ p : Index,
      DifferentiableOn ℂ (fun q : Point × Point => τ p q.1 q.2)
        {q | ‖q.1‖ < R ∧ ‖q.2‖ < K ∧ 1 / 50 < ‖q.2 p‖ ∧ 2 * ‖q.1 p‖ < ‖q.2 p‖ * T} ∧
      ∀ x k : Point, ‖x‖ < R → ‖k‖ < K → 1 / 50 < ‖k p‖ → 2 * ‖x p‖ < ‖k p‖ * T →
        ‖τ p x k‖ ≤ 2 * ‖x p‖ / ‖k p‖ ∧ γ x k (τ p x k) p = 0 := by
  have hflowd : ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
      HasDerivAt (γ x k) (deriv (γ x k) t) t := by
    intro x k t hx hk ht
    have hm : ((x, k, t) : Point × Point × ℂ) ∈ flowDom R K T := ⟨hx, hk, ht⟩
    have hin : DifferentiableAt ℂ (fun s : ℂ => ((x, k, s) : Point × Point × ℂ)) t := by
      fun_prop
    exact ((hanal _ hm).differentiableAt.comp t hin).hasDerivAt
  have hgen : ∀ p : Index, ∃ τp : Point × Point → ℂ,
      DifferentiableOn ℂ τp {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < K ∧
          1 / 50 < ‖q.2 p‖ ∧ 2 * ‖q.1 p‖ < ‖q.2 p‖ * T} ∧
        ∀ q ∈ {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < K ∧
          1 / 50 < ‖q.2 p‖ ∧ 2 * ‖q.1 p‖ < ‖q.2 p‖ * T},
          ‖τp q‖ ≤ 2 * ‖q.1 p‖ / ‖q.2 p‖ ∧ γ q.1 q.2 (τp q) p = 0 := by
    intro p
    have hdiff : ∀ q : Point × Point, ‖q.1‖ < R → ‖q.2‖ < K → ∀ t : ℂ, ‖t‖ < T →
        DifferentiableAt ℂ (fun qt : (Point × Point) × ℂ => γ qt.1.1 qt.1.2 qt.2 p) (q, t) := by
      intro q hq1 hq2 t ht
      have hm : ((q.1, q.2, t) : Point × Point × ℂ) ∈ flowDom R K T := ⟨hq1, hq2, ht⟩
      have hin : DifferentiableAt ℂ
          (fun qt : (Point × Point) × ℂ => ((qt.1.1, qt.1.2, qt.2) : Point × Point × ℂ))
          (q, t) := by fun_prop
      exact differentiableAt_pi.mp ((hanal _ hm).differentiableAt.comp (q, t) hin) p
    have hder : ∀ q : Point × Point, ‖q.1‖ < R → ‖q.2‖ < K → 1 / 50 < ‖q.2 p‖ →
        ∀ t : ℂ, ‖t‖ < T →
        ‖deriv (fun s => (fun qt : (Point × Point) × ℂ => γ qt.1.1 qt.1.2 qt.2 p) (q, s)) t -
          q.2 p‖ ≤ ‖q.2 p‖ / 2 := by
      intro q hq1 hq2 hq3 t ht
      have h1 := hasDerivAt_pi.mp (hflowd q.1 q.2 t hq1 hq2 ht) p
      show ‖deriv (fun s => γ q.1 q.2 s p) t - q.2 p‖ ≤ ‖q.2 p‖ / 2
      rw [h1.deriv]
      have h2' := hvel q.1 q.2 t hq1 hq2 ht
      have h3 : ‖deriv (γ q.1 q.2) t p - q.2 p‖ ≤ 1 / 100 :=
        (norm_le_pi_norm (deriv (γ q.1 q.2) t - q.2) p).trans h2'
      linarith
    have hopen2 : IsOpen {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < K ∧
        1 / 50 < ‖q.2 p‖ ∧ 2 * ‖q.1 p‖ < ‖q.2 p‖ * T} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).inter
          ((isOpen_lt continuous_const
            (continuous_norm.comp ((continuous_apply p).comp continuous_snd))).inter
            (isOpen_lt (continuous_const.mul
              (continuous_norm.comp ((continuous_apply p).comp continuous_fst)))
              ((continuous_norm.comp ((continuous_apply p).comp continuous_snd)).mul
                continuous_const))))
    obtain ⟨-, hex⟩ := hC (Point × Point)
      {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < K ∧ 1 / 50 < ‖q.2 p‖ ∧
        2 * ‖q.1 p‖ < ‖q.2 p‖ * T}
      (fun qt : (Point × Point) × ℂ => γ qt.1.1 qt.1.2 qt.2 p) (fun q => q.2 p) T (1 / 50)
      hopen2 (by norm_num) (fun q hq t ht => hdiff q hq.1 hq.2.1 t ht)
      (fun q hq => hq.2.2.1.le) (fun q hq t ht => hder q hq.1 hq.2.1 hq.2.2.1 t ht)
    obtain ⟨τp, hτd, hτp⟩ := hex fun q hq => by
      show 2 * ‖γ q.1 q.2 0 p‖ < ‖q.2 p‖ * T
      rw [hgeo0 q.1 q.2 hq.1 hq.2.1]
      exact hq.2.2.2
    refine ⟨τp, hτd, fun q hq => ?_⟩
    obtain ⟨hb, hz⟩ := hτp q hq
    refine ⟨?_, hz⟩
    have hb' : ‖τp q‖ ≤ 2 * ‖γ q.1 q.2 0 p‖ / ‖q.2 p‖ := hb
    rwa [hgeo0 q.1 q.2 hq.1 hq.2.1] at hb'
  choose τ' hτ' using hgen
  exact ⟨fun p x k => τ' p (x, k), fun p => ⟨(hτ' p).1,
    fun x k hx hk hk' hxk => (hτ' p).2 (x, k) ⟨hx, hk, hk', hxk⟩⟩⟩

theorem S_4_2_sky_branch_v1 (hC : T_4_2_hit_implicit) (hN : T_4_2_null_readout) :
    T_4_2_sky_branch := by
  unfold T_4_2_sky_branch
  intro g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm
  obtain ⟨hR0, hRT, -, -, -, hF, hgeo, hdirK, -, hγa, hFc, hvel, hinjT⟩ := hD
  have hN' := hN
  unfold T_4_2_null_readout at hN'
  obtain ⟨hnull, hread⟩ := hN'
  have hT : 0 < T := by linarith
  have hγ : ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
      γ x k 0 = x ∧ ‖deriv (γ x k) t - k‖ ≤ 1 / 100 ∧
      metricPair (g (γ x k t)) (deriv (γ x k) t) (deriv (γ x k) t) = metricPair (g x) k k :=
    fun x k t hx hk ht => ⟨(hgeo.2 x k hx hk).1, (hvel x k t hx hk ht).1, (hvel x k t hx hk ht).2⟩
  obtain ⟨τ, hτ⟩ := S_4_2_sky_branch_v1.hit_times hC γ R K T
    (fun x k hx hk => (hgeo.2 x k hx hk).1) hγa (fun x k t hx hk ht => (hvel x k t hx hk ht).1)
  have hflowd : ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
      HasDerivAt (γ x k) (fderiv ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (x, k, t)
        ((0 : Point), (0 : Point), (1 : ℂ))) t := by
    intro x k t hx hk ht
    have hm : ((x, k, t) : Point × Point × ℂ) ∈ flowDom R K T := ⟨hx, hk, ht⟩
    exact (hγa _ hm).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk ((hasDerivAt_const t k).prodMk (hasDerivAt_id t)))
  obtain ⟨kk, hkk⟩ : ∃ kk : Bool × Bool → Point → ℂ × ℂ → Point,
      ∀ c x z, kk c x z = (F x).mulVec (nullDir c z) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨tt, htt⟩ : ∃ tt : Bool × Bool → Point → ℂ × ℂ → ℂ,
      ∀ c x z, tt c x z = τ (p1Hat c.1, p1Hat c.2) x (kk c x z) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨yy, hyy⟩ : ∃ yy : Bool × Bool → Point → ℂ × ℂ → Point,
      ∀ c x z, yy c x z = γ x (kk c x z) (tt c x z) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨ve, hve⟩ : ∃ ve : Bool × Bool → Point → ℂ × ℂ → Point,
      ∀ c x z, ve c x z = deriv (γ x (kk c x z)) (tt c x z) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨vv, hvv⟩ : ∃ vv : Bool × Bool → Point → ℂ × ℂ → Point,
      ∀ c x z, vv c x z = ((F (yy c x z))⁻¹).mulVec (ve c x z) := ⟨_, fun _ _ _ => rfl⟩
  have key : ∀ (c : Bool × Bool) (x : Point) (z : ℂ × ℂ), ‖x‖ < R / 5 → ‖z.1‖ < 5 / 4 →
      ‖z.2‖ < 5 / 4 →
      ‖kk c x z‖ < K ∧ 1 / 50 < ‖kk c x z (p1Hat c.1, p1Hat c.2)‖ ∧
      2 * ‖x (p1Hat c.1, p1Hat c.2)‖ < ‖kk c x z (p1Hat c.1, p1Hat c.2)‖ * T ∧
      ‖tt c x z‖ ≤ 32 / 15 * ‖x‖ ∧ yy c x z (p1Hat c.1, p1Hat c.2) = 0 ∧
      ‖yy c x z‖ ≤ 9 / 2 * ‖x‖ ∧ ‖vv c x z - nullDir c z‖ ≤ 3 / 20 ∧
      (F (yy c x z)).mulVec (vv c x z) = ve c x z ∧
      metricPair metric (vv c x z) (vv c x z) = 0 := by
    intro c x z hx hz1 hz2
    have hxR : ‖x‖ < R := by linarith [norm_nonneg x]
    have hn : ‖nullDir c z‖ ≤ 5 / 4 * (5 / 4) :=
      S_4_2_sky_branch_v1.nullDir_norm c z (5 / 4) (by norm_num) hz1.le hz2.le
    have hnp : nullDir c z (p1Hat c.1, p1Hat c.2) = 1 := by
      rw [show nullDir c z (p1Hat c.1, p1Hat c.2) =
        p1Spinor c.1 z.1 (p1Hat c.1) * p1Spinor c.2 z.2 (p1Hat c.2) from rfl,
        S_4_2_sky_branch_v1.spin_hat, S_4_2_sky_branch_v1.spin_hat, mul_one]
    have hkn : ‖kk c x z - nullDir c z‖ ≤ 1 / 16 := by
      rw [hkk]
      calc ‖(F x).mulVec (nullDir c z) - nullDir c z‖ ≤ 4 * (1 / 100) * ‖nullDir c z‖ :=
            S_4_2_sky_branch_v1.matvec_close _ _ _ (by norm_num) (fun a b => (hFc x hxR a b).1)
        _ ≤ 4 * (1 / 100) * (5 / 4 * (5 / 4)) := by gcongr
        _ = 1 / 16 := by norm_num
    have hk : ‖kk c x z‖ ≤ 13 / 8 := by
      calc ‖kk c x z‖ = ‖(kk c x z - nullDir c z) + nullDir c z‖ := by rw [sub_add_cancel]
        _ ≤ ‖kk c x z - nullDir c z‖ + ‖nullDir c z‖ := norm_add_le _ _
        _ ≤ 1 / 16 + 5 / 4 * (5 / 4) := add_le_add hkn hn
        _ = 13 / 8 := by norm_num
    have hkp : 15 / 16 ≤ ‖kk c x z (p1Hat c.1, p1Hat c.2)‖ := by
      have h1 : ‖(kk c x z - nullDir c z) (p1Hat c.1, p1Hat c.2)‖ ≤ 1 / 16 :=
        (norm_le_pi_norm _ _).trans hkn
      rw [Pi.sub_apply, hnp] at h1
      have h2 : ‖(1 : ℂ)‖ ≤ ‖kk c x z (p1Hat c.1, p1Hat c.2)‖ +
          ‖kk c x z (p1Hat c.1, p1Hat c.2) - 1‖ := by
        have := norm_sub_le (kk c x z (p1Hat c.1, p1Hat c.2))
          (kk c x z (p1Hat c.1, p1Hat c.2) - 1)
        rwa [sub_sub_cancel] at this
      rw [norm_one] at h2
      linarith
    have hKk : ‖kk c x z‖ < K := by
      rw [hkk]
      exact hdirK c x z hxR (by linarith) (by linarith)
    have hk50 : 1 / 50 < ‖kk c x z (p1Hat c.1, p1Hat c.2)‖ := by linarith
    have hxp : ‖x (p1Hat c.1, p1Hat c.2)‖ ≤ ‖x‖ := norm_le_pi_norm x _
    have hW : 2 * ‖x (p1Hat c.1, p1Hat c.2)‖ < ‖kk c x z (p1Hat c.1, p1Hat c.2)‖ * T := by
      have := mul_le_mul_of_nonneg_right hkp hT.le
      linarith
    obtain ⟨hτb, hτ0⟩ := (hτ (p1Hat c.1, p1Hat c.2)).2 x (kk c x z) hxR hKk hk50 hW
    have htb : ‖tt c x z‖ ≤ 32 / 15 * ‖x‖ := by
      rw [htt]
      calc ‖τ (p1Hat c.1, p1Hat c.2) x (kk c x z)‖
          ≤ 2 * ‖x (p1Hat c.1, p1Hat c.2)‖ / ‖kk c x z (p1Hat c.1, p1Hat c.2)‖ := hτb
        _ ≤ 2 * ‖x‖ / (15 / 16) := by gcongr
        _ = 32 / 15 * ‖x‖ := by ring
    have htT : ‖tt c x z‖ < T := by linarith [norm_nonneg x]
    have hy0 : yy c x z (p1Hat c.1, p1Hat c.2) = 0 := by
      rw [hyy, htt]
      exact hτ0
    have hvb : ∀ s : ℂ, ‖s‖ < T → ‖deriv (γ x (kk c x z)) s‖ ≤ 13 / 8 + 1 / 100 := by
      intro s hs
      have h1 := (hγ x _ s hxR hKk hs).2.1
      calc ‖deriv (γ x (kk c x z)) s‖ =
            ‖(deriv (γ x (kk c x z)) s - kk c x z) + kk c x z‖ := by rw [sub_add_cancel]
        _ ≤ ‖deriv (γ x (kk c x z)) s - kk c x z‖ + ‖kk c x z‖ := norm_add_le _ _
        _ ≤ 1 / 100 + 13 / 8 := add_le_add h1 hk
        _ = 13 / 8 + 1 / 100 := by ring
    have hT0 : ‖(0 : ℂ)‖ < T := by rw [norm_zero]; exact hT
    have hγ0 : γ x (kk c x z) 0 = x := (hγ x _ 0 hxR hKk hT0).1
    have hyb : ‖yy c x z - x‖ ≤ (13 / 8 + 1 / 100) * ‖tt c x z‖ := by
      have := (convex_ball (0 : ℂ) T).norm_image_sub_le_of_norm_deriv_le
        (f := γ x (kk c x z))
        (fun s hs => (hflowd x _ s hxR hKk (mem_ball_zero_iff.mp hs)).differentiableAt)
        (fun s hs => hvb s (mem_ball_zero_iff.mp hs))
        (mem_ball_zero_iff.mpr hT0) (mem_ball_zero_iff.mpr htT)
      rw [hγ0, sub_zero] at this
      rw [hyy]
      exact this
    have hyn : ‖yy c x z‖ ≤ 9 / 2 * ‖x‖ := by
      have h1 : ‖yy c x z - x‖ ≤ (13 / 8 + 1 / 100) * (32 / 15 * ‖x‖) :=
        hyb.trans (mul_le_mul_of_nonneg_left htb (by norm_num))
      calc ‖yy c x z‖ = ‖(yy c x z - x) + x‖ := by rw [sub_add_cancel]
        _ ≤ ‖yy c x z - x‖ + ‖x‖ := norm_add_le _ _
        _ ≤ 9 / 2 * ‖x‖ := by linarith [norm_nonneg x]
    have hyR : ‖yy c x z‖ < R := by linarith [norm_nonneg x]
    have hvel : ‖ve c x z - kk c x z‖ ≤ 1 / 100 := by
      rw [hve]
      exact (hγ x _ _ hxR hKk htT).2.1
    have hveln : ‖ve c x z‖ ≤ 13 / 8 + 1 / 100 := by
      rw [hve]
      exact hvb _ htT
    have hFy := hF.2 (yy c x z) (mem_ball_zero_iff.mpr hyR)
    have hFx := hF.2 x (mem_ball_zero_iff.mpr hxR)
    have hdetF : (F (yy c x z)).det ≠ 0 := S_4_2_sky_branch_v1.det_ne _ _ hFy.2.1
    have hFv : (F (yy c x z)).mulVec (vv c x z) = ve c x z := by
      rw [hvv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetF),
        Matrix.one_mulVec]
    have hvve : ‖vv c x z - ve c x z‖ ≤ 4 * (1 / 100) * (13 / 8 + 1 / 100) := by
      rw [hvv]
      calc ‖((F (yy c x z))⁻¹).mulVec (ve c x z) - ve c x z‖
          ≤ 4 * (1 / 100) * ‖ve c x z‖ :=
            S_4_2_sky_branch_v1.matvec_close _ _ _ (by norm_num) (fun a b => (hFc _ hyR a b).2)
        _ ≤ 4 * (1 / 100) * (13 / 8 + 1 / 100) := by gcongr
    have hvn : ‖vv c x z - nullDir c z‖ ≤ 3 / 20 := by
      calc ‖vv c x z - nullDir c z‖ =
            ‖(vv c x z - ve c x z) + (ve c x z - kk c x z) + (kk c x z - nullDir c z)‖ := by
            congr 1
            abel
        _ ≤ ‖vv c x z - ve c x z‖ + ‖ve c x z - kk c x z‖ + ‖kk c x z - nullDir c z‖ :=
            norm_add₃_le
        _ ≤ 4 * (1 / 100) * (13 / 8 + 1 / 100) + 1 / 100 + 1 / 16 :=
            add_le_add (add_le_add hvve hvel) hkn
        _ ≤ 3 / 20 := by norm_num
    have hnl : metricPair metric (vv c x z) (vv c x z) = 0 := by
      rw [← hFy.2.1, S_4_2_sky_branch_v1.pair_frame, hFv, hve, hyy,
        (hγ x _ _ hxR hKk htT).2.2, hkk, ← S_4_2_sky_branch_v1.pair_frame, hFx.2.1]
      exact hnull c z
    exact ⟨hKk, hk50, hW, htb, hy0, hyn, hvn, hFv, hnl⟩
  -- consequences on the velocity factor and the direction coordinates
  have key2 : ∀ (c : Bool × Bool) (x : Point) (z : ℂ × ℂ), ‖x‖ < R / 5 → ‖z.1‖ < 5 / 4 →
      ‖z.2‖ < 5 / 4 →
      17 / 20 ≤ ‖vv c x z (p1Hat c.1, p1Hat c.2)‖ ∧
      ‖vv c x z (p1Other c.1, p1Hat c.2) / vv c x z (p1Hat c.1, p1Hat c.2)‖ < 2 ∧
      ‖vv c x z (p1Hat c.1, p1Other c.2) / vv c x z (p1Hat c.1, p1Hat c.2)‖ < 2 := by
    intro c x z hx hz1 hz2
    obtain ⟨-, -, -, -, -, -, hvn, -, -⟩ := key c x z hx hz1 hz2
    have hcomp : ∀ p : Index, ‖vv c x z p - nullDir c z p‖ ≤ 3 / 20 := fun p =>
      (norm_le_pi_norm (vv c x z - nullDir c z) p).trans hvn
    have hhat : nullDir c z (p1Hat c.1, p1Hat c.2) = 1 := by
      rw [show nullDir c z (p1Hat c.1, p1Hat c.2) =
        p1Spinor c.1 z.1 (p1Hat c.1) * p1Spinor c.2 z.2 (p1Hat c.2) from rfl,
        S_4_2_sky_branch_v1.spin_hat, S_4_2_sky_branch_v1.spin_hat, mul_one]
    have hoh : nullDir c z (p1Other c.1, p1Hat c.2) = z.1 := by
      rw [show nullDir c z (p1Other c.1, p1Hat c.2) =
        p1Spinor c.1 z.1 (p1Other c.1) * p1Spinor c.2 z.2 (p1Hat c.2) from rfl,
        S_4_2_sky_branch_v1.spin_other, S_4_2_sky_branch_v1.spin_hat, mul_one]
    have hho : nullDir c z (p1Hat c.1, p1Other c.2) = z.2 := by
      rw [show nullDir c z (p1Hat c.1, p1Other c.2) =
        p1Spinor c.1 z.1 (p1Hat c.1) * p1Spinor c.2 z.2 (p1Other c.2) from rfl,
        S_4_2_sky_branch_v1.spin_other, S_4_2_sky_branch_v1.spin_hat, one_mul]
    have hs : 17 / 20 ≤ ‖vv c x z (p1Hat c.1, p1Hat c.2)‖ := by
      have h1 := hcomp (p1Hat c.1, p1Hat c.2)
      rw [hhat] at h1
      have h2 := norm_sub_le (vv c x z (p1Hat c.1, p1Hat c.2))
        (vv c x z (p1Hat c.1, p1Hat c.2) - 1)
      rw [sub_sub_cancel, norm_one] at h2
      linarith
    have hspos : 0 < ‖vv c x z (p1Hat c.1, p1Hat c.2)‖ := by linarith
    have hb : ∀ (p : Index) (ζ : ℂ), nullDir c z p = ζ → ‖ζ‖ < 5 / 4 →
        ‖vv c x z p / vv c x z (p1Hat c.1, p1Hat c.2)‖ < 2 := by
      intro p ζ hp hζ
      have h1 := hcomp p
      rw [hp] at h1
      have h2 : ‖vv c x z p‖ ≤ ‖ζ‖ + 3 / 20 := by
        have := norm_add_le (vv c x z p - ζ) ζ
        rw [sub_add_cancel] at this
        linarith
      rw [norm_div, div_lt_iff₀ hspos]
      linarith
    exact ⟨hs, hb _ _ hoh hz1, hb _ _ hho hz2⟩
  have hDopen : IsOpen {q : Point × (ℂ × ℂ) | ‖q.1‖ < R / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧
      ‖q.2.2‖ < 5 / 4} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hhol : ∀ (c : Bool × Bool) (q : Point × (ℂ × ℂ)),
      q ∈ {q : Point × (ℂ × ℂ) | ‖q.1‖ < R / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4} →
      DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) =>
        ((![yy c q.1 q.2 (p1Other c.1, p1Hat c.2), yy c q.1 q.2 (p1Hat c.1, p1Other c.2),
          yy c q.1 q.2 (p1Other c.1, p1Other c.2),
          vv c q.1 q.2 (p1Other c.1, p1Hat c.2) / vv c q.1 q.2 (p1Hat c.1, p1Hat c.2),
          vv c q.1 q.2 (p1Hat c.1, p1Other c.2) / vv c q.1 q.2 (p1Hat c.1, p1Hat c.2)] :
            Fin 5 → ℂ), vv c q.1 q.2 (p1Hat c.1, p1Hat c.2), tt c q.1 q.2)) q := by
    intro c q hq
    have hqD := hq
    obtain ⟨hq1, hq2, hq3⟩ := hq
    obtain ⟨hKk, hk50, hW, htb, -, hyn, -, -, -⟩ := key c q.1 q.2 hq1 hq2 hq3
    obtain ⟨hs, -, -⟩ := key2 c q.1 q.2 hq1 hq2 hq3
    have hxR : ‖q.1‖ < R := by linarith [norm_nonneg q.1]
    -- the direction
    have dk : ∀ q' : Point × (ℂ × ℂ), ‖q'.1‖ < R →
        DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) => kk c q.1 q.2) q' := by
      intro q' hq'
      have hfun : (fun q : Point × (ℂ × ℂ) => kk c q.1 q.2) =
          fun q => (F q.1).mulVec (nullDir c q.2) := funext fun q => hkk c q.1 q.2
      rw [hfun, differentiableAt_pi]
      intro m
      simp only [Matrix.mulVec, dotProduct]
      apply DifferentiableAt.fun_sum
      intro b _
      have h1 := (((hF.2 q'.1 (mem_ball_zero_iff.mpr hq')).1 m b).differentiableAt).comp q'
        differentiableAt_fst
      have h2 := (differentiableAt_pi.mp (S_4_2_sky_branch_v1.nullDir_diff c q'.2) b).comp q'
        differentiableAt_snd
      have h3 := h1.mul h2
      exact h3
    have dkq := dk q hxR
    -- the hit time
    have hWopen : IsOpen {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < K ∧
        1 / 50 < ‖q.2 (p1Hat c.1, p1Hat c.2)‖ ∧
        2 * ‖q.1 (p1Hat c.1, p1Hat c.2)‖ < ‖q.2 (p1Hat c.1, p1Hat c.2)‖ * T} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).inter
          ((isOpen_lt continuous_const
            (continuous_norm.comp ((continuous_apply _).comp continuous_snd))).inter
            (isOpen_lt (continuous_const.mul
              (continuous_norm.comp ((continuous_apply _).comp continuous_fst)))
              ((continuous_norm.comp ((continuous_apply _).comp continuous_snd)).mul
                continuous_const))))
    have hWmem : (q.1, kk c q.1 q.2) ∈ {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < K ∧
        1 / 50 < ‖q.2 (p1Hat c.1, p1Hat c.2)‖ ∧
        2 * ‖q.1 (p1Hat c.1, p1Hat c.2)‖ < ‖q.2 (p1Hat c.1, p1Hat c.2)‖ * T} :=
      ⟨hxR, hKk, hk50, hW⟩
    have dt : DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) => tt c q.1 q.2) q := by
      have h1 := ((hτ (p1Hat c.1, p1Hat c.2)).1 _ hWmem).differentiableAt
        (hWopen.mem_nhds hWmem)
      have hfun : (fun q : Point × (ℂ × ℂ) => tt c q.1 q.2) =
          (fun q : Point × Point => τ (p1Hat c.1, p1Hat c.2) q.1 q.2) ∘
            (fun q : Point × (ℂ × ℂ) => (q.1, kk c q.1 q.2)) :=
        funext fun q => htt c q.1 q.2
      rw [hfun]
      exact h1.comp q (differentiableAt_fst.prodMk dkq)
    have htT : ‖tt c q.1 q.2‖ < T := by linarith [norm_nonneg q.1]
    have hmemF : ((q.1, kk c q.1 q.2, tt c q.1 q.2) : Point × Point × ℂ) ∈ flowDom R K T :=
      ⟨hxR, hKk, htT⟩
    have dinner : DifferentiableAt ℂ
        (fun q : Point × (ℂ × ℂ) => ((q.1, kk c q.1 q.2, tt c q.1 q.2) : Point × Point × ℂ)) q :=
      differentiableAt_fst.prodMk (dkq.prodMk dt)
    have dy : DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) => yy c q.1 q.2) q := by
      have hfun : (fun q : Point × (ℂ × ℂ) => yy c q.1 q.2) =
          (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) ∘
            (fun q : Point × (ℂ × ℂ) => ((q.1, kk c q.1 q.2, tt c q.1 q.2) :
              Point × Point × ℂ)) :=
        funext fun q => hyy c q.1 q.2
      rw [hfun]
      exact (hγa _ hmemF).differentiableAt.comp q dinner
    -- the velocity at the hit
    have dve : DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) => ve c q.1 q.2) q := by
      have h0 := (hγa.fderiv _ hmemF).differentiableAt.comp q dinner
      have h1 := (ContinuousLinearMap.apply ℂ Point
          ((0 : Point), (0 : Point), (1 : ℂ))).differentiableAt.comp q h0
      apply h1.congr_of_eventuallyEq
      filter_upwards [hDopen.mem_nhds hqD] with q' hq'
      obtain ⟨h1', h2', h3'⟩ := hq'
      obtain ⟨hKk', -, -, htb', -, -, -, -, -⟩ := key c q'.1 q'.2 h1' h2' h3'
      have hxR' : ‖q'.1‖ < R := by linarith [norm_nonneg q'.1]
      have htT' : ‖tt c q'.1 q'.2‖ < T := by linarith [norm_nonneg q'.1]
      rw [hve]
      exact (hflowd _ _ _ hxR' hKk' htT').deriv
    -- the frame components
    have hyR : ‖yy c q.1 q.2‖ < R := by linarith [norm_nonneg q.1]
    have hFy := hF.2 (yy c q.1 q.2) (mem_ball_zero_iff.mpr hyR)
    have hdetF : (F (yy c q.1 q.2)).det ≠ 0 := S_4_2_sky_branch_v1.det_ne _ _ hFy.2.1
    have dv : DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) => vv c q.1 q.2) q := by
      have hfun : (fun q : Point × (ℂ × ℂ) => vv c q.1 q.2) =
          fun q => ((F (yy c q.1 q.2))⁻¹).mulVec (ve c q.1 q.2) :=
        funext fun q => hvv c q.1 q.2
      rw [hfun, differentiableAt_pi]
      intro m
      simp only [Matrix.mulVec, dotProduct]
      apply DifferentiableAt.fun_sum
      intro b _
      have h1 := (AnalyticMatrixInverse.analyticAt_inverse_component F hFy.1 hdetF m b
        ).differentiableAt.comp q dy
      have h2 := h1.mul (differentiableAt_pi.mp dve b)
      exact h2
    have dvc := differentiableAt_pi.mp dv
    have hsne : vv c q.1 q.2 (p1Hat c.1, p1Hat c.2) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hs
      linarith
    have ddiv : ∀ p : Index, DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) =>
        vv c q.1 q.2 p / vv c q.1 q.2 (p1Hat c.1, p1Hat c.2)) q := by
      intro p
      have := (dvc p).mul ((dvc (p1Hat c.1, p1Hat c.2)).inv hsne)
      have heq : (fun q : Point × (ℂ × ℂ) =>
          vv c q.1 q.2 p / vv c q.1 q.2 (p1Hat c.1, p1Hat c.2)) =
          (fun q : Point × (ℂ × ℂ) => vv c q.1 q.2 p) *
            (fun q : Point × (ℂ × ℂ) => vv c q.1 q.2 (p1Hat c.1, p1Hat c.2))⁻¹ := by
        funext q
        simp [div_eq_mul_inv]
      rw [heq]
      exact this
    have dw : DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) =>
        ![yy c q.1 q.2 (p1Other c.1, p1Hat c.2), yy c q.1 q.2 (p1Hat c.1, p1Other c.2),
          yy c q.1 q.2 (p1Other c.1, p1Other c.2),
          vv c q.1 q.2 (p1Other c.1, p1Hat c.2) / vv c q.1 q.2 (p1Hat c.1, p1Hat c.2),
          vv c q.1 q.2 (p1Hat c.1, p1Other c.2) / vv c q.1 q.2 (p1Hat c.1, p1Hat c.2)]) q := by
      rw [differentiableAt_pi]
      intro i
      fin_cases i
      · exact differentiableAt_pi.mp dy (p1Other c.1, p1Hat c.2)
      · exact differentiableAt_pi.mp dy (p1Hat c.1, p1Other c.2)
      · exact differentiableAt_pi.mp dy (p1Other c.1, p1Other c.2)
      · exact ddiv (p1Other c.1, p1Hat c.2)
      · exact ddiv (p1Hat c.1, p1Other c.2)
    exact dw.prodMk ((dvc _).prodMk dt)
  obtain ⟨W, hW⟩ : ∃ W : Bool × Bool → Point → ℂ × ℂ → (Fin 5 → ℂ), ∀ c x z, W c x z =
      ![yy c x z (p1Other c.1, p1Hat c.2), yy c x z (p1Hat c.1, p1Other c.2),
        yy c x z (p1Other c.1, p1Other c.2),
        vv c x z (p1Other c.1, p1Hat c.2) / vv c x z (p1Hat c.1, p1Hat c.2),
        vv c x z (p1Hat c.1, p1Other c.2) / vv c x z (p1Hat c.1, p1Hat c.2)] :=
    ⟨_, fun _ _ _ => rfl⟩
  have hbaseW : ∀ (c : Bool × Bool) (x : Point) (z : ℂ × ℂ), ‖x‖ < R / 5 → ‖z.1‖ < 5 / 4 →
      ‖z.2‖ < 5 / 4 → hitBase c (W c x z) = yy c x z := by
    intro c x z hx hz1 hz2
    obtain ⟨-, -, -, -, hy0, -, -, -, -⟩ := key c x z hx hz1 hz2
    obtain ⟨a, b⟩ := c
    rw [hW]
    exact S_4_2_sky_branch_v1.hitBase_eq a b _ _ hy0 rfl rfl rfl
  -- the branch is a hit
  have hspec : ∀ (x : Point) (c : Bool × Bool) (z : ℂ × ℂ), ‖x‖ < r / 5 → ‖z.1‖ < 5 / 4 →
      ‖z.2‖ < 5 / 4 → skyHits F γ Tm r x c z (W c x z) (vv c x z (p1Hat c.1, p1Hat c.2))
        (tt c x z) := by
    intro x c z hx hz1 hz2
    have hx5 : ‖x‖ < R / 5 := by linarith
    obtain ⟨-, -, -, htb, -, hyn, -, hFv, hnl⟩ := key c x z hx5 hz1 hz2
    obtain ⟨hs, hw3, hw4⟩ := key2 c x z hx5 hz1 hz2
    have hsne : vv c x z (p1Hat c.1, p1Hat c.2) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hs
      linarith
    have hbase := hbaseW c x z hx5 hz1 hz2
    refine ⟨⟨?_, ?_, ?_⟩, hsne, ?_, ?_, ?_⟩
    · rw [hbase]
      linarith [norm_nonneg x]
    · rw [hW]
      exact hw3
    · rw [hW]
      exact hw4
    · linarith [norm_nonneg x]
    · rw [hbase, hyy, hkk]
    · unfold canonDir
      rw [hbase, ← hkk, ← hve, ← hFv, ← Matrix.mulVec_smul]
      congr 1
      rw [hW]
      exact hread c (vv c x z) hnl hsne
  -- the hit is unique
  have huniq : ∀ (x : Point) (c : Bool × Bool) (z : ℂ × ℂ), ‖x‖ < r / 5 → ‖z.1‖ < 5 / 4 →
      ‖z.2‖ < 5 / 4 → ∀ (w : Fin 5 → ℂ) (s τ₁ : ℂ), skyHits F γ Tm r x c z w s τ₁ →
        w = W c x z ∧ s = vv c x z (p1Hat c.1, p1Hat c.2) ∧ τ₁ = tt c x z := by
    intro x c z hx hz1 hz2 w s τ₁ hws
    obtain ⟨-, hs0, hτT, hγτ, hdτ⟩ := hws
    have hx5 : ‖x‖ < R / 5 := by linarith
    have hxR : ‖x‖ < R := by linarith [norm_nonneg x]
    obtain ⟨hKk, hk50, -, htb, hy0, hyn, -, hFv, -⟩ := key c x z hx5 hz1 hz2
    have htT : ‖tt c x z‖ < T := by linarith [norm_nonneg x]
    have hτeq : τ₁ = tt c x z := by
      rw [← hkk] at hγτ
      apply hinjT (p1Hat c.1, p1Hat c.2) x (kk c x z) hxR hKk hk50 τ₁ (tt c x z)
        (by linarith) htT
      rw [hγτ, S_4_2_sky_branch_v1.hitBase_hat, ← hyy, hy0]
    subst hτeq
    have hyw : yy c x z = hitBase c w := by rw [hyy, hkk]; exact hγτ
    have hyR : ‖yy c x z‖ < R := by linarith [norm_nonneg x]
    have hFy := hF.2 (yy c x z) (mem_ball_zero_iff.mpr hyR)
    have hdetF : (F (yy c x z)).det ≠ 0 := S_4_2_sky_branch_v1.det_ne _ _ hFy.2.1
    have hvv : vv c x z = s • nullDir c (hitDir w) := by
      have h1 : (F (yy c x z)).mulVec (vv c x z) =
          (F (yy c x z)).mulVec (s • nullDir c (hitDir w)) := by
        rw [hFv, hve, Matrix.mulVec_smul, hyw]
        rw [← hkk] at hdτ
        rw [hdτ]
        rfl
      have h2 := congrArg (fun v => ((F (yy c x z))⁻¹).mulVec v) h1
      simp only [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetF), Matrix.one_mulVec] at h2
      exact h2
    obtain ⟨n1, n2, n3⟩ := S_4_2_sky_branch_v1.nullDir_apply c (hitDir w)
    have hs1 : vv c x z (p1Hat c.1, p1Hat c.2) = s := by
      rw [hvv, Pi.smul_apply, n1, smul_eq_mul, mul_one]
    have hs3 : vv c x z (p1Other c.1, p1Hat c.2) = s * w 3 := by
      rw [hvv, Pi.smul_apply, n2, smul_eq_mul]
      rfl
    have hs4 : vv c x z (p1Hat c.1, p1Other c.2) = s * w 4 := by
      rw [hvv, Pi.smul_apply, n3, smul_eq_mul]
      rfl
    refine ⟨?_, hs1.symm, rfl⟩
    obtain ⟨e0, e1, e2⟩ := S_4_2_sky_branch_v1.hitBase_apply c w
    have f0 : w 0 = yy c x z (p1Other c.1, p1Hat c.2) := by rw [hyw, e0]
    have f1 : w 1 = yy c x z (p1Hat c.1, p1Other c.2) := by rw [hyw, e1]
    have f2 : w 2 = yy c x z (p1Other c.1, p1Other c.2) := by rw [hyw, e2]
    have f3 : w 3 = vv c x z (p1Other c.1, p1Hat c.2) / vv c x z (p1Hat c.1, p1Hat c.2) := by
      rw [hs3, hs1, mul_div_cancel_left₀ _ hs0]
    have f4 : w 4 = vv c x z (p1Hat c.1, p1Other c.2) / vv c x z (p1Hat c.1, p1Hat c.2) := by
      rw [hs4, hs1, mul_div_cancel_left₀ _ hs0]
    rw [hW]
    funext i
    fin_cases i <;> simp [f0, f1, f2, f3, f4]
  have hbr : ∀ (x : Point) (c : Bool × Bool) (z : ℂ × ℂ), ‖x‖ < r / 5 → ‖z.1‖ < 5 / 4 →
      ‖z.2‖ < 5 / 4 → skyBranch F γ Tm r x c z =
        (W c x z, vv c x z (p1Hat c.1, p1Hat c.2), tt c x z) := by
    intro x c z hx hz1 hz2
    have h := Classical.epsilon_spec
      (p := fun p : (Fin 5 → ℂ) × ℂ × ℂ => skyHits F γ Tm r x c z p.1 p.2.1 p.2.2)
      ⟨(W c x z, vv c x z (p1Hat c.1, p1Hat c.2), tt c x z), hspec x c z hx hz1 hz2⟩
    obtain ⟨h1, h2, h3⟩ := huniq x c z hx hz1 hz2 _ _ _ h
    exact Prod.ext h1 (Prod.ext h2 h3)
  refine ⟨fun x c z hx hz1 hz2 => ⟨?_, ?_⟩, fun c => ?_⟩
  · rw [hbr x c z hx hz1 hz2]
    exact hspec x c z hx hz1 hz2
  · intro w s τ₁ hws
    rw [hbr x c z hx hz1 hz2]
    exact huniq x c z hx hz1 hz2 w s τ₁ hws
  · intro q hq
    have hq5 : q ∈ {q : Point × (ℂ × ℂ) | ‖q.1‖ < R / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧
        ‖q.2.2‖ < 5 / 4} := ⟨by have := hq.1; linarith, hq.2.1, hq.2.2⟩
    have hd := (hhol c q hq5).differentiableWithinAt
      (s := {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4})
    refine hd.congr (fun q' hq' => ?_) ?_
    · rw [hbr q'.1 c q'.2 hq'.1 hq'.2.1 hq'.2.2, hW]
    · rw [hbr q.1 c q.2 hq.1 hq.2.1 hq.2.2, hW]

end ProjectiveTwistorEinsteinGerms.Cards
