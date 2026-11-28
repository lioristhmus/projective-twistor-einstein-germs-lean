module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_torus_kernel_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_cech_coeff_hasSum
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The `(k₀, k₁, j)` term of the expanded kernel. -/
def S_3_1_cech_torus_kernel_hasSum_v1.term (F : CechPt → ℂ) (x : CechFiber) (E : ℕ → ℂ → ℂ)
    (i : ℕ × ℕ × ℕ) (q : CechPt) : ℂ :=
  x 0 ^ i.1 * x 1 ^ i.2.1 *
    (q.1 0 ^ (-(i.1 : ℤ)) * q.1 1 ^ (-(i.2.1 : ℤ)) * (E i.2.2 q.2 * F q))

theorem S_3_1_cech_torus_kernel_hasSum_v1.coeff_term (F : CechPt → ℂ) (r t : ℝ) (h₀ : ℤ)
    (x : CechFiber) (a : ℕ → ℂ) (E : ℕ → ℂ → ℂ) (e : ℕ → ℤ)
    (hE : ∀ (j : ℕ) (z : ℂ), z ^ (-h₀ - 1) * E j z = a j * z ^ (-(e j) - 1))
    (i : ℕ × ℕ × ℕ) :
    cechCoeff r t 0 0 h₀ (S_3_1_cech_torus_kernel_hasSum_v1.term F x E i) =
      (x 0 ^ i.1 * x 1 ^ i.2.1 * a i.2.2) *
        cechCoeff r t (i.1 + i.2.1) i.2.1 (e i.2.2) F := by
  have hpt : ∀ w0 w1 z : ℂ,
      w0 ^ (-((0 - 0 : ℕ) : ℤ) - 1) * w1 ^ (-((0 : ℕ) : ℤ) - 1) * z ^ (-h₀ - 1) *
          S_3_1_cech_torus_kernel_hasSum_v1.term F x E i (![w0, w1], z) =
        (x 0 ^ i.1 * x 1 ^ i.2.1 * a i.2.2) *
          (w0 ^ (-((i.1 + i.2.1 - i.2.1 : ℕ) : ℤ) - 1) * w1 ^ (-(i.2.1 : ℤ) - 1) *
            z ^ (-(e i.2.2) - 1) * F (![w0, w1], z)) := by
    intro w0 w1 z
    have e0 : w0 ^ (-((i.1 + i.2.1 - i.2.1 : ℕ) : ℤ) - 1) =
        w0 ^ (-((0 - 0 : ℕ) : ℤ) - 1) * w0 ^ (-(i.1 : ℤ)) := by
      rw [← zpow_add' (Or.inr (Or.inl
        (show -((0 - 0 : ℕ) : ℤ) - 1 + -(i.1 : ℤ) ≠ 0 by omega)))]
      congr 1
      omega
    have e1 : w1 ^ (-(i.2.1 : ℤ) - 1) =
        w1 ^ (-((0 : ℕ) : ℤ) - 1) * w1 ^ (-(i.2.1 : ℤ)) := by
      rw [← zpow_add' (Or.inr (Or.inl
        (show -((0 : ℕ) : ℤ) - 1 + -(i.2.1 : ℤ) ≠ 0 by omega)))]
      congr 1
      omega
    show w0 ^ (-((0 - 0 : ℕ) : ℤ) - 1) * w1 ^ (-((0 : ℕ) : ℤ) - 1) * z ^ (-h₀ - 1) *
        (x 0 ^ i.1 * x 1 ^ i.2.1 * (w0 ^ (-(i.1 : ℤ)) * w1 ^ (-(i.2.1 : ℤ)) *
          (E i.2.2 z * F (![w0, w1], z)))) = _
    rw [e0, e1]
    linear_combination (x 0 ^ i.1 * x 1 ^ i.2.1 * (w0 ^ (-((0 - 0 : ℕ) : ℤ) - 1) *
      w0 ^ (-(i.1 : ℤ))) * (w1 ^ (-((0 : ℕ) : ℤ) - 1) * w1 ^ (-(i.2.1 : ℤ))) *
        F (![w0, w1], z)) * hE i.2.2 z
  unfold cechCoeff
  rw [mul_left_comm, ← circleIntegral.integral_const_mul (x 0 ^ i.1 * x 1 ^ i.2.1 * a i.2.2)]
  congr 1
  congr 1
  funext z
  rw [← circleIntegral.integral_const_mul (x 0 ^ i.1 * x 1 ^ i.2.1 * a i.2.2)]
  congr 1
  funext w1
  rw [← circleIntegral.integral_const_mul (x 0 ^ i.1 * x 1 ^ i.2.1 * a i.2.2)]
  congr 1
  funext w0
  exact hpt w0 w1 z

theorem S_3_1_cech_torus_kernel_hasSum_v1.geo (y w : ℂ) (h : ‖y‖ < ‖w‖) :
    HasSum (fun k : ℕ => y ^ k * w ^ (-(k : ℤ))) (1 - y / w)⁻¹ := by
  have hw : w ≠ 0 := norm_pos_iff.1 ((norm_nonneg y).trans_lt h)
  have h1 : ‖y / w‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hw)]
    exact h
  convert hasSum_geometric_of_norm_lt_one h1 using 1
  funext k
  rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]

theorem S_3_1_cech_torus_kernel_hasSum_v1.geo_norm (y w : ℂ) (r : ℝ) (hw : ‖w‖ = r) (k : ℕ) :
    ‖y ^ k * w ^ (-(k : ℤ))‖ = (‖y‖ / r) ^ k := by
  rw [norm_mul, norm_pow, norm_zpow, hw, zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv]

theorem S_3_1_cech_torus_kernel_hasSum_v1.term_eq (F : CechPt → ℂ) (x : CechFiber)
    (E : ℕ → ℂ → ℂ) (i : ℕ × ℕ × ℕ) (w0 w1 z : ℂ) :
    S_3_1_cech_torus_kernel_hasSum_v1.term F x E i (![w0, w1], z) =
      (x 0 ^ i.1 * w0 ^ (-(i.1 : ℤ))) *
        ((x 1 ^ i.2.1 * w1 ^ (-(i.2.1 : ℤ))) * (E i.2.2 z * F (![w0, w1], z))) := by
  show x 0 ^ i.1 * x 1 ^ i.2.1 * (w0 ^ (-(i.1 : ℤ)) * w1 ^ (-(i.2.1 : ℤ)) *
    (E i.2.2 z * F (![w0, w1], z))) = _
  ring

theorem S_3_1_cech_torus_kernel_hasSum_v1.bound (F : CechPt → ℂ) (r t : ℝ)
    (hF : ContinuousOn F {q : CechPt | ‖q.1 0‖ = r ∧ ‖q.1 1‖ = r ∧ ‖q.2‖ = t}) :
    ∃ M, ∀ w0 w1 z : ℂ, ‖w0‖ = r → ‖w1‖ = r → ‖z‖ = t → ‖F (![w0, w1], z)‖ ≤ M := by
  have hm : Continuous (fun p : ℂ × ℂ × ℂ => ((![p.1, p.2.1] : CechFiber), p.2.2)) :=
    (continuous_pi (Fin.forall_fin_two.2
      ⟨continuous_fst, continuous_fst.comp continuous_snd⟩)).prodMk
      (continuous_snd.comp continuous_snd)
  have hK : IsCompact ((fun p : ℂ × ℂ × ℂ => ((![p.1, p.2.1] : CechFiber), p.2.2)) ''
      (Metric.sphere (0 : ℂ) r ×ˢ (Metric.sphere (0 : ℂ) r ×ˢ Metric.sphere (0 : ℂ) t))) :=
    ((isCompact_sphere 0 r).prod ((isCompact_sphere 0 r).prod (isCompact_sphere 0 t))).image hm
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF.mono (by
    rintro _ ⟨p, ⟨h0, h1, h2⟩, rfl⟩
    exact show ‖p.1‖ = r ∧ ‖p.2.1‖ = r ∧ ‖p.2.2‖ = t from
      ⟨mem_sphere_zero_iff_norm.1 h0, mem_sphere_zero_iff_norm.1 h1,
        mem_sphere_zero_iff_norm.1 h2⟩))
  exact ⟨M, fun w0 w1 z h0 h1 hz => hM (![w0, w1], z) ⟨(w0, w1, z),
    ⟨mem_sphere_zero_iff_norm.2 h0, mem_sphere_zero_iff_norm.2 h1,
      mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩⟩

theorem S_3_1_cech_torus_kernel_hasSum_v1.cont (F : CechPt → ℂ) (r t : ℝ) (x : CechFiber)
    (E : ℕ → ℂ → ℂ) (i : ℕ × ℕ × ℕ) (hr : 0 < r) (ht : 0 < t)
    (hF : ContinuousOn F {q : CechPt | ‖q.1 0‖ = r ∧ ‖q.1 1‖ = r ∧ ‖q.2‖ = t})
    (hE : ∀ j, ContinuousOn (E j) (Metric.sphere 0 t)) :
    Continuous (fun θ : ℝ × ℝ × ℝ => S_3_1_cech_torus_kernel_hasSum_v1.term F x E i
      (![circleMap 0 r θ.1, circleMap 0 r θ.2.1], circleMap 0 t θ.2.2)) := by
  have c0 : Continuous (fun θ : ℝ × ℝ × ℝ => circleMap 0 r θ.1) :=
    (continuous_circleMap 0 r).comp continuous_fst
  have c1 : Continuous (fun θ : ℝ × ℝ × ℝ => circleMap 0 r θ.2.1) :=
    (continuous_circleMap 0 r).comp (continuous_fst.comp continuous_snd)
  have c2 : Continuous (fun θ : ℝ × ℝ × ℝ => circleMap 0 t θ.2.2) :=
    (continuous_circleMap 0 t).comp (continuous_snd.comp continuous_snd)
  have cq : Continuous (fun θ : ℝ × ℝ × ℝ =>
      ((![circleMap 0 r θ.1, circleMap 0 r θ.2.1] : CechFiber), circleMap 0 t θ.2.2)) :=
    (continuous_pi (Fin.forall_fin_two.2 ⟨c0, c1⟩)).prodMk c2
  have cF : Continuous (fun θ : ℝ × ℝ × ℝ =>
      F (![circleMap 0 r θ.1, circleMap 0 r θ.2.1], circleMap 0 t θ.2.2)) :=
    hF.comp_continuous cq (fun θ => show ‖circleMap 0 r θ.1‖ = r ∧
        ‖circleMap 0 r θ.2.1‖ = r ∧ ‖circleMap 0 t θ.2.2‖ = t from
      ⟨by rw [norm_circleMap_zero, abs_of_pos hr], by rw [norm_circleMap_zero, abs_of_pos hr],
        by rw [norm_circleMap_zero, abs_of_pos ht]⟩)
  have cE : Continuous (fun θ : ℝ × ℝ × ℝ => E i.2.2 (circleMap 0 t θ.2.2)) :=
    (hE i.2.2).comp_continuous c2 (fun θ => circleMap_mem_sphere 0 ht.le θ.2.2)
  exact continuous_const.mul (((c0.zpow₀ _ (fun _ => Or.inl (circleMap_ne_center hr.ne'))).mul
    (c1.zpow₀ _ (fun _ => Or.inl (circleMap_ne_center hr.ne')))).mul (cE.mul cF))

/-- Product of three absolutely convergent series over `ℕ³`. -/
theorem S_3_1_cech_torus_kernel_hasSum_v1.prod3 (f0 f1 g : ℕ → ℂ) (s0 s1 sg : ℂ)
    (h0 : HasSum f0 s0) (h1 : HasSum f1 s1) (hg : HasSum g sg)
    (n0 : Summable fun k => ‖f0 k‖) (n1 : Summable fun k => ‖f1 k‖)
    (ng : Summable fun k => ‖g k‖) :
    HasSum (fun i : ℕ × ℕ × ℕ => f0 i.1 * (f1 i.2.1 * g i.2.2)) (s0 * (s1 * sg)) :=
  h0.mul (h1.mul hg (summable_mul_of_summable_norm n1 ng))
    (summable_mul_of_summable_norm n0 (n1.mul_norm ng))

theorem S_3_1_cech_torus_kernel_hasSum_v1.pt_hasSum (F : CechPt → ℂ) (r t : ℝ) (x : CechFiber)
    (E : ℕ → ℂ → ℂ) (K : ℂ → ℂ) (v : ℕ → ℝ) (hr : 0 < r) (hx : ‖x‖ < r) (hv : Summable v)
    (hEv : ∀ (j : ℕ) (z : ℂ), ‖z‖ = t → ‖E j z‖ ≤ v j)
    (hK : ∀ z : ℂ, ‖z‖ = t → HasSum (fun j => E j z) (K z))
    (w0 w1 z : ℂ) (h0 : ‖w0‖ = r) (h1 : ‖w1‖ = r) (hz : ‖z‖ = t) :
    HasSum (fun i => S_3_1_cech_torus_kernel_hasSum_v1.term F x E i (![w0, w1], z))
      ((1 - x 0 / w0)⁻¹ * ((1 - x 1 / w1)⁻¹ * (K z * F (![w0, w1], z)))) := by
  have hx0 : ‖x 0‖ < r := lt_of_le_of_lt (norm_le_pi_norm x 0) hx
  have hx1 : ‖x 1‖ < r := lt_of_le_of_lt (norm_le_pi_norm x 1) hx
  have n0 : Summable (fun k : ℕ => ‖x 0 ^ k * w0 ^ (-(k : ℤ))‖) :=
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hr.le)
      ((div_lt_one hr).2 hx0)).congr
      (fun k => (S_3_1_cech_torus_kernel_hasSum_v1.geo_norm (x 0) w0 r h0 k).symm)
  have n1 : Summable (fun k : ℕ => ‖x 1 ^ k * w1 ^ (-(k : ℤ))‖) :=
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hr.le)
      ((div_lt_one hr).2 hx1)).congr
      (fun k => (S_3_1_cech_torus_kernel_hasSum_v1.geo_norm (x 1) w1 r h1 k).symm)
  have nE : Summable (fun j : ℕ => ‖E j z * F (![w0, w1], z)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun j => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hEv j z hz) (norm_nonneg _))
      (hv.mul_right ‖F (![w0, w1], z)‖)
  have g0 : HasSum (fun k : ℕ => x 0 ^ k * w0 ^ (-(k : ℤ))) (1 - x 0 / w0)⁻¹ :=
    S_3_1_cech_torus_kernel_hasSum_v1.geo (x 0) w0 (by rw [h0]; exact hx0)
  have g1 : HasSum (fun k : ℕ => x 1 ^ k * w1 ^ (-(k : ℤ))) (1 - x 1 / w1)⁻¹ :=
    S_3_1_cech_torus_kernel_hasSum_v1.geo (x 1) w1 (by rw [h1]; exact hx1)
  have gE : HasSum (fun j : ℕ => E j z * F (![w0, w1], z)) (K z * F (![w0, w1], z)) :=
    (hK z hz).mul_right (F (![w0, w1], z))
  have H := S_3_1_cech_torus_kernel_hasSum_v1.prod3 _ _ _ _ _ _ g0 g1 gE n0 n1 nE
  exact H.congr_fun (fun i => S_3_1_cech_torus_kernel_hasSum_v1.term_eq F x E i w0 w1 z)

theorem S_3_1_cech_torus_kernel_hasSum_v1.pt_bound (F : CechPt → ℂ) (r t M : ℝ) (x : CechFiber)
    (E : ℕ → ℂ → ℂ) (v : ℕ → ℝ) (hr : 0 < r)
    (hEv : ∀ (j : ℕ) (z : ℂ), ‖z‖ = t → ‖E j z‖ ≤ v j)
    (w0 w1 z : ℂ) (h0 : ‖w0‖ = r) (h1 : ‖w1‖ = r) (hz : ‖z‖ = t)
    (hM : ‖F (![w0, w1], z)‖ ≤ M) (i : ℕ × ℕ × ℕ) :
    ‖S_3_1_cech_torus_kernel_hasSum_v1.term F x E i (![w0, w1], z)‖ ≤
      (‖x 0‖ / r) ^ i.1 * ((‖x 1‖ / r) ^ i.2.1 * (v i.2.2 * M)) := by
  rw [S_3_1_cech_torus_kernel_hasSum_v1.term_eq, norm_mul (x 0 ^ i.1 * w0 ^ (-(i.1 : ℤ))),
    norm_mul (x 1 ^ i.2.1 * w1 ^ (-(i.2.1 : ℤ))), norm_mul (E i.2.2 z),
    S_3_1_cech_torus_kernel_hasSum_v1.geo_norm _ _ r h0,
    S_3_1_cech_torus_kernel_hasSum_v1.geo_norm _ _ r h1]
  have hv0 : 0 ≤ v i.2.2 := (norm_nonneg _).trans (hEv i.2.2 z hz)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul (hEv i.2.2 z hz) hM (norm_nonneg _) hv0)
    (pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _))
    (pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _)

theorem S_3_1_cech_torus_kernel_hasSum_v1 (hsum : T_3_1_cech_coeff_hasSum) :
    T_3_1_cech_torus_kernel_hasSum := by
  unfold T_3_1_cech_torus_kernel_hasSum
  intro F r t h₀ x a E K v e hr ht hx hF hv hEv hK hEc hE
  have hs := hsum
  unfold T_3_1_cech_coeff_hasSum at hs
  obtain ⟨M, hM⟩ := S_3_1_cech_torus_kernel_hasSum_v1.bound F r t hF
  have hnr : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun _ => by
    rw [norm_circleMap_zero, abs_of_pos hr]
  have hnt : ∀ θ : ℝ, ‖circleMap 0 t θ‖ = t := fun _ => by
    rw [norm_circleMap_zero, abs_of_pos ht]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ _ _ (hnr 0) (hnr 0) (hnt 0))
  have hv0 : ∀ j, 0 ≤ v j := fun j => (norm_nonneg _).trans (hEv j _ (hnt 0))
  have q0 : ∀ k : ℕ, 0 ≤ (‖x 0‖ / r) ^ k := fun _ => pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _
  have q1 : ∀ k : ℕ, 0 ≤ (‖x 1‖ / r) ^ k := fun _ => pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _
  have g0 : Summable (fun k : ℕ => (‖x 0‖ / r) ^ k) :=
    summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hr.le)
      ((div_lt_one hr).2 (lt_of_le_of_lt (norm_le_pi_norm x 0) hx))
  have g1 : Summable (fun k : ℕ => (‖x 1‖ / r) ^ k) :=
    summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hr.le)
      ((div_lt_one hr).2 (lt_of_le_of_lt (norm_le_pi_norm x 1) hx))
  have hu : Summable (fun i : ℕ × ℕ × ℕ =>
      (‖x 0‖ / r) ^ i.1 * ((‖x 1‖ / r) ^ i.2.1 * (v i.2.2 * M))) :=
    g0.mul_of_nonneg (g1.mul_of_nonneg (hv.mul_right M) q1 (fun j => mul_nonneg (hv0 j) hM0)) q0
      (fun _ => mul_nonneg (q1 _) (mul_nonneg (hv0 _) hM0))
  have H := hs (ℕ × ℕ × ℕ) r t (S_3_1_cech_torus_kernel_hasSum_v1.term F x E)
    (fun q : CechPt => (1 - x 0 / q.1 0)⁻¹ * ((1 - x 1 / q.1 1)⁻¹ * (K q.2 * F q)))
    (fun i => (‖x 0‖ / r) ^ i.1 * ((‖x 1‖ / r) ^ i.2.1 * (v i.2.2 * M))) hr ht
    (fun i => S_3_1_cech_torus_kernel_hasSum_v1.cont F r t x E i hr ht hF hEc) hu
    (fun i θ0 θ1 θ2 => S_3_1_cech_torus_kernel_hasSum_v1.pt_bound F r t M x E v hr hEv _ _ _
      (hnr θ0) (hnr θ1) (hnt θ2) (hM _ _ _ (hnr θ0) (hnr θ1) (hnt θ2)) i)
    (fun θ0 θ1 θ2 => S_3_1_cech_torus_kernel_hasSum_v1.pt_hasSum F r t x E K v hr hx hv hEv hK
      _ _ _ (hnr θ0) (hnr θ1) (hnt θ2)) 0 0 h₀
  refine H.congr_fun (fun i => ?_)
  rw [S_3_1_cech_torus_kernel_hasSum_v1.coeff_term F r t h₀ x a E e hE i]
  ring

end ProjectiveTwistorEinsteinGerms.Cards
