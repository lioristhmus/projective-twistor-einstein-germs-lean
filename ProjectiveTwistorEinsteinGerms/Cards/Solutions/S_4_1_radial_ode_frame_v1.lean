module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_radial_ode_frame
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.TangentCone.Real

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- The radial connection matrix `Γx(y)_{ij} = Σ_a Γ^i_{aj}(y) x^a`. -/
def S_4_1_radial_ode_frame_v1.gx (g : MetricField) (x y : Point) : Matrix Index Index ℂ :=
  Matrix.of fun i j => ∑ a : Index,
    connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a j i * x a

theorem S_4_1_radial_ode_frame_v1.smul_mem_ball {r t : ℝ} {x : Point}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ Metric.ball (0 : Point) r) :
    (t : ℂ) • x ∈ Metric.ball (0 : Point) r := by
  rw [mem_ball_zero_iff] at hx ⊢
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)
    _ < r := by rw [one_mul]; exact hx

theorem S_4_1_radial_ode_frame_v1.line_hasDerivAt (f : Point → ℂ) (x : Point) (t : ℝ)
    (hf : DifferentiableAt ℂ f ((t : ℂ) • x)) :
    HasDerivAt (fun u : ℝ => f ((u : ℂ) • x)) (fderiv ℂ f ((t : ℂ) • x) x) t := by
  have hl : HasDerivAt (fun u : ℝ => (u : ℂ) • x) x t := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const x
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at h
    exact h
  exact (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hl

theorem S_4_1_radial_ode_frame_v1.coordPartial_eq_fderiv (f : Point → ℂ) (x : Point)
    (hf : DifferentiableAt ℂ f x) (i : Index) :
    coordPartial i f x = fderiv ℂ f x (Pi.single i (1 : ℂ)) := by
  have hl : (fun t : ℂ => f (shift x i t)) =
      f ∘ (fun t : ℂ => x + t • Pi.single i (1 : ℂ)) := by
    funext t
    show f (shift x i t) = f (x + t • Pi.single i (1 : ℂ))
    congr 1
    funext j
    show x j + (if j = i then t else 0) = x j + t * (Pi.single i (1 : ℂ) : Point) j
    split_ifs with hji
    · rw [hji, Pi.single_eq_same, mul_one]
    · rw [Pi.single_eq_of_ne hji, mul_zero]
  have hd : HasDerivAt (fun t : ℂ => x + t • Pi.single i (1 : ℂ)) (Pi.single i (1 : ℂ)) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single i (1 : ℂ) : Point)).const_add x
    rw [one_smul] at h
    exact h
  have hx : (fun t : ℂ => x + t • Pi.single i (1 : ℂ)) 0 = x := by
    show x + (0 : ℂ) • Pi.single i (1 : ℂ) = x
    rw [zero_smul, add_zero]
  have hf' : DifferentiableAt ℂ f ((fun t : ℂ => x + t • Pi.single i (1 : ℂ)) 0) := by
    rw [hx]
    exact hf
  have hc := hf'.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hd
  unfold coordPartial
  rw [hl, hc.deriv]
  exact congrArg (fun z => fderiv ℂ f z (Pi.single i (1 : ℂ))) hx

theorem S_4_1_radial_ode_frame_v1.clm_apply_sum (L : Point →L[ℂ] ℂ) (v : Point) :
    L v = ∑ p : Index, L (Pi.single p (1 : ℂ)) * v p := by
  calc
    L v = L (∑ p : Index, v p • Pi.single p (1 : ℂ)) := congrArg L (pi_eq_sum_univ' v)
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [map_smul, smul_eq_mul, mul_comm]

/-- Metric compatibility contracted with the radial direction, in matrix form. -/
theorem S_4_1_radial_ode_frame_v1.compat_contract (Γ : Index → Index → Index → ℂ)
    (G : Matrix Index Index ℂ) (x : Point) (m n : Index) :
    (∑ c : Index, ((∑ e : Index, Γ c m e * G e n) + ∑ e : Index, G m e * Γ c n e) * x c) =
      ((Matrix.of fun i j => ∑ a : Index, Γ a j i * x a)ᵀ * G +
        G * Matrix.of fun i j => ∑ a : Index, Γ a j i * x a) m n := by
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun a _ => by ring))
  · simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun e _ => Finset.sum_congr rfl (fun a _ => by ring))

/-- The radial transport equation in matrix form. -/
theorem S_4_1_radial_ode_frame_v1.ode_matrix (Γ : Index → Index → Index → ℂ)
    (Y : Matrix Index Index ℂ) (x : Point) (m k : Index) :
    -(∑ a : Index, ∑ b : Index, Γ a b m * x a * Y b k) =
      (-((Matrix.of fun i j => ∑ a : Index, Γ a j i * x a) * Y)) m k := by
  rw [Matrix.neg_apply, Matrix.mul_apply]
  simp only [Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem S_4_1_radial_ode_frame_v1.zero_identity (Γx G Y : Matrix Index Index ℂ) :
    (-(Γx * Y))ᵀ * G * Y + Yᵀ * (Γxᵀ * G + G * Γx) * Y + Yᵀ * G * (-(Γx * Y)) = 0 := by
  rw [Matrix.transpose_neg, Matrix.transpose_mul]
  noncomm_ring

/-- Entrywise derivative of `Aᵀ B C`. -/
theorem S_4_1_radial_ode_frame_v1.triple (A B C : ℝ → Matrix Index Index ℂ)
    (A' B' C' : Matrix Index Index ℂ) (s : Set ℝ) (t : ℝ)
    (hA : ∀ i j, HasDerivWithinAt (fun u => A u i j) (A' i j) s t)
    (hB : ∀ i j, HasDerivWithinAt (fun u => B u i j) (B' i j) s t)
    (hC : ∀ i j, HasDerivWithinAt (fun u => C u i j) (C' i j) s t) (k l : Index) :
    HasDerivWithinAt (fun u => ((A u)ᵀ * B u * C u) k l)
      ((A'ᵀ * B t * C t + (A t)ᵀ * B' * C t + (A t)ᵀ * B t * C') k l) s t := by
  have h : HasDerivWithinAt (fun u => ∑ n : Index, (∑ m : Index, A u m k * B u m n) * C u n l)
      (∑ n : Index, ((∑ m : Index, (A' m k * B t m n + A t m k * B' m n)) * C t n l +
        (∑ m : Index, A t m k * B t m n) * C' n l)) s t := by
    apply HasDerivWithinAt.fun_sum
    intro n _
    apply HasDerivWithinAt.fun_mul _ (hC n l)
    apply HasDerivWithinAt.fun_sum
    intro m _
    exact (hA m k).fun_mul (hB m n)
  convert h using 1
  · funext u
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_add_distrib, add_mul]

theorem S_4_1_radial_ode_frame_v1 : T_4_1_radial_ode_frame := by
  unfold T_4_1_radial_ode_frame
  intro g r F Y hr hg0 hg hF hY
  unfold IsRadialFrameOn
  refine ⟨?_, ?_⟩
  · have h0 := (hY 0 (Metric.mem_ball_self hr)).2.1 0 ⟨le_rfl, zero_le_one⟩
    rw [Complex.ofReal_zero, zero_smul] at h0
    rw [h0]
    exact (hY 0 (Metric.mem_ball_self hr)).1
  · intro x hx
    obtain ⟨hY0, hFY, hYd⟩ := hY x hx
    have hF1 : F x = Y x 1 := by
      have h := hFY 1 ⟨zero_le_one, le_rfl⟩
      rw [Complex.ofReal_one, one_smul] at h
      exact h
    have hYd' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, HasDerivWithinAt (fun u => Y x u i j)
        ((-(S_4_1_radial_ode_frame_v1.gx g x ((t : ℂ) • x) * Y x t)) i j) (Icc (0 : ℝ) 1) t := by
      intro t ht i j
      exact (hYd t ht i j).congr_deriv (S_4_1_radial_ode_frame_v1.ode_matrix
        (connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
          ((t : ℂ) • x)) (Y x t) x i j)
    have hgd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, HasDerivWithinAt (fun u : ℝ => g ((u : ℂ) • x) i j)
        (((S_4_1_radial_ode_frame_v1.gx g x ((t : ℂ) • x))ᵀ * g ((t : ℂ) • x) +
          g ((t : ℂ) • x) * S_4_1_radial_ode_frame_v1.gx g x ((t : ℂ) • x)) i j)
        (Icc (0 : ℝ) 1) t := by
      intro t ht i j
      have hy := S_4_1_radial_ode_frame_v1.smul_mem_ball ht hx
      obtain ⟨hga, hdet, -⟩ := hg _ hy
      have hdiff : DifferentiableAt ℂ (fun z => g z i j) ((t : ℂ) • x) :=
        (hga i j).differentiableAt
      have hsym : ∀ᶠ z in 𝓝 ((t : ℂ) • x), ∀ b c, g z b c = g z c b :=
        Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) (fun z hz => (hg z hz).2.2)
      have hval : fderiv ℂ (fun z => g z i j) ((t : ℂ) • x) x =
          ((S_4_1_radial_ode_frame_v1.gx g x ((t : ℂ) • x))ᵀ * g ((t : ℂ) • x) +
            g ((t : ℂ) • x) * S_4_1_radial_ode_frame_v1.gx g x ((t : ℂ) • x)) i j := by
        rw [S_4_1_radial_ode_frame_v1.clm_apply_sum (fderiv ℂ (fun z => g z i j) ((t : ℂ) • x)) x]
        have hc : ∀ c : Index, fderiv ℂ (fun z => g z i j) ((t : ℂ) • x) (Pi.single c 1) * x c =
            ((∑ e : Index, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                ((t : ℂ) • x) c i e * g ((t : ℂ) • x) e j) +
              ∑ e : Index, g ((t : ℂ) • x) i e *
                connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
                  ((t : ℂ) • x) c j e) * x c := by
          intro c
          rw [← S_4_1_radial_ode_frame_v1.coordPartial_eq_fderiv _ _ hdiff c,
            ActualMetricCompatibility.actual_metric_compatible g _ hdet hsym c i j]
        rw [Finset.sum_congr rfl (fun c _ => hc c)]
        exact S_4_1_radial_ode_frame_v1.compat_contract
          (connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) ((t : ℂ) • x))
          (g ((t : ℂ) • x)) x i j
      exact (S_4_1_radial_ode_frame_v1.line_hasDerivAt _ x t hdiff).hasDerivWithinAt.congr_deriv hval
    refine ⟨hF x hx, ?_, ?_⟩
    · ext k l
      have hq : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
          (fun u : ℝ => ((Y x u)ᵀ * g ((u : ℂ) • x) * Y x u) k l) 0 (Icc (0 : ℝ) 1) t := by
        intro t ht
        have h := S_4_1_radial_ode_frame_v1.triple (Y x) (fun u : ℝ => g ((u : ℂ) • x)) (Y x)
          (-(S_4_1_radial_ode_frame_v1.gx g x ((t : ℂ) • x) * Y x t))
          ((S_4_1_radial_ode_frame_v1.gx g x ((t : ℂ) • x))ᵀ * g ((t : ℂ) • x) +
            g ((t : ℂ) • x) * S_4_1_radial_ode_frame_v1.gx g x ((t : ℂ) • x))
          (-(S_4_1_radial_ode_frame_v1.gx g x ((t : ℂ) • x) * Y x t)) (Icc (0 : ℝ) 1) t
          (hYd' t ht) (hgd t ht) (hYd' t ht) k l
        have hz : ((-(S_4_1_radial_ode_frame_v1.gx g x ((t : ℂ) • x) * Y x t))ᵀ *
            g ((t : ℂ) • x) * Y x t +
          (Y x t)ᵀ * ((S_4_1_radial_ode_frame_v1.gx g x ((t : ℂ) • x))ᵀ * g ((t : ℂ) • x) +
            g ((t : ℂ) • x) * S_4_1_radial_ode_frame_v1.gx g x ((t : ℂ) • x)) * Y x t +
          (Y x t)ᵀ * g ((t : ℂ) • x) *
            (-(S_4_1_radial_ode_frame_v1.gx g x ((t : ℂ) • x) * Y x t))) k l = 0 := by
          rw [S_4_1_radial_ode_frame_v1.zero_identity, Matrix.zero_apply]
        exact h.congr_deriv hz
      have hmv := norm_image_sub_le_of_norm_deriv_le_segment'
        (f := fun u : ℝ => ((Y x u)ᵀ * g ((u : ℂ) • x) * Y x u) k l) (C := 0) hq
        (fun _ _ => (norm_zero (E := ℂ)).le)
      have h10 : ‖((Y x 1)ᵀ * g (((1 : ℝ) : ℂ) • x) * Y x 1) k l -
          ((Y x 0)ᵀ * g (((0 : ℝ) : ℂ) • x) * Y x 0) k l‖ ≤ 0 * (1 - 0) :=
        hmv 1 ⟨zero_le_one, le_rfl⟩
      rw [zero_mul] at h10
      have h10' := sub_eq_zero.mp (norm_le_zero_iff.mp h10)
      rw [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, hY0, hg0, ← hF1,
        Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at h10'
      exact h10'
    · intro m k
      have hd : HasDerivWithinAt (fun u : ℝ => F ((u : ℂ) • x) m k)
          (fderiv ℂ (fun y => F y m k) (((1 : ℝ) : ℂ) • x) x) (Icc (0 : ℝ) 1) 1 :=
        (S_4_1_radial_ode_frame_v1.line_hasDerivAt (fun y => F y m k) x 1 (by
          rw [Complex.ofReal_one, one_smul]
          exact (hF x hx m k).differentiableAt)).hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun u => Y x u m k)
          (fderiv ℂ (fun y => F y m k) (((1 : ℝ) : ℂ) • x) x) (Icc (0 : ℝ) 1) 1 :=
        hd.congr_of_mem (fun u hu => congrFun (congrFun (hFY u hu).symm m) k)
          ⟨zero_le_one, le_rfl⟩
      have heq := UniqueDiffWithinAt.eq_deriv (Icc (0 : ℝ) 1)
        (uniqueDiffOn_Icc_zero_one 1 ⟨zero_le_one, le_rfl⟩) hd2 (hYd 1 ⟨zero_le_one, le_rfl⟩ m k)
      rw [Complex.ofReal_one, one_smul] at heq
      rw [heq, hF1]
      exact neg_add_cancel _

end ProjectiveTwistorEinsteinGerms.Cards
