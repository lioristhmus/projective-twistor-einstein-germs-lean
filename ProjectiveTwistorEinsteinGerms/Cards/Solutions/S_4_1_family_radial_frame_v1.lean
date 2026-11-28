module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_radial_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_christoffel_cauchy_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_linear_ode_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_radial_ode_frame
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators

/-- Left multiplication by a coefficient matrix, on matrices as functions. -/
def S_4_1_family_radial_frame_v1.mulLin (c : Index → Index → ℂ) :
    (Index → Index → ℂ) →ₗ[ℂ] (Index → Index → ℂ) where
  toFun Y := fun i k => ∑ b : Index, c i b * Y b k
  map_add' Y Z := by
    funext i k
    show ∑ b : Index, c i b * (Y b k + Z b k) =
      ∑ b : Index, c i b * Y b k + ∑ b : Index, c i b * Z b k
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  map_smul' a Y := by
    funext i k
    show ∑ b : Index, c i b * (a * Y b k) = a * ∑ b : Index, c i b * Y b k
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)

def S_4_1_family_radial_frame_v1.mulOp :
    (Index → Index → ℂ) →L[ℂ] ((Index → Index → ℂ) →L[ℂ] (Index → Index → ℂ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => LinearMap.toContinuousLinearMap (S_4_1_family_radial_frame_v1.mulLin c)
      map_add' := by
        intro c d
        apply ContinuousLinearMap.ext
        intro Y
        funext i k
        show ∑ b : Index, (c i b + d i b) * Y b k =
          ∑ b : Index, c i b * Y b k + ∑ b : Index, d i b * Y b k
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun b _ => by ring)
      map_smul' := by
        intro a c
        apply ContinuousLinearMap.ext
        intro Y
        funext i k
        show ∑ b : Index, a * c i b * Y b k = a * ∑ b : Index, c i b * Y b k
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun b _ => by ring) }

theorem S_4_1_family_radial_frame_v1.mulOp_apply (c Y : Index → Index → ℂ) (i k : Index) :
    S_4_1_family_radial_frame_v1.mulOp c Y i k = ∑ b : Index, c i b * Y b k := rfl

theorem S_4_1_family_radial_frame_v1.card_index : (Finset.univ : Finset Index).card = 4 := by
  simp

theorem S_4_1_family_radial_frame_v1.mulOp_norm_le (c : Index → Index → ℂ) (B : ℝ)
    (hB0 : 0 ≤ B) (hc : ∀ i b, ‖c i b‖ ≤ B) :
    ‖S_4_1_family_radial_frame_v1.mulOp c‖ ≤ 4 * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) (fun Y => ?_)
  have h4 : 0 ≤ 4 * B * ‖Y‖ := mul_nonneg (by linarith) (norm_nonneg Y)
  refine (pi_norm_le_iff_of_nonneg h4).mpr (fun i => ?_)
  refine (pi_norm_le_iff_of_nonneg h4).mpr (fun k => ?_)
  rw [S_4_1_family_radial_frame_v1.mulOp_apply]
  calc ‖∑ b : Index, c i b * Y b k‖ ≤ ∑ b : Index, ‖c i b * Y b k‖ := norm_sum_le _ _
    _ ≤ ∑ _b : Index, B * ‖Y‖ := Finset.sum_le_sum (fun b _ => by
        rw [norm_mul]
        exact mul_le_mul (hc i b) ((norm_le_pi_norm (Y b) k).trans (norm_le_pi_norm Y b))
          (norm_nonneg _) hB0)
    _ = 4 * B * ‖Y‖ := by
        rw [Finset.sum_const, S_4_1_family_radial_frame_v1.card_index, nsmul_eq_mul]
        push_cast
        ring

/-- The radial coefficient `c_{ib}(q, x, ζ) = Σ_a Γ_q(ζ x)^i_{ab} x^a`. -/
def S_4_1_family_radial_frame_v1.coef {Q : Type} (h : Q × Point → Matrix Index Index ℂ)
    (z : (Q × Point) × ℂ) : Index → Index → ℂ := fun i b => ∑ a : Index,
  connection (fun y => h (z.1.1, y))
    (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (z.1.1, y)))
    (z.2 • z.1.2) a b i * z.1.2 a

theorem S_4_1_family_radial_frame_v1.coef_scale {Q : Type} (h : Q × Point → Matrix Index Index ℂ)
    (q : Q) (x : Point) (t s : ℝ) (i b : Index) :
    S_4_1_family_radial_frame_v1.coef h ((q, (t : ℂ) • x), (s : ℂ)) i b =
      (t : ℂ) * S_4_1_family_radial_frame_v1.coef h ((q, x), ((t * s : ℝ) : ℂ)) i b := by
  unfold S_4_1_family_radial_frame_v1.coef
  dsimp only
  have hpt : (s : ℂ) • ((t : ℂ) • x) = ((t * s : ℝ) : ℂ) • x := by
    rw [smul_smul, Complex.ofReal_mul, mul_comm]
  rw [hpt, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Pi.smul_apply, smul_eq_mul]
  ring

theorem S_4_1_family_radial_frame_v1.smul_mem_ball {r t : ℝ} {x : Point}
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ Metric.ball (0 : Point) r) :
    (t : ℂ) • x ∈ Metric.ball (0 : Point) r := by
  rw [mem_ball_zero_iff] at hx ⊢
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  calc t * ‖x‖ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg x)
    _ < r := by rw [one_mul]; exact hx

theorem S_4_1_family_radial_frame_v1 (hΓ : T_4_1_christoffel_cauchy_bound)
    (hode : T_holo_linear_ode_family) (hframe : T_4_1_radial_ode_frame) :
    T_4_1_family_radial_frame := by
  unfold T_4_1_christoffel_cauchy_bound at hΓ
  unfold T_holo_linear_ode_family at hode
  unfold T_4_1_radial_ode_frame at hframe
  unfold T_4_1_family_radial_frame
  intro ρ K hρ
  have hC0 : 0 ≤ 12 * K * K / ρ := div_nonneg (by nlinarith [mul_self_nonneg K]) hρ.le
  have hCρ : 0 ≤ 32 * (12 * K * K / ρ) * ρ :=
    mul_nonneg (mul_nonneg (by norm_num) hC0) hρ.le
  have hD : 0 < 2 + 32 * (12 * K * K / ρ) * ρ := by linarith
  obtain ⟨ρ', hρ'def⟩ : ∃ ρ' : ℝ, ρ' = ρ / (2 + 32 * (12 * K * K / ρ) * ρ) := ⟨_, rfl⟩
  have hρ'pos : 0 < ρ' := by
    rw [hρ'def]
    exact div_pos hρ hD
  have hρ'half : ρ' ≤ ρ / 2 := by
    rw [hρ'def]
    exact div_le_div_of_nonneg_left hρ.le two_pos (by linarith)
  have hρ'le : ρ' ≤ ρ := hρ'half.trans (half_le_self hρ.le)
  have hkey : 16 * (12 * K * K / ρ) * ρ' ≤ 1 / 2 := by
    rw [hρ'def, show 16 * (12 * K * K / ρ) * (ρ / (2 + 32 * (12 * K * K / ρ) * ρ)) =
      16 * (12 * K * K / ρ) * ρ / (2 + 32 * (12 * K * K / ρ) * ρ) by ring, div_le_iff₀ hD]
    linarith
  refine ⟨ρ', hρ'pos, hρ'le, ?_⟩
  intro Q _ _ _ U h _ hh hb
  have hΓb : ∀ q ∈ U, ∀ y ∈ Metric.ball (0 : Point) (ρ / 2), ∀ a b m : Index,
      ‖connection (fun z => h (q, z))
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun z => h (q, z)))
          y a b m‖ ≤ 12 * K * K / ρ := by
    intro q hq
    apply hΓ ρ K (fun z => h (q, z)) hρ
    · intro y hy a b
      exact (hh a b (q, y) ⟨hq, hy⟩).comp (analyticAt_const.prod analyticAt_id)
    · intro y hy a b
      exact (hb (q, y) ⟨hq, hy⟩).2.2 a b
  let A : (Q × Point) × ℂ → (Index → Index → ℂ) →L[ℂ] (Index → Index → ℂ) :=
    fun z => S_4_1_family_radial_frame_v1.mulOp (S_4_1_family_radial_frame_v1.coef h z)
  have hcond : ∀ p ∈ U ×ˢ Metric.ball (0 : Point) ρ', ∀ s : ℝ, s ∈ Icc (0 : ℝ) 1 →
      AnalyticAt ℂ A (p, (s : ℂ)) ∧ ‖A (p, (s : ℂ))‖ ≤ 1 / 2 := by
    intro p hp s hs
    obtain ⟨hq, hx⟩ := hp
    have hsx : (s : ℂ) • p.2 ∈ Metric.ball (0 : Point) ρ' :=
      S_4_1_family_radial_frame_v1.smul_mem_ball hs hx
    have hsxρ : (s : ℂ) • p.2 ∈ Metric.ball (0 : Point) ρ := Metric.ball_subset_ball hρ'le hsx
    constructor
    · have hu : ((p.1, (s : ℂ) • p.2) : Q × Point) ∈ U ×ˢ Metric.ball (0 : Point) ρ :=
        ⟨hq, hsxρ⟩
      have hgu : ∀ a b, AnalyticAt ℂ (fun y : Q × Point => h (y.1, y.2) a b)
          (p.1, (s : ℂ) • p.2) := fun a b => hh a b _ hu
      have hdet : (h (p.1, (s : ℂ) • p.2)).det ≠ 0 := (hb _ hu).2.1
      have hφ : AnalyticAt ℂ (fun z : (Q × Point) × ℂ => (z.1.1, z.2 • z.1.2)) (p, (s : ℂ)) :=
        (analyticAt_fst.comp analyticAt_fst).prod
          (analyticAt_snd.smul (analyticAt_snd.comp analyticAt_fst))
      have hconn : ∀ a b i, AnalyticAt ℂ (fun z : (Q × Point) × ℂ =>
          connection (fun y => h (z.1.1, y))
            (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (z.1.1, y)))
            (z.2 • z.1.2) a b i) (p, (s : ℂ)) := fun a b i =>
        AnalyticAt.comp (f := fun z : (Q × Point) × ℂ => (z.1.1, z.2 • z.1.2)) (x := (p, (s : ℂ)))
          (GenericAnalyticGeodesic.analyticAt_connection_joint
            (fun (q : Q) (x : Point) => h (q, x)) hgu hdet a b i) hφ
      have h12 : AnalyticAt ℂ (fun z : (Q × Point) × ℂ => z.1.2) (p, (s : ℂ)) :=
        AnalyticAt.comp (g := Prod.snd) (f := Prod.fst) (x := (p, (s : ℂ)))
          analyticAt_snd analyticAt_fst
      have hcoord : ∀ a, AnalyticAt ℂ (fun z : (Q × Point) × ℂ => z.1.2 a) (p, (s : ℂ)) :=
        fun a => AnalyticAt.comp (f := fun z : (Q × Point) × ℂ => z.1.2) (x := (p, (s : ℂ)))
          ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).analyticAt _) h12
      have hcoef : AnalyticAt ℂ (S_4_1_family_radial_frame_v1.coef h) (p, (s : ℂ)) := by
        unfold S_4_1_family_radial_frame_v1.coef
        apply AnalyticAt.pi
        intro i
        apply AnalyticAt.pi
        intro b
        apply Finset.analyticAt_fun_sum
        intro a _
        exact (hconn a b i).fun_mul (hcoord a)
      exact (S_4_1_family_radial_frame_v1.mulOp.analyticAt _).comp hcoef
    · have hsx2 : (s : ℂ) • p.2 ∈ Metric.ball (0 : Point) (ρ / 2) :=
        Metric.ball_subset_ball hρ'half hsx
      have hent : ∀ i b, ‖S_4_1_family_radial_frame_v1.coef h (p, (s : ℂ)) i b‖ ≤
          4 * (12 * K * K / ρ) * ‖p.2‖ := by
        intro i b
        show ‖∑ a : Index, connection (fun y => h (p.1, y))
          (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (p.1, y)))
            ((s : ℂ) • p.2) a b i * p.2 a‖ ≤ _
        refine (norm_sum_le _ _).trans ?_
        calc ∑ a : Index, ‖connection (fun y => h (p.1, y))
              (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (p.1, y)))
                ((s : ℂ) • p.2) a b i * p.2 a‖ ≤ ∑ _a : Index, (12 * K * K / ρ) * ‖p.2‖ :=
              Finset.sum_le_sum (fun a _ => by
                rw [norm_mul]
                exact mul_le_mul (hΓb p.1 hq _ hsx2 a b i) (norm_le_pi_norm p.2 a)
                  (norm_nonneg _) hC0)
          _ = 4 * (12 * K * K / ρ) * ‖p.2‖ := by
              rw [Finset.sum_const, S_4_1_family_radial_frame_v1.card_index, nsmul_eq_mul]
              push_cast
              ring
      have hB0 : 0 ≤ 4 * (12 * K * K / ρ) * ‖p.2‖ :=
        mul_nonneg (mul_nonneg (by norm_num) hC0) (norm_nonneg _)
      have hA := S_4_1_family_radial_frame_v1.mulOp_norm_le _ _ hB0 hent
      have hx' : ‖p.2‖ < ρ' := mem_ball_zero_iff.mp hx
      calc ‖A (p, (s : ℂ))‖ ≤ 4 * (4 * (12 * K * K / ρ) * ‖p.2‖) := hA
        _ ≤ 16 * (12 * K * K / ρ) * ρ' := by
            nlinarith [mul_le_mul_of_nonneg_left hx'.le hC0]
        _ ≤ 1 / 2 := hkey
  obtain ⟨Y, hYan, hY⟩ := hode (Q × Point) (Index → Index → ℂ)
    (U ×ˢ Metric.ball (0 : Point) ρ') A (1 : Matrix Index Index ℂ) hcond
  refine ⟨fun p => Y p 1, ?_, ?_⟩
  · intro i k p hp
    exact (((ContinuousLinearMap.proj k : (Index → ℂ) →L[ℂ] ℂ).comp
      (ContinuousLinearMap.proj i : (Index → Index → ℂ) →L[ℂ] (Index → ℂ))).analyticAt _).comp
        (hYan p hp)
  · intro q hq hq0
    apply hframe (fun x => h (q, x)) ρ' (fun x => Y (q, x) 1) (fun x u => Y (q, x) u)
      hρ'pos hq0
    · intro x hx
      have hu : ((q, x) : Q × Point) ∈ U ×ˢ Metric.ball (0 : Point) ρ :=
        ⟨hq, Metric.ball_subset_ball hρ'le hx⟩
      exact ⟨fun a b => (hh a b _ hu).comp (analyticAt_const.prod analyticAt_id),
        (hb _ hu).2.1, (hb _ hu).1⟩
    · intro x hx i k
      exact (((ContinuousLinearMap.proj k : (Index → ℂ) →L[ℂ] ℂ).comp
        (ContinuousLinearMap.proj i : (Index → Index → ℂ) →L[ℂ] (Index → ℂ))).analyticAt _).comp
          ((hYan (q, x) ⟨hq, hx⟩).comp (analyticAt_const.prod analyticAt_id))
    · intro x hx
      obtain ⟨hY0, hYode, -⟩ := hY (q, x) ⟨hq, hx⟩
      refine ⟨hY0, ?_, ?_⟩
      · intro t ht
        show Y (q, (t : ℂ) • x) 1 = Y (q, x) t
        have hsx : (t : ℂ) • x ∈ Metric.ball (0 : Point) ρ' :=
          S_4_1_family_radial_frame_v1.smul_mem_ball ht hx
        obtain ⟨-, -, hYuniq⟩ := hY (q, (t : ℂ) • x) ⟨hq, hsx⟩
        have hZ0 : (fun u : ℝ => Y (q, x) (t * u)) 0 = (1 : Matrix Index Index ℂ) := by
          show Y (q, x) (t * 0) = _
          rw [mul_zero]
          exact hY0
        have hZode : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u : ℝ => Y (q, x) (t * u))
            (-(A ((q, (t : ℂ) • x), (s : ℂ)) (Y (q, x) (t * s)))) (Icc (0 : ℝ) 1) s := by
          intro s hs
          have hts : t * s ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg ht.1 hs.1, by nlinarith [ht.1, ht.2, hs.1, hs.2]⟩
          have hmaps : MapsTo (fun u : ℝ => t * u) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
            fun u hu => ⟨mul_nonneg ht.1 hu.1, by nlinarith [ht.1, ht.2, hu.1, hu.2]⟩
          have hc := (hYode (t * s) hts).scomp s
            (((hasDerivAt_id s).const_mul t).hasDerivWithinAt) hmaps
          have hval : (t * 1) • -(A ((q, x), ((t * s : ℝ) : ℂ)) (Y (q, x) (t * s))) =
              -(A ((q, (t : ℂ) • x), (s : ℂ)) (Y (q, x) (t * s))) := by
            funext i k
            show ((t * 1 : ℝ) : ℂ) * -(∑ b : Index,
                S_4_1_family_radial_frame_v1.coef h ((q, x), ((t * s : ℝ) : ℂ)) i b *
                  Y (q, x) (t * s) b k) =
              -(∑ b : Index, S_4_1_family_radial_frame_v1.coef h ((q, (t : ℂ) • x), (s : ℂ)) i b *
                  Y (q, x) (t * s) b k)
            simp only [S_4_1_family_radial_frame_v1.coef_scale]
            rw [mul_one, mul_neg, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl (fun b _ => by ring)
          exact hc.congr_deriv hval
        have hu := hYuniq (fun u : ℝ => Y (q, x) (t * u)) hZ0 hZode 1 ⟨zero_le_one, le_rfl⟩
        rw [← hu]
        show Y (q, x) (t * 1) = Y (q, x) t
        rw [mul_one]
      · intro t ht m k
        have h1 := ((((ContinuousLinearMap.proj k : (Index → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.proj m : (Index → Index → ℂ) →L[ℂ] (Index → ℂ))).restrictScalars
            ℝ).hasFDerivAt).comp_hasDerivWithinAt t (hYode t ht)
        have hconv : (((ContinuousLinearMap.proj k : (Index → ℂ) →L[ℂ] ℂ).comp
            (ContinuousLinearMap.proj m : (Index → Index → ℂ) →L[ℂ] (Index → ℂ))).restrictScalars
              ℝ) (-(A ((q, x), (t : ℂ)) (Y (q, x) t))) =
            -(∑ a : Index, ∑ b : Index, connection (fun y => h (q, y))
              (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (q, y)))
                ((t : ℂ) • x) a b m * x a * Y (q, x) t b k) := by
          show -(∑ b : Index, (∑ a : Index, connection (fun y => h (q, y))
              (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (fun y => h (q, y)))
                ((t : ℂ) • x) a b m * x a) * Y (q, x) t b k) = _
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
        exact h1.congr_deriv hconv

end ProjectiveTwistorEinsteinGerms.Cards
