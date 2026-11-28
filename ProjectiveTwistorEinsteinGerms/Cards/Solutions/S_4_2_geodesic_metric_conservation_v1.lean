module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_metric_conservation
public import ProjectiveTwistorEinsteinGerms.Curvature.MetricFrameConnection
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature MetricFrameConnection
open MetricFrameOperations ActualMetricCovariantSlotCommutator Filter Metric
open scoped Topology BigOperators

/-- Reordering a triple sum. -/
theorem S_4_2_geodesic_metric_conservation_v1.reorder (f : Index → Index → Index → ℂ) :
    ∑ a, ∑ b, ∑ i, f a b i = ∑ i, ∑ a, ∑ b, f a b i :=
  calc ∑ a, ∑ b, ∑ i, f a b i = ∑ a, ∑ i, ∑ b, f a b i :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ i, ∑ a, ∑ b, f a b i := Finset.sum_comm

/-- `metricPair` is the double sum `pair`. -/
theorem S_4_2_geodesic_metric_conservation_v1.metricPair_eq (M : Matrix Index Index ℂ)
    (u w : Point) : metricPair M u w = pair M u w := by
  simp only [metricPair, pair, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- A coordinate shift is a translation. -/
theorem S_4_2_geodesic_metric_conservation_v1.shift_eq (y : Point) (i : Index) (s : ℂ) :
    shift y i s = y + s • (Pi.single i 1 : Point) := by
  funext j
  simp [shift, Pi.single_apply]

/-- The Fréchet derivative of a scalar field in terms of coordinate partials. -/
theorem S_4_2_geodesic_metric_conservation_v1.fderiv_coord (f : Point → ℂ) (y w : Point)
    (hf : DifferentiableAt ℂ f y) :
    fderiv ℂ f y w = ∑ i, w i * coordPartial i f y := by
  have hpart : ∀ i, coordPartial i f y = fderiv ℂ f y (Pi.single i 1) := by
    intro i
    have hl : HasDerivAt (fun s : ℂ => y + s • (Pi.single i 1 : Point)) (Pi.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single i 1 : Point)).const_add y
    have h0 : y + (0 : ℂ) • (Pi.single i 1 : Point) = y := by simp
    have hf' : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • (Pi.single i 1 : Point)) := by
      rw [h0]
      exact hf.hasFDerivAt
    have hc : HasDerivAt (fun s : ℂ => f (y + s • (Pi.single i 1 : Point)))
        (fderiv ℂ f y (Pi.single i 1)) 0 := hf'.comp_hasDerivAt (0 : ℂ) hl
    unfold coordPartial
    simp only [S_4_2_geodesic_metric_conservation_v1.shift_eq]
    exact hc.deriv
  have hw : w = ∑ i, w i • (Pi.single i 1 : Point) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, smul_eq_mul, hpart]

/-- Local metric compatibility of the Christoffel symbols. -/
theorem S_4_2_geodesic_metric_conservation_v1.compat (g : MetricField) (y : Point)
    (hi : g y * ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g y = 1)
    (hsym : ∀ᶠ z in 𝓝 y, ∀ b c, g z b c = g z c b) (a b c : Index) :
    metricFirst g y a b c =
      (∑ m, g y c m * connection g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b m) +
      ∑ m, g y b m * connection g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a c m := by
  rw [lower_connection g _ y hi, lower_connection g _ y hi]
  refine (lowerConnection_metric_compatibility (metricFirst g y) (fun i j k => ?_) a b c).symm
  unfold metricFirst coordPartial
  apply Filter.EventuallyEq.deriv_eq
  have hcont : Continuous (fun s : ℂ => y + s • (Pi.single i 1 : Point)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun s : ℂ => y + s • (Pi.single i 1 : Point)) (𝓝 0) (𝓝 y) := by
    have := hcont.tendsto 0
    simpa using this
  filter_upwards [ht.eventually hsym] with t ht
  simp only [S_4_2_geodesic_metric_conservation_v1.shift_eq]
  exact ht j k

/-- The algebraic core: the derivative of `g(γ', γ')` vanishes. -/
theorem S_4_2_geodesic_metric_conservation_v1.alg (g : MetricField) (y v : Point)
    (hi : g y * ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g y = 1)
    (hsym : ∀ᶠ z in 𝓝 y, ∀ b c, g z b c = g z c b) :
    (∑ a, ∑ b, ((∑ i, v i * metricFirst g y i a b) * v a * v b +
        g y a b * (-christoffelAction g y v v) a * v b +
        g y a b * v a * (-christoffelAction g y v v) b)) = 0 := by
  have hsy : ∀ b c, g y b c = g y c b := hsym.self_of_nhds
  set u : Point := fun m => ∑ i, v i * connectionVector g (ordinaryMetricInverse g) y i v m with hu
  have hca : christoffelAction g y v v = u := by
    funext m
    simp only [christoffelAction, hu, connectionVector, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hA : (∑ a, ∑ b, (∑ i, v i * metricFirst g y i a b) * v a * v b) =
      ∑ i, v i * (∑ a, ∑ b, metricFirst g y i a b * v a * v b) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine (S_4_2_geodesic_metric_conservation_v1.reorder _).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hB : ∀ i, (∑ a, ∑ b, metricFirst g y i a b * v a * v b) =
      pair (g y) (connectionVector g (ordinaryMetricInverse g) y i v) v +
        pair (g y) v (connectionVector g (ordinaryMetricInverse g) y i v) := by
    intro i
    rw [pair_connection_left g (ordinaryMetricInverse g) y i hsy, pair_connection_right]
    simp only [S_4_2_geodesic_metric_conservation_v1.compat g y hi hsym, add_mul,
      Finset.sum_add_distrib]
  have hC : pair (g y) u v =
      ∑ i, v i * pair (g y) (connectionVector g (ordinaryMetricInverse g) y i v) v := by
    simp only [pair, hu, Finset.mul_sum, Finset.sum_mul]
    refine (S_4_2_geodesic_metric_conservation_v1.reorder _).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hD : pair (g y) v u =
      ∑ i, v i * pair (g y) v (connectionVector g (ordinaryMetricInverse g) y i v) := by
    simp only [pair, hu, Finset.mul_sum]
    refine (S_4_2_geodesic_metric_conservation_v1.reorder _).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hsplit : (∑ a, ∑ b, ((∑ i, v i * metricFirst g y i a b) * v a * v b +
        g y a b * (-christoffelAction g y v v) a * v b +
        g y a b * v a * (-christoffelAction g y v v) b)) =
      (∑ a, ∑ b, (∑ i, v i * metricFirst g y i a b) * v a * v b) -
        pair (g y) u v - pair (g y) v u := by
    rw [hca]
    simp only [pair, Pi.neg_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [hsplit, hA, hC, hD]
  simp only [hB, mul_add, Finset.sum_add_distrib]
  ring

theorem S_4_2_geodesic_metric_conservation_v1 : T_4_2_geodesic_metric_conservation := by
  unfold T_4_2_geodesic_metric_conservation
  intro g ρ₀ r K Tm γ hg hflow hρ x k t hx hk ht
  obtain ⟨hdiff, hgeo⟩ := hflow
  obtain ⟨h0, hd0, hacc⟩ := hgeo x k hx hk
  have hopen : IsOpen (flowDom r K Tm) := by
    unfold flowDom
    exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hc : ∀ s : ℂ, ‖s‖ < Tm → HasDerivAt (γ x k) (deriv (γ x k) s) s := by
    intro s hs
    have hmem : ((x, k, s) : Point × Point × ℂ) ∈ flowDom r K Tm := ⟨hx, hk, hs⟩
    have hda := (hdiff _ hmem).differentiableAt (hopen.mem_nhds hmem)
    have hin : DifferentiableAt ℂ (fun s' : ℂ => ((x, k, s') : Point × Point × ℂ)) s := by
      fun_prop
    have hcomp := hda.comp s hin
    exact hcomp.hasDerivAt
  have hh : ∀ s : ℂ, ‖s‖ < Tm → HasDerivAt (fun s' : ℂ => ∑ a, ∑ b,
      g (γ x k s') a b * deriv (γ x k) s' a * deriv (γ x k) s' b) 0 s := by
    intro s hs
    have hy := hρ x k s hx hk hs
    obtain ⟨han, -, hdet⟩ := hg (γ x k s) hy
    have hsym : ∀ᶠ z in 𝓝 (γ x k s), ∀ b c, g z b c = g z c b := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
      exact (hg z hz).2.1
    have hi : g (γ x k s) *
        ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g (γ x k s) = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
    have hv := hasDerivAt_pi.mp (hacc s hs)
    have hgd : ∀ a b, HasDerivAt (fun s' => g (γ x k s') a b)
        (∑ i, deriv (γ x k) s i * metricFirst g (γ x k s) i a b) s := by
      intro a b
      have hf := (han a b).differentiableAt
      have := hf.hasFDerivAt.comp_hasDerivAt s (hc s hs)
      rw [S_4_2_geodesic_metric_conservation_v1.fderiv_coord _ _ _ hf] at this
      exact this
    have hsum : HasDerivAt (fun s' : ℂ => ∑ a, ∑ b,
        g (γ x k s') a b * deriv (γ x k) s' a * deriv (γ x k) s' b)
        (∑ a, ∑ b, ((∑ i, deriv (γ x k) s i *
        metricFirst g (γ x k s) i a b) * deriv (γ x k) s a * deriv (γ x k) s b +
        g (γ x k s) a b * (-christoffelAction g (γ x k s) (deriv (γ x k) s)
          (deriv (γ x k) s)) a * deriv (γ x k) s b +
        g (γ x k s) a b * deriv (γ x k) s a * (-christoffelAction g (γ x k s)
          (deriv (γ x k) s) (deriv (γ x k) s)) b)) s := by
      apply HasDerivAt.fun_sum
      intro a _
      apply HasDerivAt.fun_sum
      intro b _
      exact (((hgd a b).mul (hv a)).mul (hv b)).congr_deriv (by
        simp only [Pi.mul_apply]
        ring)
    have hz := S_4_2_geodesic_metric_conservation_v1.alg g (γ x k s) (deriv (γ x k) s) hi hsym
    rw [hz] at hsum
    exact hsum
  have hTm : ‖(0 : ℂ)‖ < Tm := by
    rw [norm_zero]
    exact lt_of_le_of_lt (norm_nonneg t) ht
  have hconst : ‖(∑ a, ∑ b, g (γ x k t) a b * deriv (γ x k) t a * deriv (γ x k) t b) -
      ∑ a, ∑ b, g (γ x k 0) a b * deriv (γ x k) 0 a * deriv (γ x k) 0 b‖ ≤ 0 * ‖t - 0‖ :=
    (convex_ball (0 : ℂ) Tm).norm_image_sub_le_of_norm_deriv_le (C := 0)
    (f := fun s' : ℂ => ∑ a, ∑ b,
      g (γ x k s') a b * deriv (γ x k) s' a * deriv (γ x k) s' b)
    (fun s hs => (hh s (mem_ball_zero_iff.mp hs)).differentiableAt)
    (fun s hs => by rw [(hh s (mem_ball_zero_iff.mp hs)).deriv, norm_zero])
    (mem_ball_zero_iff.mpr hTm) (mem_ball_zero_iff.mpr ht)
  rw [zero_mul] at hconst
  have heq := sub_eq_zero.mp (norm_le_zero_iff.mp hconst)
  rw [S_4_2_geodesic_metric_conservation_v1.metricPair_eq,
    S_4_2_geodesic_metric_conservation_v1.metricPair_eq]
  change (∑ a, ∑ b, g (γ x k t) a b * deriv (γ x k) t a * deriv (γ x k) t b) =
    ∑ a, ∑ b, g x a b * k a * k b
  rw [heq, h0, hd0]

end ProjectiveTwistorEinsteinGerms.Cards
