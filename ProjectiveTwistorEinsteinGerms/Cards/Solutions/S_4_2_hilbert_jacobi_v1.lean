module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_jacobi
public import ProjectiveTwistorEinsteinGerms.Curvature.MetricFrameConnection
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature MetricFrameConnection
open MetricFrameOperations ActualMetricCovariantSlotCommutator Filter Metric
open scoped Topology BigOperators

/-- `metricPair` as a double sum. -/
theorem S_4_2_hilbert_jacobi_v1.mp_eq (M : Matrix Index Index ℂ) (u w : Point) :
    metricPair M u w = ∑ a, ∑ b, M a b * u a * w b := by
  simp only [metricPair, dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- A coordinate shift is a translation. -/
theorem S_4_2_hilbert_jacobi_v1.shift_eq (y : Point) (i : Index) (s : ℂ) :
    shift y i s = y + s • (Pi.single i 1 : Point) := by
  funext j
  simp [shift, Pi.single_apply]

/-- The Fréchet derivative of a scalar field in terms of coordinate partials. -/
theorem S_4_2_hilbert_jacobi_v1.fderiv_coord (f : Point → ℂ) (y w : Point)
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
    simp only [S_4_2_hilbert_jacobi_v1.shift_eq]
    exact hc.deriv
  have hw : w = ∑ i, w i • (Pi.single i 1 : Point) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, smul_eq_mul, hpart]

/-- The derivative of a metric component along a curve. -/
theorem S_4_2_hilbert_jacobi_v1.hasDerivAt_g (g : MetricField) (Y : ℂ → Point) (Y' : Point)
    (s : ℂ) (a b : Index) (hY : HasDerivAt Y Y' s) (han : AnalyticAt ℂ (fun x => g x a b) (Y s)) :
    HasDerivAt (fun s' => g (Y s') a b) (∑ i, Y' i * metricFirst g (Y s) i a b) s := by
  have hf := han.differentiableAt
  have h := hf.hasFDerivAt.comp_hasDerivAt s hY
  rw [S_4_2_hilbert_jacobi_v1.fderiv_coord _ _ _ hf] at h
  exact h

/-- The algebraic identity: `d/dt g(γ', J) = ½ ∂_J [g(γ', γ')]` (Christoffel symbols of `g`). -/
theorem S_4_2_hilbert_jacobi_v1.alg (g : MetricField) (y V J W : Point)
    (hi : g y * ordinaryMetricInverse g y = 1) (hsy : ∀ a b, g y a b = g y b a) :
    (∑ a, ∑ b, ((∑ i, V i * metricFirst g y i a b) * V a * J b +
        g y a b * (-christoffelAction g y V V) a * J b + g y a b * V a * W b)) =
      (1 / 2) * ∑ a, ∑ b, ((∑ i, J i * metricFirst g y i a b) * V a * V b +
        g y a b * W a * V b + g y a b * V a * W b) := by
  have hlow : ∀ c d b, ∑ a, g y a b * connection g (ordinaryMetricInverse g) y c d a =
      (metricFirst g y c d b + metricFirst g y d c b - metricFirst g y b c d) / 2 := by
    intro c d b
    have h := lower_connection g (ordinaryMetricInverse g) y hi c d b
    unfold lowerConnection at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro a _
    rw [hsy a b]
  have h1 : (∑ a, ∑ b, g y a b * (-christoffelAction g y V V) a * J b) =
      ∑ a, ∑ b, -(∑ c, ∑ d, (g y a b * connection g (ordinaryMetricInverse g) y c d a) *
        (V c * V d * J b)) := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [christoffelAction, Pi.neg_apply]
    rw [mul_neg, neg_mul, neg_inj, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hB : (∑ a, ∑ b, g y a b * (-christoffelAction g y V V) a * J b) =
      -(∑ b, ∑ c, ∑ d, V c * V d * J b *
        ((metricFirst g y c d b + metricFirst g y d c b - metricFirst g y b c d) / 2)) := by
    rw [h1]
    simp only [Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← hlow c d b, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hC : (∑ a, ∑ b, g y a b * W a * V b) = ∑ a, ∑ b, g y a b * V a * W b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    rw [hsy a b]
    ring
  simp only [Finset.sum_add_distrib]
  rw [hB, hC]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem S_4_2_hilbert_jacobi_v1 : T_4_2_hilbert_jacobi := by
  unfold T_4_2_hilbert_jacobi
  intro g γ ρ₀ R K T hg hRρ hflow hγa hρ hcons x k δx δk hx hk hpair t ht
  obtain ⟨-, hgeo⟩ := hflow
  obtain ⟨Gm, hGm⟩ : ∃ Gm : Point × Point × ℂ → Point,
      Gm = fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2 := ⟨_, rfl⟩
  rw [← hGm] at hγa ⊢
  have hG : ∀ (x' k' : Point) (t' : ℂ), Gm (x', k', t') = γ x' k' t' := by
    intro x' k' t'
    rw [hGm]
  obtain ⟨e3, he3⟩ : ∃ e3 : Point × Point × ℂ, e3 = ((0 : Point), (0 : Point), (1 : ℂ)) :=
    ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Point × Point × ℂ, δ = (δx, δk, (0 : ℂ)) := ⟨_, rfl⟩
  rw [← hδ]
  have hopen : IsOpen (flowDom R K T) := by
    unfold flowDom
    exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hdiff : ∀ q ∈ flowDom R K T, DifferentiableAt ℂ Gm q :=
    fun q hq => (hγa q hq).differentiableAt
  have hdiff2 : ∀ q ∈ flowDom R K T, DifferentiableAt ℂ (fderiv ℂ Gm) q :=
    fun q hq => (hγa.fderiv q hq).differentiableAt
  have hxρ : ‖x‖ < ρ₀ := lt_trans hx hRρ
  have hT : 0 < T := lt_of_le_of_lt (norm_nonneg t) ht
  -- velocity of the flow in `t`
  have hl : ∀ (x' k' : Point) (s : ℂ),
      HasDerivAt (fun s' : ℂ => ((x', k', s') : Point × Point × ℂ)) e3 s := by
    intro x' k' s
    rw [he3]
    exact (hasDerivAt_const s x').prodMk ((hasDerivAt_const s k').prodMk (hasDerivAt_id s))
  have hderiv : ∀ (x' k' : Point) (s : ℂ), ((x', k', s) : Point × Point × ℂ) ∈ flowDom R K T →
      HasDerivAt (γ x' k') (fderiv ℂ Gm (x', k', s) e3) s := by
    intro x' k' s hq
    have h := (hdiff _ hq).hasFDerivAt.comp_hasDerivAt s (hl x' k' s)
    have hfun : (Gm ∘ fun s' : ℂ => ((x', k', s') : Point × Point × ℂ)) = γ x' k' := by
      funext s'
      exact hG x' k' s'
    rw [hfun] at h
    exact h
  -- the line `ε ↦ (x + ε δx, k + ε δk, s)`
  have hp : ∀ s : ℂ, HasDerivAt (fun ε : ℂ => ((x + ε • δx, k + ε • δk, s) : Point × Point × ℂ))
      δ 0 := by
    intro s
    have h1 : HasDerivAt (fun ε : ℂ => x + ε • δx) δx 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δx).const_add x
    have h2 : HasDerivAt (fun ε : ℂ => k + ε • δk) δk 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δk).const_add k
    rw [hδ]
    exact h1.prodMk (h2.prodMk (hasDerivAt_const 0 s))
  have hp0 : ∀ s : ℂ, ((x, k, s) : Point × Point × ℂ) =
      (fun ε : ℂ => ((x + ε • δx, k + ε • δk, s) : Point × Point × ℂ)) 0 := by
    intro s
    simp
  have hev : ∀ s : ℂ, ‖s‖ < T → ∀ᶠ ε in 𝓝 (0 : ℂ),
      ((x + ε • δx, k + ε • δk, s) : Point × Point × ℂ) ∈ flowDom R K T := by
    intro s hs
    have hm : ((x, k, s) : Point × Point × ℂ) ∈ flowDom R K T := ⟨hx, hk, hs⟩
    rw [hp0 s] at hm
    exact (hp s).continuousAt.eventually_mem (hopen.mem_nhds hm)
  -- the first variation of the conserved quantity vanishes
  have hpd : DifferentiableAt ℂ (fun p : Point × Point => metricPair (g p.1) p.2 p.2) (x, k) := by
    have hgd : ∀ a b, DifferentiableAt ℂ (fun p : Point × Point => g p.1 a b) (x, k) := by
      intro a b
      have h1 := ((hg x hxρ).1 a b).differentiableAt
      have h2 : DifferentiableAt ℂ (fun p : Point × Point => p.1) (x, k) := differentiableAt_fst
      have h3 := h1.comp (x, k) h2
      exact h3
    have hcomp : ∀ a, DifferentiableAt ℂ (fun p : Point × Point => p.2 a) (x, k) :=
      fun a => differentiableAt_pi.mp differentiableAt_snd a
    simp only [metricPair, dotProduct, Matrix.mulVec]
    apply DifferentiableAt.fun_sum
    intro a _
    apply (hcomp a).mul
    apply DifferentiableAt.fun_sum
    intro b _
    exact (hgd a b).mul (hcomp b)
  have hvar : ∀ s : ℂ, ‖s‖ < T →
      (∑ a, ∑ b, ((∑ i, fderiv ℂ Gm (x, k, s) δ i * metricFirst g (γ x k s) i a b) *
        deriv (γ x k) s a * deriv (γ x k) s b +
        g (γ x k s) a b * fderiv ℂ (fderiv ℂ Gm) (x, k, s) e3 δ a * deriv (γ x k) s b +
        g (γ x k s) a b * deriv (γ x k) s a * fderiv ℂ (fderiv ℂ Gm) (x, k, s) e3 δ b)) = 0 := by
    intro s hs
    have hm : ((x, k, s) : Point × Point × ℂ) ∈ flowDom R K T := ⟨hx, hk, hs⟩
    have hsymm : fderiv ℂ (fderiv ℂ Gm) (x, k, s) e3 δ =
        fderiv ℂ (fderiv ℂ Gm) (x, k, s) δ e3 :=
      ((hγa _ hm).contDiffAt (n := (⊤ : WithTop ℕ∞))).isSymmSndFDerivAt_of_omega e3 δ
    have hV := (hderiv x k s hm).deriv
    rw [hsymm, hV]
    have hY : HasDerivAt (fun ε : ℂ => Gm (x + ε • δx, k + ε • δk, s))
        (fderiv ℂ Gm (x, k, s) δ) 0 :=
      (hdiff _ hm).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hp s) (hp0 s)
    have hW : HasDerivAt (fun ε : ℂ => fderiv ℂ Gm (x + ε • δx, k + ε • δk, s) e3)
        (fderiv ℂ (fderiv ℂ Gm) (x, k, s) δ e3) 0 := by
      have h := (hdiff2 _ hm).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hp s) (hp0 s)
      exact (ContinuousLinearMap.apply ℂ Point e3).hasFDerivAt.comp_hasDerivAt 0 h
    have hyρ : ‖γ x k s‖ < ρ₀ := hρ x k s hx hk hs
    have hga : ∀ a b, HasDerivAt (fun ε : ℂ => g (Gm (x + ε • δx, k + ε • δk, s)) a b)
        (∑ i, fderiv ℂ Gm (x, k, s) δ i * metricFirst g (Gm (x, k, s)) i a b) 0 := by
      intro a b
      have han : AnalyticAt ℂ (fun y => g y a b)
          ((fun ε : ℂ => Gm (x + ε • δx, k + ε • δk, s)) 0) := by
        simp only [zero_smul, add_zero]
        rw [hG]
        exact (hg _ hyρ).1 a b
      have h := S_4_2_hilbert_jacobi_v1.hasDerivAt_g g _ _ 0 a b hY han
      simp only [zero_smul, add_zero] at h
      exact h
    have hWc := hasDerivAt_pi.mp hW
    have hL : HasDerivAt (fun ε : ℂ => ∑ a, ∑ b, g (Gm (x + ε • δx, k + ε • δk, s)) a b *
        fderiv ℂ Gm (x + ε • δx, k + ε • δk, s) e3 a *
        fderiv ℂ Gm (x + ε • δx, k + ε • δk, s) e3 b)
        (∑ a, ∑ b, ((∑ i, fderiv ℂ Gm (x, k, s) δ i * metricFirst g (Gm (x, k, s)) i a b) *
          fderiv ℂ Gm (x, k, s) e3 a * fderiv ℂ Gm (x, k, s) e3 b +
          g (Gm (x, k, s)) a b * fderiv ℂ (fderiv ℂ Gm) (x, k, s) δ e3 a *
            fderiv ℂ Gm (x, k, s) e3 b +
          g (Gm (x, k, s)) a b * fderiv ℂ Gm (x, k, s) e3 a *
            fderiv ℂ (fderiv ℂ Gm) (x, k, s) δ e3 b)) 0 := by
      apply HasDerivAt.fun_sum
      intro a _
      apply HasDerivAt.fun_sum
      intro b _
      have h := ((hga a b).mul (hWc a)).mul (hWc b)
      simp only [Pi.mul_apply, zero_smul, add_zero] at h
      exact h.congr_deriv (by ring)
    have hR : HasDerivAt (fun ε : ℂ => metricPair (g (x + ε • δx)) (k + ε • δk) (k + ε • δk))
        0 0 := by
      have hq : HasDerivAt (fun ε : ℂ => ((x + ε • δx, k + ε • δk) : Point × Point))
          (δx, δk) 0 := by
        have h1 : HasDerivAt (fun ε : ℂ => x + ε • δx) δx 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δx).const_add x
        have h2 : HasDerivAt (fun ε : ℂ => k + ε • δk) δk 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δk).const_add k
        exact h1.prodMk h2
      have h := hpd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hq (by simp)
      rw [hpair] at h
      exact h
    have heq : (fun ε : ℂ => ∑ a, ∑ b, g (Gm (x + ε • δx, k + ε • δk, s)) a b *
        fderiv ℂ Gm (x + ε • δx, k + ε • δk, s) e3 a *
        fderiv ℂ Gm (x + ε • δx, k + ε • δk, s) e3 b) =ᶠ[𝓝 0]
        (fun ε : ℂ => metricPair (g (x + ε • δx)) (k + ε • δk) (k + ε • δk)) := by
      filter_upwards [hev s hs] with ε hε
      obtain ⟨h1, h2, h3⟩ := hε
      have hd := (hderiv (x + ε • δx) (k + ε • δk) s ⟨h1, h2, h3⟩).deriv
      have hc := hcons (x + ε • δx) (k + ε • δk) s h1 h2 h3
      rw [S_4_2_hilbert_jacobi_v1.mp_eq, S_4_2_hilbert_jacobi_v1.mp_eq] at hc
      rw [← hd, hG, S_4_2_hilbert_jacobi_v1.mp_eq]
      exact hc
    have hu := (hR.congr_of_eventuallyEq heq).unique hL
    rw [hG] at hu
    exact hu.symm
  have hP : ∀ s : ℂ, ‖s‖ < T → HasDerivAt (fun s' : ℂ => ∑ a, ∑ b,
      g (γ x k s') a b * deriv (γ x k) s' a * fderiv ℂ Gm (x, k, s') δ b) 0 s := by
    intro s hs
    have hm : ((x, k, s) : Point × Point × ℂ) ∈ flowDom R K T := ⟨hx, hk, hs⟩
    have hyρ := hρ x k s hx hk hs
    obtain ⟨han, hsy, hdet⟩ := hg (γ x k s) hyρ
    have hi : g (γ x k s) * ordinaryMetricInverse g (γ x k s) = 1 :=
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
    have hc := hderiv x k s hm
    have hv := hasDerivAt_pi.mp ((hgeo x k hx hk).2.2 s hs)
    have hJ : HasDerivAt (fun s' : ℂ => fderiv ℂ Gm (x, k, s') δ)
        (fderiv ℂ (fderiv ℂ Gm) (x, k, s) e3 δ) s := by
      have h2 := (hdiff2 _ hm).hasFDerivAt.comp_hasDerivAt s (hl x k s)
      exact (ContinuousLinearMap.apply ℂ Point δ).hasFDerivAt.comp_hasDerivAt s h2
    have hJc := hasDerivAt_pi.mp hJ
    have hsum : HasDerivAt (fun s' : ℂ => ∑ a, ∑ b,
        g (γ x k s') a b * deriv (γ x k) s' a * fderiv ℂ Gm (x, k, s') δ b)
        (∑ a, ∑ b, ((∑ i, deriv (γ x k) s i * metricFirst g (γ x k s) i a b) *
          deriv (γ x k) s a * fderiv ℂ Gm (x, k, s) δ b +
          g (γ x k s) a b * (-christoffelAction g (γ x k s) (deriv (γ x k) s)
            (deriv (γ x k) s)) a * fderiv ℂ Gm (x, k, s) δ b +
          g (γ x k s) a b * deriv (γ x k) s a *
            fderiv ℂ (fderiv ℂ Gm) (x, k, s) e3 δ b)) s := by
      apply HasDerivAt.fun_sum
      intro a _
      apply HasDerivAt.fun_sum
      intro b _
      have h := ((S_4_2_hilbert_jacobi_v1.hasDerivAt_g g (γ x k) _ s a b hc (han a b)).mul
        (hv a)).mul (hJc b)
      rw [← hc.deriv] at h
      exact h.congr_deriv (by simp only [Pi.mul_apply]; ring)
    rw [S_4_2_hilbert_jacobi_v1.alg g (γ x k s) (deriv (γ x k) s) (fderiv ℂ Gm (x, k, s) δ)
      (fderiv ℂ (fderiv ℂ Gm) (x, k, s) e3 δ) hi hsy, hvar s hs, mul_zero] at hsum
    exact hsum
  have hT0 : ‖(0 : ℂ)‖ < T := by
    rw [norm_zero]
    exact hT
  have hconst := (convex_ball (0 : ℂ) T).norm_image_sub_le_of_norm_deriv_le (C := 0)
    (f := fun s' : ℂ => ∑ a, ∑ b,
      g (γ x k s') a b * deriv (γ x k) s' a * fderiv ℂ Gm (x, k, s') δ b)
    (fun s hs => (hP s (mem_ball_zero_iff.mp hs)).differentiableAt)
    (fun s hs => by rw [(hP s (mem_ball_zero_iff.mp hs)).deriv, norm_zero])
    (mem_ball_zero_iff.mpr hT0) (mem_ball_zero_iff.mpr ht)
  rw [zero_mul] at hconst
  have heqP : (∑ a, ∑ b, g (γ x k t) a b * deriv (γ x k) t a * fderiv ℂ Gm (x, k, t) δ b) =
      ∑ a, ∑ b, g (γ x k 0) a b * deriv (γ x k) 0 a * fderiv ℂ Gm (x, k, 0) δ b :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hconst)
  have hJ0 : fderiv ℂ Gm (x, k, 0) δ = δx := by
    have hm : ((x, k, (0 : ℂ)) : Point × Point × ℂ) ∈ flowDom R K T := ⟨hx, hk, hT0⟩
    have hY := (hdiff _ hm).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hp 0) (hp0 0)
    have h1 : HasDerivAt (fun ε : ℂ => x + ε • δx) δx 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δx).const_add x
    have heq : (Gm ∘ fun ε : ℂ => ((x + ε • δx, k + ε • δk, (0 : ℂ)) : Point × Point × ℂ))
        =ᶠ[𝓝 0] (fun ε : ℂ => x + ε • δx) := by
      filter_upwards [hev 0 hT0] with ε hε
      obtain ⟨h1', h2', -⟩ := hε
      simp only [Function.comp_apply, hG]
      exact (hgeo (x + ε • δx) (k + ε • δk) h1' h2').1
    exact ((h1.congr_of_eventuallyEq heq).unique hY).symm
  obtain ⟨h0, hd0, -⟩ := hgeo x k hx hk
  rw [S_4_2_hilbert_jacobi_v1.mp_eq, S_4_2_hilbert_jacobi_v1.mp_eq, heqP, h0, hd0, hJ0]

end ProjectiveTwistorEinsteinGerms.Cards
