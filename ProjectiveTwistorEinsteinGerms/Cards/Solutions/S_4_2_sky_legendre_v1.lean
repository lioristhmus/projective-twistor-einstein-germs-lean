module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_legendre
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_form_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_transition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_jacobi
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_open_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators Matrix

theorem S_4_2_sky_legendre_v1.hitBase_line (c : Bool × Bool) (Φ : ℂ → (Fin 5 → ℂ))
    (Φ' : Fin 5 → ℂ) (t : ℂ) (hΦ : HasDerivAt Φ Φ' t) :
    HasDerivAt (fun s => hitBase c (Φ s)) (hitBase c Φ') t := by
  have hc := hasDerivAt_pi.mp hΦ
  rw [hasDerivAt_pi]
  intro p
  unfold hitBase
  split_ifs
  · exact hasDerivAt_const t 0
  · exact hc 0
  · exact hc 1
  · exact hc 2

theorem S_4_2_sky_legendre_v1.pair_frame (A M : Matrix Index Index ℂ) (u w : Point) :
    metricPair (Aᵀ * M * A) u w = metricPair M (A.mulVec u) (A.mulVec w) := by
  unfold metricPair
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

theorem S_4_2_sky_legendre_v1.lin2 (M : Matrix Index Index ℂ) (u x : Point) (a b : ℂ) :
    metricPair M (a • u) (x + b • u) = a * (metricPair M u x + b * metricPair M u u) := by
  simp only [metricPair, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

theorem S_4_2_sky_legendre_v1.pair_diff (g : MetricField) (y k : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) y) :
    DifferentiableAt ℂ (fun p : Point × Point => metricPair (g p.1) p.2 p.2) (y, k) := by
  have hgd : ∀ a b, DifferentiableAt ℂ (fun p : Point × Point => g p.1 a b) (y, k) := by
    intro a b
    have h1 := (hg a b).differentiableAt
    have h2 : DifferentiableAt ℂ (fun p : Point × Point => p.1) (y, k) := differentiableAt_fst
    exact h1.comp (y, k) h2
  have hcomp : ∀ a, DifferentiableAt ℂ (fun p : Point × Point => p.2 a) (y, k) :=
    fun a => differentiableAt_pi.mp differentiableAt_snd a
  simp only [metricPair, dotProduct, Matrix.mulVec]
  apply DifferentiableAt.fun_sum
  intro a _
  apply (hcomp a).mul
  apply DifferentiableAt.fun_sum
  intro b _
  exact (hgd a b).mul (hcomp b)

/-- The frame image of a fixed vector is holomorphic in the base point. -/
theorem S_4_2_sky_legendre_v1.normal_le (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

theorem S_4_2_sky_legendre_v1.cdiff (a : Bool) (ζ0 : ℂ) :
    DifferentiableAt ℂ (fun ζ : ℂ => if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) ζ0 := by
  by_cases hn : ‖ζ0‖ ≤ 1
  · have h1 : (p1Normal a ζ0).1 = a := by simp [p1Normal, hn]
    rw [show (fun ζ : ℂ => if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) = fun ζ => ζ from
      funext fun ζ => by simp [h1]]
    exact differentiableAt_id
  · have hz0 : ζ0 ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hn
      exact hn zero_le_one
    have h1 : (p1Normal a ζ0).1 = !a := by simp [p1Normal, hn]
    rw [show (fun ζ : ℂ => if (p1Normal a ζ0).1 = a then ζ else ζ⁻¹) = fun ζ => ζ⁻¹ from
      funext fun ζ => by cases a <;> simp [h1]]
    exact differentiableAt_inv hz0

theorem S_4_2_sky_legendre_v1.nullDir_diff (c : Bool × Bool) :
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

theorem S_4_2_sky_legendre_v1.dir_diff (A : Matrix Index Index ℂ) (c : Bool × Bool)
    (ζ : ℂ × ℂ) : DifferentiableAt ℂ (fun ζ' : ℂ × ℂ => A.mulVec (nullDir c ζ')) ζ := by
  rw [differentiableAt_pi]
  intro m
  simp only [Matrix.mulVec, dotProduct]
  apply DifferentiableAt.fun_sum
  intro b _
  exact (differentiableAt_pi.mp (S_4_2_sky_legendre_v1.nullDir_diff c ζ) b).const_mul _

/-- Legendre in the sky chart: the Hilbert form kills the direction derivative of the branch. -/
theorem S_4_2_sky_legendre_v1.own (hBr : T_4_2_sky_branch)
    (hJ : T_4_2_hilbert_jacobi) (hN : T_4_2_null_readout)
    (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ) (hD : IsHitFlowData g F γ ρ₀ R K T) (hr : 0 < r) (hrR : r ≤ R)
    (h3r : 3 * r ≤ Tm) (hTm : Tm ≤ T) (x : Point) (hx : ‖x‖ < r / 5) (c : Bool × Bool)
    (ζ : ℂ × ℂ) (hζ1 : ‖ζ.1‖ < 5 / 4) (hζ2 : ‖ζ.2‖ < 5 / 4) (u : ℂ × ℂ) :
    metricPair (g (hitBase c (skyBranch F γ Tm r x c ζ).1))
      (canonDir F c (skyBranch F γ Tm r x c ζ).1)
      (hitBase c (fderiv ℂ (fun ζ' => (skyBranch F γ Tm r x c ζ').1) ζ u)) = 0 := by
  obtain ⟨hspec, hbhol⟩ := hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm
  obtain ⟨hnull, -⟩ := hN
  have hD' := hD
  obtain ⟨-, -, hRρ, -, hg, hF, hflow, hdirK, hρ, hγa, -, hvel, -⟩ := hD'
  have hxR : ‖x‖ < R := by linarith [norm_nonneg x]
  set B : ℂ × ℂ → (Fin 5 → ℂ) × ℂ × ℂ := fun ζ' => skyBranch F γ Tm r x c ζ' with hB
  set Kd : ℂ × ℂ → Point := fun ζ' => (F x).mulVec (nullDir c ζ') with hKd
  have hSo : IsOpen {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧
      ‖q.2.2‖ < 5 / 4} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hBd : DifferentiableAt ℂ B ζ := by
    have h1 := ((hbhol c) (x, ζ) ⟨hx, hζ1, hζ2⟩).differentiableAt
      (hSo.mem_nhds ⟨hx, hζ1, hζ2⟩)
    have h2 : DifferentiableAt ℂ (fun ζ' : ℂ × ℂ => ((x, ζ') : Point × (ℂ × ℂ))) ζ := by
      fun_prop
    have h3 : DifferentiableAt ℂ ((fun q : Point × (ℂ × ℂ) => skyBranch F γ Tm r q.1 c q.2) ∘
        (fun ζ' : ℂ × ℂ => ((x, ζ') : Point × (ℂ × ℂ)))) ζ := h1.comp ζ h2
    exact h3
  have hwd : DifferentiableAt ℂ (fun ζ' => (B ζ').1) ζ := hBd.fst
  have hτd : DifferentiableAt ℂ (fun ζ' => (B ζ').2.2) ζ := hBd.snd.snd
  have hKdd : DifferentiableAt ℂ Kd ζ := S_4_2_sky_legendre_v1.dir_diff (F x) c ζ
  obtain ⟨-, hs0, hτT0, hpos0, hvel0⟩ := (hspec x c ζ hx hζ1 hζ2).1
  set δ := fderiv ℂ (fun ζ' => (B ζ').1) ζ u with hδ
  have hline : HasDerivAt (fun t : ℂ => ζ + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add ζ
  have hl0 : ζ = (fun t : ℂ => ζ + t • u) 0 := by simp
  have hlt : Tendsto (fun t : ℂ => ζ + t • u) (𝓝 0) (𝓝 ζ) := by
    have h := hline.continuousAt.tendsto
    have h0 : ζ + (0 : ℂ) • u = ζ := by simp
    rw [h0] at h
    exact h
  have hballo : IsOpen {ζ' : ℂ × ℂ | ‖ζ'.1‖ < 5 / 4 ∧ ‖ζ'.2‖ < 5 / 4} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hwl := hwd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hl0
  have hyl := S_4_2_sky_legendre_v1.hitBase_line c _ _ 0 hwl
  have hkl := hKdd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hl0
  have htl := hτd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hl0
  have hin := (hasDerivAt_const (0 : ℂ) x).prodMk (hkl.prodMk htl)
  obtain ⟨Gm, hGm⟩ : ∃ Gm : Point × Point × ℂ → Point,
      Gm = fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2 := ⟨_, rfl⟩
  have hG : ∀ (x' k' : Point) (t' : ℂ), Gm (x', k', t') = γ x' k' t' := by
    intro x' k' t'
    rw [hGm]
  have hKx : ‖Kd ζ‖ < K := hdirK c x ζ hxR (by linarith) (by linarith)
  have hτ0T : ‖(B ζ).2.2‖ < T := lt_of_lt_of_le hτT0 hTm
  have hq0 : ((x, Kd ζ, (B ζ).2.2) : Point × Point × ℂ) ∈ flowDom R K T := ⟨hxR, hKx, hτ0T⟩
  have hGd : DifferentiableAt ℂ Gm (x, Kd ζ, (B ζ).2.2) := by
    rw [hGm]
    exact (hγa _ hq0).differentiableAt
  have h3 := hGd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hin (by simp)
  have hu : fderiv ℂ Gm (x, Kd ζ, (B ζ).2.2)
      ((0 : Point), fderiv ℂ Kd ζ u, fderiv ℂ (fun ζ' => (B ζ').2.2) ζ u) = hitBase c δ := by
    refine (h3.congr_of_eventuallyEq ?_).unique hyl
    filter_upwards [hlt.eventually (hballo.mem_nhds ⟨hζ1, hζ2⟩)] with t ht
    obtain ⟨-, -, -, hh, -⟩ := (hspec x c (ζ + t • u) hx ht.1 ht.2).1
    simp only [Function.comp_apply, hG]
    exact hh.symm
  have hsplit : (((0 : Point), fderiv ℂ Kd ζ u, fderiv ℂ (fun ζ' => (B ζ').2.2) ζ u) :
      Point × Point × ℂ) = ((0 : Point), fderiv ℂ Kd ζ u, (0 : ℂ)) +
      fderiv ℂ (fun ζ' => (B ζ').2.2) ζ u • ((0 : Point), (0 : Point), (1 : ℂ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul] at hu
  have hV : fderiv ℂ Gm (x, Kd ζ, (B ζ).2.2) ((0 : Point), (0 : Point), (1 : ℂ)) =
      deriv (γ x (Kd ζ)) (B ζ).2.2 := by
    have hl' : HasDerivAt (fun t : ℂ => ((x, Kd ζ, t) : Point × Point × ℂ))
        ((0 : Point), (0 : Point), (1 : ℂ)) (B ζ).2.2 :=
      (hasDerivAt_const _ x).prodMk ((hasDerivAt_const _ (Kd ζ)).prodMk (hasDerivAt_id _))
    have h := hGd.hasFDerivAt.comp_hasDerivAt (B ζ).2.2 hl'
    have hfun : (Gm ∘ fun t : ℂ => ((x, Kd ζ, t) : Point × Point × ℂ)) = γ x (Kd ζ) := by
      funext t
      exact hG _ _ _
    rw [hfun] at h
    exact h.deriv.symm
  have hkc : canonDir F c (B ζ).1 = ((B ζ).2.1)⁻¹ • deriv (γ x (Kd ζ)) (B ζ).2.2 := by
    rw [hvel0, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  have hFx := hF.2 x (mem_ball_zero_iff.mpr hxR)
  have hcons := fun x' k' t' hx' hk' ht' => (hvel x' k' t' hx' hk' ht').2
  have hVV : metricPair (g (γ x (Kd ζ) (B ζ).2.2)) (deriv (γ x (Kd ζ)) (B ζ).2.2)
      (deriv (γ x (Kd ζ)) (B ζ).2.2) = 0 := by
    rw [hcons x (Kd ζ) _ hxR hKx hτ0T]
    show metricPair (g x) ((F x).mulVec (nullDir c ζ)) ((F x).mulVec (nullDir c ζ)) = 0
    rw [← S_4_2_sky_legendre_v1.pair_frame, hFx.2.1]
    exact hnull c ζ
  have hpd := S_4_2_sky_legendre_v1.pair_diff g x (Kd ζ) (hg x (lt_trans hxR hRρ)).1
  have hcond : fderiv ℂ (fun p : Point × Point => metricPair (g p.1) p.2 p.2) (x, Kd ζ)
      ((0 : Point), fderiv ℂ Kd ζ u) = 0 := by
    have hP := hpd.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const (0 : ℂ) x).prodMk hkl) (by simp)
    refine (((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ?_).unique hP).symm
    filter_upwards with t
    simp only [Function.comp_apply]
    show metricPair (g x) ((F x).mulVec (nullDir c (ζ + t • u)))
      ((F x).mulVec (nullDir c (ζ + t • u))) = 0
    rw [← S_4_2_sky_legendre_v1.pair_frame, hFx.2.1]
    exact hnull c _
  have hjac := hJ g γ ρ₀ R K T hg hRρ hflow hγa hρ hcons x (Kd ζ) 0 (fderiv ℂ Kd ζ u)
    hxR hKx hcond (B ζ).2.2 hτ0T
  rw [← hGm] at hjac
  rw [← hu, hV, ← hpos0, hkc, S_4_2_sky_legendre_v1.lin2, hVV, hjac]
  simp [metricPair]

theorem S_4_2_sky_legendre_v1 (hLo : T_4_2_sky_local) (hBr : T_4_2_sky_branch)
    (hFH : T_4_2_hilbert_form_holo) (hTR : T_4_2_hilbert_transition)
    (hJ : T_4_2_hilbert_jacobi) (hOH : T_4_2_hit_open_holo) (hHA : T_4_2_hit_atlas_core)
    (hN : T_4_2_null_readout) : T_4_2_sky_legendre := by
  unfold T_4_2_sky_legendre
  intro g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x hx a b z j hj w₀
  obtain ⟨hval, hev⟩ := hLo g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ x a b z hx
  obtain ⟨heval, -⟩ := hFH g F γ ρ₀ R K T r ι e hD hrR
  have hA := hHA g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  set c := skyChart a b z with hc
  set i₀ := e.symm c with hi₀
  have hei : e i₀ = c := by rw [hi₀, Equiv.apply_symm_apply]
  obtain ⟨ζt, hζt⟩ : ∃ f : ℂ × ℂ → ℂ × ℂ, f = fun z' =>
      ((if c.1 = a then z'.1 else z'.1⁻¹), (if c.2 = b then z'.2 else z'.2⁻¹)) := ⟨_, rfl⟩
  have hζz : ζt z = skyCoord a b z := by rw [hζt]; exact hval
  have hζ1 : ‖(skyCoord a b z).1‖ < 5 / 4 :=
    lt_of_le_of_lt (S_4_2_sky_legendre_v1.normal_le a z.1) (by norm_num)
  have hζ2 : ‖(skyCoord a b z).2‖ < 5 / 4 :=
    lt_of_le_of_lt (S_4_2_sky_legendre_v1.normal_le b z.2) (by norm_num)
  have hζd : DifferentiableAt ℂ ζt z := by
    rw [hζt]
    exact DifferentiableAt.prodMk
      ((S_4_2_sky_legendre_v1.cdiff a z.1).comp z differentiableAt_fst)
      ((S_4_2_sky_legendre_v1.cdiff b z.2).comp z differentiableAt_snd)
  -- the branch along `ζt`
  obtain ⟨hspec, hbhol⟩ := hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm
  have hSo : IsOpen {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧
      ‖q.2.2‖ < 5 / 4} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hBd : DifferentiableAt ℂ (fun ζ' => (skyBranch F γ Tm r x c ζ').1) (skyCoord a b z) := by
    have h1 := ((hbhol c) (x, skyCoord a b z) ⟨hx, hζ1, hζ2⟩).differentiableAt
      (hSo.mem_nhds ⟨hx, hζ1, hζ2⟩)
    have h2 : DifferentiableAt ℂ (fun ζ' : ℂ × ℂ => ((x, ζ') : Point × (ℂ × ℂ)))
        (skyCoord a b z) := by fun_prop
    have h3 : DifferentiableAt ℂ ((fun q : Point × (ℂ × ℂ) => skyBranch F γ Tm r q.1 c q.2) ∘
        (fun ζ' : ℂ × ℂ => ((x, ζ') : Point × (ℂ × ℂ)))) (skyCoord a b z) := h1.comp _ h2
    exact h3.fst
  have hBd' : DifferentiableAt ℂ (fun ζ' => (skyBranch F γ Tm r x c ζ').1) (ζt z) := by
    rw [hζz]
    exact hBd
  have hBz : DifferentiableAt ℂ (fun z' => (skyBranch F γ Tm r x c (ζt z')).1) z :=
    hBd'.comp z hζd
  -- the chart `j` contains the branch point
  have hwj : (skyBranch F γ Tm r x c (skyCoord a b z)).1 ∈ hitOverlap F γ Tm r (e i₀) (e j) := hj
  obtain ⟨hOo, hφd⟩ := hOH g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i₀ j
  have hcontB : ContinuousAt (fun z' => (skyBranch F γ Tm r x c (ζt z')).1) z := hBz.continuousAt
  have hev2 : ∀ᶠ z' in 𝓝 z, (skyBranch F γ Tm r x c (ζt z')).1 ∈
      hitOverlap F γ Tm r (e i₀) (e j) := by
    apply hcontB.preimage_mem_nhds
    show hitOverlap F γ Tm r (e i₀) (e j) ∈ 𝓝 (skyBranch F γ Tm r x c (ζt z)).1
    rw [hζz]
    exact hOo.mem_nhds hwj
  have ht : Tendsto (fun z' : ℂ × ℂ => ((x, z') : MPt × (ℂ × ℂ))) (𝓝 z) (𝓝 (x, z)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  -- the chart-`j` coordinates near `z`
  have heq : (fun z' => atlasCoord φ (skyFamily F γ Tm r e x a b z') j) =ᶠ[𝓝 z]
      (fun z' => φ i₀ j (skyBranch F γ Tm r x c (ζt z')).1) := by
    filter_upwards [ht.eventually hev, hev2] with z' h1 h2
    obtain ⟨-, -, -, hs1, hs2⟩ := h1
    rw [hζt] at h2 ⊢
    have hcoc := (hA.2.2.2.2.2.2.1 _ i₀ j _ hs1 (by rw [hs2]; exact h2))
    show φ (skyFamily F γ Tm r e x a b z').1 j (skyFamily F γ Tm r e x a b z').2 = _
    rw [← hcoc.2, hs2]
  rw [heq.fderiv_eq]
  have hdφ : DifferentiableAt ℂ (φ i₀ j) (skyBranch F γ Tm r x c (ζt z)).1 := by
    rw [hζz]
    exact (hφd _ hwj).differentiableAt (hOo.mem_nhds hwj)
  rw [show (fun z' => φ i₀ j (skyBranch F γ Tm r x c (ζt z')).1) =
    φ i₀ j ∘ (fun z' => (skyBranch F γ Tm r x c (ζt z')).1) from rfl, fderiv_comp z hdφ hBz]
  have hdB : fderiv ℂ (fun z' => (skyBranch F γ Tm r x c (ζt z')).1) z w₀ =
      fderiv ℂ (fun ζ' => (skyBranch F γ Tm r x c ζ').1) (skyCoord a b z)
        (fderiv ℂ ζt z w₀) := by
    rw [show (fun z' => (skyBranch F γ Tm r x c (ζt z')).1) =
      (fun ζ' => (skyBranch F γ Tm r x c ζ').1) ∘ ζt from rfl]
    rw [fderiv_comp z hBd' hζd, hζz]
    rfl
  show hilbertForm g F e j (atlasCoord φ (skyFamily F γ Tm r e x a b z) j)
    (fderiv ℂ (φ i₀ j) (skyBranch F γ Tm r x c (ζt z)).1
      (fderiv ℂ (fun z' => (skyBranch F γ Tm r x c (ζt z')).1) z w₀)) = 0
  rw [hdB]
  simp only [hζz]
  have hc' : atlasCoord φ (skyFamily F γ Tm r e x a b z) j =
      φ i₀ j (skyBranch F γ Tm r x c (skyCoord a b z)).1 := rfl
  rw [hc', (hTR g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i₀ j).2 _ hwj, heval, hei,
    S_4_2_sky_legendre_v1.own hBr hJ hN g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x hx c
      (skyCoord a b z) hζ1 hζ2, mul_zero]

end ProjectiveTwistorEinsteinGerms.Cards
