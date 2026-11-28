module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_curve
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_flow_reparam
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_2_ray_frame_curve_v1.basis_sum (d : Fin 6 → ℂ) :
    d = ∑ m, d m • (Pi.single m 1 : Fin 6 → ℂ) := by
  funext l
  simp [Finset.sum_apply, Pi.single_apply]

theorem S_4_2_ray_frame_curve_v1.sum_col (M : Matrix (Fin 6) (Fin 6) ℂ) (d : Fin 6 → ℂ) :
    ∑ m, d m • M.mulVec (Pi.single m 1) = M.mulVec d := by
  conv_rhs => rw [S_4_2_ray_frame_curve_v1.basis_sum d]
  rw [Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]

theorem S_4_2_ray_frame_curve_v1.mulVec_hasDerivAt (C : Matrix (Fin 6) (Fin 6) ℂ)
    (w : ℂ → Fin 6 → ℂ) (w' : Fin 6 → ℂ) (t : ℂ) (h : HasDerivAt w w' t) :
    HasDerivAt (fun s => C.mulVec (w s)) (C.mulVec w') t := by
  have e : (fun s => C.mulVec (w s)) = fun s => ∑ m, w s m • C.mulVec (Pi.single m 1) :=
    funext fun s => (S_4_2_ray_frame_curve_v1.sum_col C (w s)).symm
  rw [e, ← S_4_2_ray_frame_curve_v1.sum_col C w']
  exact HasDerivAt.fun_sum fun m _ => ((hasDerivAt_pi.1 h) m).smul_const _

theorem S_4_2_ray_frame_curve_v1.nd_diff (c : Bool × Bool) (p : Index) :
    Differentiable ℂ (fun z : ℂ × ℂ => nullDir c z p) := by
  have h1 : Differentiable ℂ (fun z : ℂ × ℂ => p1Spinor c.1 z.1 p.1) := by
    by_cases h : p.1 = p1Hat c.1
    · have e : (fun z : ℂ × ℂ => p1Spinor c.1 z.1 p.1) = fun _ => 1 := by
        funext z
        simp [p1Spinor, h]
      rw [e]
      exact differentiable_const _
    · have e : (fun z : ℂ × ℂ => p1Spinor c.1 z.1 p.1) = fun z => z.1 := by
        funext z
        simp [p1Spinor, h]
      rw [e]
      exact differentiable_fst
  have h2 : Differentiable ℂ (fun z : ℂ × ℂ => p1Spinor c.2 z.2 p.2) := by
    by_cases h : p.2 = p1Hat c.2
    · have e : (fun z : ℂ × ℂ => p1Spinor c.2 z.2 p.2) = fun _ => 1 := by
        funext z
        simp [p1Spinor, h]
      rw [e]
      exact differentiable_const _
    · have e : (fun z : ℂ × ℂ => p1Spinor c.2 z.2 p.2) = fun z => z.2 := by
        funext z
        simp [p1Spinor, h]
      rw [e]
      exact differentiable_snd
  exact h1.mul h2

theorem S_4_2_ray_frame_curve_v1.flowDom_open (R K T : ℝ) :
    IsOpen (flowDom R K T) := by
  unfold flowDom
  exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
      continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))

/-- Along the section the hit point `w₀` is fixed, `X(t) = γ(y₀, k₀, σ(t))` with `σ = -s τ`, and
`P(y₀, k₀, σ(t)) · Q(t) = 1` for `Q(t) = P(X, K, τ)` (cocycle, back to time `0`). Differentiating
`P(y₀, k₀, σ(t)) Q(t) v = v` gives `P₀ Q'v = σ' D_{γ'} v`, so `Q'v = Q₀ trConn(x, X', v)`; the frame
is `G M⁻¹ Q(t) e_k` with constant `G, M`. -/
theorem S_4_2_ray_frame_curve_v1 (hLS : T_4_2_sky_local_section) (hBr : T_4_2_sky_branch)
    (hEs : T_4_2_sky_branch_estimates) (hCo : T_4_2_tractor_transport_cocycle)
    (hFR : T_4_2_flow_reparam) (hTL : T_4_2_tractor_linear) : T_4_2_ray_frame_curve := by
  unfold T_4_2_ray_frame_curve
  intro Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x c ζ i hx hz1 hz2 _hi
  obtain ⟨X, Z, t₀, hX0, hZ0, hXd, hZd, hXt, hevS⟩ :=
    hLS g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x c ζ hx hz1 hz2
  refine ⟨X, Z, t₀, hX0, hZ0, hXd, hZd, hXt, hevS, fun kk => ?_⟩
  have hD' := hD
  obtain ⟨-, -, -, -, hg, hframe, hflow, hdirK, hρ, -⟩ := hD'
  obtain ⟨hspec, hBH⟩ := hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm
  obtain ⟨-, -, -, hlin4, -, hCLM⟩ := hTL
  have hTpos : 3 * r ≤ T := le_trans h3r hTm
  set w0 := (skyBranch F γ Tm r x c ζ).1 with hw0
  obtain ⟨hw0C, -, -⟩ := (hspec x c ζ hx hz1 hz2).1
  have hy0R : ‖hitBase c w0‖ < R := lt_of_lt_of_le hw0C.1 hrR
  have hk0K : ‖canonDir F c w0‖ < K := hdirK c _ (w0 3, w0 4) hy0R hw0C.2.1 hw0C.2.2
  have hxR : ‖x‖ < R := by linarith [norm_nonneg x]
  -- the line `t ↦ (w₀, t)`
  have hℓ : HasDerivAt (fun t : ℂ => ((w0, t) : (Fin 5 → ℂ) × ℂ)) ((0, 1) : (Fin 5 → ℂ) × ℂ) t₀ :=
    (hasDerivAt_const t₀ w0).prodMk (hasDerivAt_id t₀)
  have hℓt : Tendsto (fun t : ℂ => ((w0, t) : (Fin 5 → ℂ) × ℂ)) (𝓝 t₀) (𝓝 (w0, t₀)) :=
    (continuous_const.prodMk continuous_id).tendsto t₀
  have hevT := hℓt.eventually hevS
  have hXl : HasDerivAt (fun t : ℂ => X (w0, t)) (fderiv ℂ X (w0, t₀) (0, 1)) t₀ :=
    hXd.hasFDerivAt.comp_hasDerivAt t₀ hℓ
  have hZl : HasDerivAt (fun t : ℂ => Z (w0, t)) (fderiv ℂ Z (w0, t₀) (0, 1)) t₀ :=
    hZd.hasFDerivAt.comp_hasDerivAt t₀ hℓ
  -- the branch along the line
  have hSo : IsOpen {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧
      ‖q.2.2‖ < 5 / 4} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hbd : DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) => skyBranch F γ Tm r q.1 c q.2)
      (X (w0, t₀), Z (w0, t₀)) := by
    rw [hX0, hZ0]
    exact (hBH c _ ⟨hx, hz1, hz2⟩).differentiableAt (hSo.mem_nhds ⟨hx, hz1, hz2⟩)
  have hbt : DifferentiableAt ℂ (fun t : ℂ => skyBranch F γ Tm r (X (w0, t)) c (Z (w0, t))) t₀ :=
    DifferentiableAt.comp (g := fun q : Point × (ℂ × ℂ) => skyBranch F γ Tm r q.1 c q.2)
      (f := fun t : ℂ => ((X (w0, t), Z (w0, t)) : Point × (ℂ × ℂ))) t₀ hbd
      (hXl.differentiableAt.prodMk hZl.differentiableAt)
  set σ : ℂ → ℂ := fun t => -(skyBranch F γ Tm r (X (w0, t)) c (Z (w0, t))).2.1 *
    (skyBranch F γ Tm r (X (w0, t)) c (Z (w0, t))).2.2 with hσdef
  have hσd : HasDerivAt σ (deriv σ t₀) t₀ := (hbt.snd.fst.neg.mul hbt.snd.snd).hasDerivAt
  set Q : ℂ → Matrix (Fin 6) (Fin 6) ℂ := fun t => P (X (w0, t))
    ((F (X (w0, t))).mulVec (nullDir c (Z (w0, t))))
    (skyBranch F γ Tm r (X (w0, t)) c (Z (w0, t))).2.2 with hQdef
  -- the key identities near `t₀`
  have hkey : ∀ᶠ t in 𝓝 t₀, P (hitBase c w0) (canonDir F c w0) (σ t) * Q t = 1 ∧
      γ (hitBase c w0) (canonDir F c w0) (σ t) = X (w0, t) ∧ ‖σ t‖ < T ∧
      (skyBranch F γ Tm r (X (w0, t)) c (Z (w0, t))).1 = w0 := by
    filter_upwards [hevT] with t ht
    obtain ⟨hXr, hZ1, hZ2, hb⟩ := ht
    have hb' : (skyBranch F γ Tm r (X (w0, t)) c (Z (w0, t))).1 = w0 := hb
    have hH := (hspec (X (w0, t)) c (Z (w0, t)) hXr hZ1 hZ2).1
    obtain ⟨-, hKk, -, hEst⟩ :=
      hEs g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm (X (w0, t)) c (Z (w0, t)) hXr hZ1 hZ2
    obtain ⟨hτb, -, -, hsu, -⟩ := hEst _ _ _ hH
    obtain ⟨-, hs0, hτT, hγτ, hdτ⟩ := hH
    rw [hb'] at hγτ hdτ
    set s := (skyBranch F γ Tm r (X (w0, t)) c (Z (w0, t))).2.1 with hsd
    set τ := (skyBranch F γ Tm r (X (w0, t)) c (Z (w0, t))).2.2 with hτd
    set Xt := X (w0, t) with hXtd
    set Kt := (F Xt).mulVec (nullDir c (Z (w0, t))) with hKtd
    have hXR : ‖Xt‖ < R := by linarith [norm_nonneg Xt]
    have hτT' : ‖τ‖ < T := lt_of_lt_of_le hτT hTm
    have h1 : ‖s‖ * ‖τ‖ ≤ 23 / 20 * (32 / 15 * ‖Xt‖) :=
      mul_le_mul hsu hτb (norm_nonneg _) (by norm_num)
    have hu : ‖-s * τ‖ < T := by
      rw [norm_mul, norm_neg]
      linarith [norm_nonneg Xt]
    have h0 : τ + s⁻¹ * (-s * τ) = 0 := by
      rw [← mul_assoc, mul_neg, inv_mul_cancel₀ hs0]
      ring
    have hz : ‖τ + s⁻¹ * (-s * τ)‖ < T := by
      rw [h0, norm_zero]
      linarith
    have hc1 : ‖γ Xt Kt τ‖ < R := by rw [hγτ]; exact hy0R
    have hc2 : ‖s⁻¹ • deriv (γ Xt Kt) τ‖ < K := by
      rw [hdτ, smul_smul, inv_mul_cancel₀ hs0, one_smul]
      exact hk0K
    have hC := hCo Λ g γ P ρ₀ R K T hg hflow hP hρ Xt Kt τ s⁻¹ hXR hKk hτT' hc1 hc2 (-s * τ) hu hz
    have hF := (hFR g γ ρ₀ R K T (fun y hy => ⟨(hg y hy).1, (hg y hy).2.2⟩) hflow hρ Xt Kt τ s⁻¹
      hXR hKk hτT' hc1 hc2 (-s * τ) hu hz).1
    rw [hγτ, hdτ, smul_smul, inv_mul_cancel₀ hs0, one_smul, h0, (hP.2 Xt Kt hXR hKk).1] at hC
    rw [hγτ, hdτ, smul_smul, inv_mul_cancel₀ hs0, one_smul, h0, (hflow.2 Xt Kt hXR hKk).1] at hF
    exact ⟨hC, hF, hu, hb'⟩
  obtain ⟨hA0Q0, hγ0, hσT, -⟩ := hkey.self_of_nhds
  -- the transport `A(σ) = P(y₀, k₀, σ)` near `σ₀ = σ t₀`
  have hA : ∀ u : Fin 6 → ℂ, HasDerivAt (fun ρ => (P (hitBase c w0) (canonDir F c w0) ρ).mulVec u)
      (-trConn Λ g (γ (hitBase c w0) (canonDir F c w0) (σ t₀))
        (deriv (γ (hitBase c w0) (canonDir F c w0)) (σ t₀))
        ((P (hitBase c w0) (canonDir F c w0) (σ t₀)).mulVec u)) (σ t₀) :=
    fun u => (hP.2 _ _ hy0R hk0K).2 (σ t₀) hσT u
  rw [hγ0, hX0] at hA
  -- `Q` along the line
  have hFx : ∀ m p, DifferentiableAt ℂ (fun t : ℂ => F (X (w0, t)) m p) t₀ := by
    intro m p
    have h1 : DifferentiableAt ℂ (fun y => F y m p) (X (w0, t₀)) := by
      rw [hX0]
      exact ((hframe.2 x (mem_ball_zero_iff.mpr hxR)).1 m p).differentiableAt
    exact h1.comp t₀ hXl.differentiableAt
  have hKd : DifferentiableAt ℂ
      (fun t : ℂ => (F (X (w0, t))).mulVec (nullDir c (Z (w0, t)))) t₀ := by
    rw [differentiableAt_pi]
    intro m
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun p _ => (hFx m p).mul
      (DifferentiableAt.comp (g := fun z : ℂ × ℂ => nullDir c z p) t₀
        ((S_4_2_ray_frame_curve_v1.nd_diff c p) _) hZl.differentiableAt)
  have hQd : ∀ l m, DifferentiableAt ℂ (fun t => Q t l m) t₀ := by
    intro l m
    have hpt : ((X (w0, t₀), (F (X (w0, t₀))).mulVec (nullDir c (Z (w0, t₀))),
        (skyBranch F γ Tm r (X (w0, t₀)) c (Z (w0, t₀))).2.2) : Point × Point × ℂ) ∈
        flowDom R K T := by
      rw [hX0, hZ0]
      obtain ⟨-, hKk0, -, -⟩ := hEs g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x c ζ hx hz1 hz2
      exact ⟨hxR, hKk0, lt_of_lt_of_le (hspec x c ζ hx hz1 hz2).1.2.2.1 hTm⟩
    have hPd := (hP.1 l m _ hpt).differentiableAt
      ((S_4_2_ray_frame_curve_v1.flowDom_open R K T).mem_nhds hpt)
    exact DifferentiableAt.comp (g := fun q : Point × Point × ℂ => P q.1 q.2.1 q.2.2 l m)
      (f := fun t : ℂ => ((X (w0, t), (F (X (w0, t))).mulVec (nullDir c (Z (w0, t))),
        (skyBranch F γ Tm r (X (w0, t)) c (Z (w0, t))).2.2) : Point × Point × ℂ)) t₀ hPd
      (hXl.differentiableAt.prodMk (hKd.prodMk hbt.snd.snd))
  set w : ℂ → Fin 6 → ℂ := fun t => (Q t).mulVec (Pi.single kk 1) with hwdef
  have hwd : HasDerivAt w (deriv w t₀) t₀ := by
    refine DifferentiableAt.hasDerivAt ?_
    rw [differentiableAt_pi]
    intro l
    simp only [hwdef, Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun m _ => (hQd l m).mul_const _
  -- differentiate `A(σ t) (Q t v) = v`
  have hf : HasDerivAt (fun t => (P (hitBase c w0) (canonDir F c w0) (σ t)).mulVec (w t₀) +
      ∑ m, (w t - w t₀) m • (P (hitBase c w0) (canonDir F c w0) (σ t)).mulVec (Pi.single m 1))
      (deriv σ t₀ • -trConn Λ g x (deriv (γ (hitBase c w0) (canonDir F c w0)) (σ t₀))
        ((P (hitBase c w0) (canonDir F c w0) (σ t₀)).mulVec (w t₀)) +
       ∑ m, ((w t₀ - w t₀) m • (deriv σ t₀ • -trConn Λ g x
          (deriv (γ (hitBase c w0) (canonDir F c w0)) (σ t₀))
          ((P (hitBase c w0) (canonDir F c w0) (σ t₀)).mulVec (Pi.single m 1))) +
        deriv w t₀ m • (P (hitBase c w0) (canonDir F c w0) (σ t₀)).mulVec (Pi.single m 1))) t₀ :=
    ((hA (w t₀)).scomp t₀ hσd).add (HasDerivAt.fun_sum fun m _ =>
      ((hasDerivAt_pi.1 (hwd.sub_const (w t₀))) m).smul ((hA (Pi.single m 1)).scomp t₀ hσd))
  have hfc : HasDerivAt (fun t => (P (hitBase c w0) (canonDir F c w0) (σ t)).mulVec (w t₀) +
      ∑ m, (w t - w t₀) m • (P (hitBase c w0) (canonDir F c w0) (σ t)).mulVec (Pi.single m 1))
      0 t₀ := by
    refine (hasDerivAt_const t₀ (Pi.single kk 1 : Fin 6 → ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [hkey] with t ht
    rw [S_4_2_ray_frame_curve_v1.sum_col, ← Matrix.mulVec_add]
    have hadd : w t₀ + (w t - w t₀) = w t := by abel
    rw [hadd]
    show (P (hitBase c w0) (canonDir F c w0) (σ t)).mulVec ((Q t).mulVec (Pi.single kk 1)) =
      Pi.single kk 1
    rw [Matrix.mulVec_mulVec, ht.1, Matrix.one_mulVec]
  have huniq := hfc.unique hf
  simp only [sub_self, Pi.zero_apply, zero_smul, zero_add] at huniq
  rw [S_4_2_ray_frame_curve_v1.sum_col] at huniq
  have hAw : (P (hitBase c w0) (canonDir F c w0) (σ t₀)).mulVec (w t₀) = Pi.single kk 1 := by
    show (P (hitBase c w0) (canonDir F c w0) (σ t₀)).mulVec ((Q t₀).mulVec (Pi.single kk 1)) =
      Pi.single kk 1
    rw [Matrix.mulVec_mulVec, hA0Q0, Matrix.one_mulVec]
  rw [hAw] at huniq
  have hQA : Q t₀ * P (hitBase c w0) (canonDir F c w0) (σ t₀) = 1 := mul_eq_one_comm.mp hA0Q0
  -- the velocity: `X = γ(y₀, k₀, σ)` near `t₀`
  have hγd : HasDerivAt (γ (hitBase c w0) (canonDir F c w0))
      (deriv (γ (hitBase c w0) (canonDir F c w0)) (σ t₀)) (σ t₀) := by
    refine DifferentiableAt.hasDerivAt ?_
    have hpt : ((hitBase c w0, canonDir F c w0, σ t₀) : Point × Point × ℂ) ∈ flowDom R K T :=
      ⟨hy0R, hk0K, hσT⟩
    have h1 := (hflow.1 _ hpt).differentiableAt
      ((S_4_2_ray_frame_curve_v1.flowDom_open R K T).mem_nhds hpt)
    exact DifferentiableAt.comp (g := fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
      (f := fun ρ : ℂ => ((hitBase c w0, canonDir F c w0, ρ) : Point × Point × ℂ)) (σ t₀) h1
      ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))
  have hXγ : HasDerivAt (fun t : ℂ => X (w0, t))
      (deriv σ t₀ • deriv (γ (hitBase c w0) (canonDir F c w0)) (σ t₀)) t₀ :=
    (hγd.scomp t₀ hσd).congr_of_eventuallyEq (hkey.mono fun t ht => ht.2.1.symm)
  have hdX := hXl.unique hXγ
  -- `Q' v = Q₀ trConn(x, X', v)`
  have hw' : deriv w t₀ = (Q t₀).mulVec
      (trConn Λ g x (fderiv ℂ X (w0, t₀) (0, 1)) (Pi.single kk 1)) := by
    rw [hdX, (hlin4 Λ g x (deriv (γ (hitBase c w0) (canonDir F c w0)) (σ t₀)) 0
      (Pi.single kk 1) (Pi.single kk 1) (deriv σ t₀)).2.2.2]
    have h2 : (P (hitBase c w0) (canonDir F c w0) (σ t₀)).mulVec (deriv w t₀) =
        deriv σ t₀ • trConn Λ g x (deriv (γ (hitBase c w0) (canonDir F c w0)) (σ t₀))
          (Pi.single kk 1) := by
      rw [smul_neg, eq_comm, neg_add_eq_zero] at huniq
      exact huniq.symm
    rw [← h2, Matrix.mulVec_mulVec, hQA, Matrix.one_mulVec]
  -- the frame along the line
  have hE : HasDerivAt (fun t => (tractorTransition F γ P Tm e φ (e.symm c) i w0).mulVec
      ((trFrameMat (F (hitBase c w0)))⁻¹.mulVec (w t)))
      ((tractorTransition F γ P Tm e φ (e.symm c) i w0).mulVec
        ((trFrameMat (F (hitBase c w0)))⁻¹.mulVec (deriv w t₀))) t₀ :=
    S_4_2_ray_frame_curve_v1.mulVec_hasDerivAt _ _ _ t₀
      (S_4_2_ray_frame_curve_v1.mulVec_hasDerivAt _ _ _ t₀ hwd)
  have hE' : HasDerivAt (fun t : ℂ =>
      skyFrameRep F γ P Tm r e φ (X (w0, t)) kk c (Z (w0, t)) i)
      ((tractorTransition F γ P Tm e φ (e.symm c) i w0).mulVec
        ((trFrameMat (F (hitBase c w0)))⁻¹.mulVec (deriv w t₀))) t₀ :=
    hE.congr_of_eventuallyEq (hkey.mono fun t ht => by
      show skyFrameRep F γ P Tm r e φ (X (w0, t)) kk c (Z (w0, t)) i =
        (tractorTransition F γ P Tm e φ (e.symm c) i w0).mulVec
          ((trFrameMat (F (hitBase c w0)))⁻¹.mulVec
            ((P (X (w0, t)) ((F (X (w0, t))).mulVec (nullDir c (Z (w0, t))))
              (skyBranch F γ Tm r (X (w0, t)) c (Z (w0, t))).2.2).mulVec (Pi.single kk 1)))
      simp only [skyFrameRep, tractorFrameVec, ht.2.2.2])
  have hQ0 : Q t₀ = P x ((F x).mulVec (nullDir c ζ)) (skyBranch F γ Tm r x c ζ).2.2 := by
    show P (X (w0, t₀)) ((F (X (w0, t₀))).mulVec (nullDir c (Z (w0, t₀))))
      (skyBranch F γ Tm r (X (w0, t₀)) c (Z (w0, t₀))).2.2 = _
    rw [hX0, hZ0]
  have hrep : ∀ l : Fin 6, skyFrameRep F γ P Tm r e φ x l c ζ i =
      (tractorTransition F γ P Tm e φ (e.symm c) i w0).mulVec
        ((trFrameMat (F (hitBase c w0)))⁻¹.mulVec
          ((P x ((F x).mulVec (nullDir c ζ)) (skyBranch F γ Tm r x c ζ).2.2).mulVec
            (Pi.single l 1))) := fun l => rfl
  convert hE' using 1
  rw [hw', hQ0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← S_4_2_ray_frame_curve_v1.sum_col]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hCLM, hrep, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

end ProjectiveTwistorEinsteinGerms.Cards
