module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_incidence_north
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holomorphic_scale_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_framed_connection_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualDoubleCovariantNaturality
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Solution for `T_7_1_ordinary_incidence_pullback`

Extracts the holomorphic physical-scale frame `(g, E, u, k)` on `ball 0 r` via
`T_7_1_holomorphic_scale_frame` and its framed Levi-Civita connection `(ω, α, β)` via
`T_7_1_framed_connection_curvature`, then proves the four incidence pullback identities
in both `ℙ¹` charts `a = false, true` at every `(x, ζ) ∈ ball 0 r × ℂ` and every atlas
chart `i` containing `ℓ x a ζ`:
1. `fderiv H p (alphaField g E a C p) = 0`;
2. `fderiv k p (alphaField g E a C p) = alphaLineAlpha (primedSpinConnDir g E x (alphaSpaceVec E a C p)) a ζ * k`;
3. `k² · τ(dH W) = alphaThetaForm g E a p W`;
4. `aK · k⁴ · det₃(dH W₀, dH W₁, dH W₂) = alphaThreeForm g E a p W₀ W₁ W₂`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open ActualMetricCovariantSlotCommutator ActualCoordinateCalculus DirectionalDerivatives
open scoped Topology BigOperators Matrix

/-! ### Part 1: Coordinate-free Fréchet calculus on `P = Point × ℂ` -/

private abbrev IP := Point × ℂ

private def ipDvec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (V : IP → IP) (F : IP → G) (p : IP) : G :=
  fderiv ℂ F p (V p)

private def ipLieBr (V W : IP → IP) (p : IP) : IP :=
  fderiv ℂ W p (V p) - fderiv ℂ V p (W p)

private def ipDet3 (v₀ v₁ v₂ : Fin 3 → ℂ) : ℂ :=
  (Matrix.of ![v₀, v₁, v₂]).det

private theorem ip_fin2_cases {Q : SpinIndex → Prop} (h0 : Q 0) (h1 : Q 1) : ∀ i : SpinIndex, Q i := by
  intro i; fin_cases i; exact h0; exact h1

private theorem ip_ite_spin_00 {α : Type*} (a b : α) : (if (0 : SpinIndex) = 0 then a else b) = a := by simp
private theorem ip_ite_spin_01 {α : Type*} (a b : α) : (if (0 : SpinIndex) = 1 then a else b) = b := by simp
private theorem ip_ite_spin_10 {α : Type*} (a b : α) : (if (1 : SpinIndex) = 0 then a else b) = b := by simp
private theorem ip_ite_spin_11 {α : Type*} (a b : α) : (if (1 : SpinIndex) = 1 then a else b) = a := by simp

private theorem ip_dvec_add {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {V : IP → IP} {F₁ F₂ : IP → G} {p : IP}
    (h₁ : DifferentiableAt ℂ F₁ p) (h₂ : DifferentiableAt ℂ F₂ p) :
    ipDvec V (fun q => F₁ q + F₂ q) p = ipDvec V F₁ p + ipDvec V F₂ p := by
  unfold ipDvec; rw [fderiv_fun_add h₁ h₂, add_apply]

private theorem ip_dvec_sub {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {V : IP → IP} {F₁ F₂ : IP → G} {p : IP}
    (h₁ : DifferentiableAt ℂ F₁ p) (h₂ : DifferentiableAt ℂ F₂ p) :
    ipDvec V (fun q => F₁ q - F₂ q) p = ipDvec V F₁ p - ipDvec V F₂ p := by
  unfold ipDvec; rw [fderiv_fun_sub h₁ h₂, sub_apply]

private theorem ip_dvec_neg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {V : IP → IP} {F : IP → G} {p : IP} :
    ipDvec V (fun q => -F q) p = -ipDvec V F p := by
  unfold ipDvec; rw [fderiv_fun_neg, neg_apply]

private theorem ip_dvec_const {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (V : IP → IP) (c : G) (p : IP) :
    ipDvec V (fun _ => c) p = 0 := by
  unfold ipDvec; rw [(hasFDerivAt_const c p).fderiv]; rfl

private theorem ip_dvec_mul {V : IP → IP} {f₁ f₂ : IP → ℂ} {p : IP}
    (h₁ : DifferentiableAt ℂ f₁ p) (h₂ : DifferentiableAt ℂ f₂ p) :
    ipDvec V (fun q => f₁ q * f₂ q) p = ipDvec V f₁ p * f₂ p + f₁ p * ipDvec V f₂ p := by
  unfold ipDvec; rw [fderiv_fun_mul h₁ h₂]; simp [mul_comm, add_comm]

private theorem ip_dvec_pow2 {V : IP → IP} {f : IP → ℂ} {p : IP}
    (hf : DifferentiableAt ℂ f p) :
    ipDvec V (fun q => f q ^ 2) p = 2 * f p * ipDvec V f p := by
  have heq : (fun q => f q ^ 2) = (fun q => f q * f q) := funext fun q => sq (f q)
  rw [heq, ip_dvec_mul hf hf]; ring

private theorem ip_dvec_pow4 {V : IP → IP} {f : IP → ℂ} {p : IP}
    (hf : DifferentiableAt ℂ f p) :
    ipDvec V (fun q => f q ^ 4) p = 4 * f p ^ 3 * ipDvec V f p := by
  have heq : (fun q => f q ^ 4) = (fun q => (f q ^ 2) * (f q ^ 2)) := funext fun q => by ring
  have hf2 : DifferentiableAt ℂ (fun q => f q ^ 2) p := hf.fun_pow 2
  rw [heq, ip_dvec_mul hf2 hf2, ip_dvec_pow2 hf]; ring

private theorem ip_dvec_congr_nhds {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {V : IP → IP} {F₁ F₂ : IP → G} {p : IP}
    (h : F₁ =ᶠ[𝓝 p] F₂) : ipDvec V F₁ p = ipDvec V F₂ p := by
  unfold ipDvec; rw [h.fderiv_eq (𝕜 := ℂ)]

private theorem ip_dvec_zero_of_nhds {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {V : IP → IP} {F : IP → G} {p : IP}
    (h : F =ᶠ[𝓝 p] 0) : ipDvec V F p = 0 := by
  rw [ip_dvec_congr_nhds h]; exact ip_dvec_const V 0 p

private theorem ip_dvec_proj {n : ℕ} {V : IP → IP} {H : IP → (Fin n → ℂ)} {p : IP}
    (hH : DifferentiableAt ℂ H p) (c : Fin n) :
    ipDvec V (fun q => H q c) p = ipDvec V H p c := by
  unfold ipDvec
  have hcomp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) c).hasFDerivAt.comp
    p hH.hasFDerivAt
  exact congrArg (fun L : IP →L[ℂ] ℂ => L (V p)) hcomp.fderiv

private theorem ip_dvec_zero_comp {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂]
    {L : IP → IP} {H : IP → G₁} {Φ : G₁ → G₂} {p : IP}
    (hH : DifferentiableAt ℂ H p) (hΦ : DifferentiableAt ℂ Φ (H p))
    (hLH : ipDvec L H p = 0) :
    ipDvec L (fun q => Φ (H q)) p = 0 := by
  unfold ipDvec at hLH
  change fderiv ℂ (Φ ∘ H) p (L p) = 0
  rw [(hΦ.hasFDerivAt.comp p hH.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hLH, map_zero]

private theorem ip_dvec_comm_eq_lieBr_scalar {V W : IP → IP} {f : IP → ℂ} {p : IP}
    (hf : AnalyticAt ℂ f p) (hV : DifferentiableAt ℂ V p) (hW : DifferentiableAt ℂ W p) :
    ipDvec V (ipDvec W f) p - ipDvec W (ipDvec V f) p = ipDvec (ipLieBr V W) f p := by
  have h1 : ipDvec V (ipDvec W f) p =
      fderiv ℂ f p (fderiv ℂ W p (V p)) + fderiv ℂ (fderiv ℂ f) p (V p) (W p) := by
    change fderiv ℂ (fun q => fderiv ℂ f q (W q)) p (V p) = _
    rw [fderiv_clm_apply hf.fderiv.differentiableAt hW]; simp
  have h2 : ipDvec W (ipDvec V f) p =
      fderiv ℂ f p (fderiv ℂ V p (W p)) + fderiv ℂ (fderiv ℂ f) p (W p) (V p) := by
    change fderiv ℂ (fun q => fderiv ℂ f q (V q)) p (W p) = _
    rw [fderiv_clm_apply hf.fderiv.differentiableAt hV]; simp
  have hsym : fderiv ℂ (fderiv ℂ f) p (V p) (W p) = fderiv ℂ (fderiv ℂ f) p (W p) (V p) := by
    have hcomm := DirectionalDerivatives.directional_commute hf (V p) (W p)
    change fderiv ℂ (DirectionalDerivatives.directional (W p) f) p (V p) =
      fderiv ℂ (DirectionalDerivatives.directional (V p) f) p (W p) at hcomm
    rw [DirectionalDerivatives.fderiv_directional hf,
      DirectionalDerivatives.fderiv_directional hf] at hcomm
    exact hcomm
  rw [h1, h2, hsym]; unfold ipDvec ipLieBr; rw [map_sub]; ring

private theorem ip_dvec_vec3_diffAt {V : IP → IP} {H : IP → (Fin 3 → ℂ)} {p : IP}
    (hH : ∀ c : Fin 3, AnalyticAt ℂ (fun q => H q c) p) (hV : DifferentiableAt ℂ V p) :
    DifferentiableAt ℂ (ipDvec V H) p := by
  have hH_nhds : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ H q := by
    have ha : ∀ᶠ q in 𝓝 p, ∀ c : Fin 3, AnalyticAt ℂ (fun q' => H q' c) q :=
      eventually_all.mpr fun c => (hH c).eventually_analyticAt
    exact ha.mono fun q hq => differentiableAt_pi.mpr fun c => (hq c).differentiableAt
  refine differentiableAt_pi.mpr fun c => ?_
  have heq : (fun q => ipDvec V H q c) =ᶠ[𝓝 p] (fun q => ipDvec V (fun q' => H q' c) q) :=
    hH_nhds.mono fun q hq => (ip_dvec_proj hq c).symm
  exact ((hH c).fderiv.differentiableAt.clm_apply hV).congr_of_eventuallyEq heq

private theorem ip_dvec_comm_eq_lieBr_vec3 {V W : IP → IP} {H : IP → (Fin 3 → ℂ)} {p : IP}
    (hH : ∀ c : Fin 3, AnalyticAt ℂ (fun q => H q c) p)
    (hV : DifferentiableAt ℂ V p) (hW : DifferentiableAt ℂ W p) :
    ipDvec V (ipDvec W H) p - ipDvec W (ipDvec V H) p = ipDvec (ipLieBr V W) H p := by
  have hH_nhds : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ H q := by
    have ha : ∀ᶠ q in 𝓝 p, ∀ c : Fin 3, AnalyticAt ℂ (fun q' => H q' c) q :=
      eventually_all.mpr fun c => (hH c).eventually_analyticAt
    exact ha.mono fun q hq => differentiableAt_pi.mpr fun c => (hq c).differentiableAt
  have hHp : DifferentiableAt ℂ H p := hH_nhds.self_of_nhds
  have hVW : DifferentiableAt ℂ (ipDvec W H) p := ip_dvec_vec3_diffAt hH hW
  have hWV : DifferentiableAt ℂ (ipDvec V H) p := ip_dvec_vec3_diffAt hH hV
  funext c
  rw [Pi.sub_apply, ← ip_dvec_proj hVW c, ← ip_dvec_proj hWV c, ← ip_dvec_proj hHp c]
  have heW : (fun q => ipDvec W H q c) =ᶠ[𝓝 p] (fun q => ipDvec W (fun q' => H q' c) q) :=
    hH_nhds.mono fun q hq => (ip_dvec_proj hq c).symm
  have heV : (fun q => ipDvec V H q c) =ᶠ[𝓝 p] (fun q => ipDvec V (fun q' => H q' c) q) :=
    hH_nhds.mono fun q hq => (ip_dvec_proj hq c).symm
  rw [ip_dvec_congr_nhds heW, ip_dvec_congr_nhds heV]
  exact ip_dvec_comm_eq_lieBr_scalar (hH c) hV hW

private theorem ip_dvec_of_ker_eq_lieBr {L V : IP → IP} {H : IP → (Fin 3 → ℂ)} {p : IP}
    (hH : ∀ c : Fin 3, AnalyticAt ℂ (fun q => H q c) p)
    (hL : DifferentiableAt ℂ L p) (hV : DifferentiableAt ℂ V p)
    (hker : ipDvec L H =ᶠ[𝓝 p] 0) :
    ipDvec L (ipDvec V H) p = ipDvec (ipLieBr L V) H p := by
  have hcomm := ip_dvec_comm_eq_lieBr_vec3 hH hL hV
  have h0 : ipDvec V (ipDvec L H) p = 0 := ip_dvec_zero_of_nhds hker
  rw [h0, sub_zero] at hcomm
  exact hcomm

private theorem ip_pullback_oneform_lie {L V : IP → IP} {H : IP → (Fin 3 → ℂ)}
    {τ₀ : (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {p : IP}
    (hH : ∀ c : Fin 3, AnalyticAt ℂ (fun q => H q c) p)
    (hτ : DifferentiableAt ℂ τ₀ (H p))
    (hL : DifferentiableAt ℂ L p) (hV : DifferentiableAt ℂ V p)
    (hker : ipDvec L H =ᶠ[𝓝 p] 0) :
    ipDvec L (fun q => τ₀ (H q) (ipDvec V H q)) p = τ₀ (H p) (ipDvec (ipLieBr L V) H p) := by
  have hHp : DifferentiableAt ℂ H p := differentiableAt_pi.mpr fun c => (hH c).differentiableAt
  have hc : DifferentiableAt ℂ (fun q => τ₀ (H q)) p := hτ.comp p hHp
  have hu : DifferentiableAt ℂ (ipDvec V H) p := ip_dvec_vec3_diffAt hH hV
  have hcomp_zero : fderiv ℂ (fun q => τ₀ (H q)) p (L p) = 0 :=
    ip_dvec_zero_comp hHp hτ hker.self_of_nhds
  change fderiv ℂ (fun q => τ₀ (H q) (ipDvec V H q)) p (L p) = _
  rw [fderiv_clm_apply hc hu]
  simp only [add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, hcomp_zero, zero_apply, add_zero]
  exact congrArg (τ₀ (H p)) (ip_dvec_of_ker_eq_lieBr hH hL hV hker)

private theorem ip_differentiableAt_det3 {M₀ M₁ M₂ : IP → (Fin 3 → ℂ)} {p : IP}
    (h₀ : DifferentiableAt ℂ M₀ p) (h₁ : DifferentiableAt ℂ M₁ p)
    (h₂ : DifferentiableAt ℂ M₂ p) :
    DifferentiableAt ℂ (fun q => ipDet3 (M₀ q) (M₁ q) (M₂ q)) p := by
  have hc0 : ∀ i : Fin 3, DifferentiableAt ℂ (fun q => M₀ q i) p :=
    fun i => (differentiableAt_pi.mp h₀) i
  have hc1 : ∀ i : Fin 3, DifferentiableAt ℂ (fun q => M₁ q i) p :=
    fun i => (differentiableAt_pi.mp h₁) i
  have hc2 : ∀ i : Fin 3, DifferentiableAt ℂ (fun q => M₂ q i) p :=
    fun i => (differentiableAt_pi.mp h₂) i
  have t : ∀ a b c : Fin 3, DifferentiableAt ℂ (fun q => M₀ q a * M₁ q b * M₂ q c) p :=
    fun a b c => ((hc0 a).fun_mul (hc1 b)).fun_mul (hc2 c)
  simp only [ipDet3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  exact (((((t 0 1 2).fun_sub (t 0 2 1)).fun_sub (t 1 0 2)).fun_add (t 1 2 0)).fun_add
    (t 2 0 1)).fun_sub (t 2 1 0)

private theorem ip_dvec_det3 {V : IP → IP} {M₀ M₁ M₂ : IP → (Fin 3 → ℂ)} {p : IP}
    (h₀ : DifferentiableAt ℂ M₀ p) (h₁ : DifferentiableAt ℂ M₁ p)
    (h₂ : DifferentiableAt ℂ M₂ p) :
    ipDvec V (fun q => ipDet3 (M₀ q) (M₁ q) (M₂ q)) p =
      ipDet3 (ipDvec V M₀ p) (M₁ p) (M₂ p) +
      ipDet3 (M₀ p) (ipDvec V M₁ p) (M₂ p) +
      ipDet3 (M₀ p) (M₁ p) (ipDvec V M₂ p) := by
  have hc0 : ∀ i : Fin 3, DifferentiableAt ℂ (fun q => M₀ q i) p :=
    fun i => (differentiableAt_pi.mp h₀) i
  have hc1 : ∀ i : Fin 3, DifferentiableAt ℂ (fun q => M₁ q i) p :=
    fun i => (differentiableAt_pi.mp h₁) i
  have hc2 : ∀ i : Fin 3, DifferentiableAt ℂ (fun q => M₂ q i) p :=
    fun i => (differentiableAt_pi.mp h₂) i
  have htriple : ∀ (a b c : Fin 3),
      ipDvec V (fun q => M₀ q a * M₁ q b * M₂ q c) p =
        ipDvec V M₀ p a * M₁ p b * M₂ p c +
        M₀ p a * ipDvec V M₁ p b * M₂ p c +
        M₀ p a * M₁ p b * ipDvec V M₂ p c := by
    intro a b c
    rw [ip_dvec_mul ((hc0 a).fun_mul (hc1 b)) (hc2 c), ip_dvec_mul (hc0 a) (hc1 b),
      ip_dvec_proj h₀ a, ip_dvec_proj h₁ b, ip_dvec_proj h₂ c]
    ring
  have hdet_eq : (fun q => ipDet3 (M₀ q) (M₁ q) (M₂ q)) = fun q =>
      ((M₀ q 0 * M₁ q 1 * M₂ q 2 - M₀ q 0 * M₁ q 2 * M₂ q 1) -
        (M₀ q 1 * M₁ q 0 * M₂ q 2 - M₀ q 1 * M₁ q 2 * M₂ q 0)) +
      (M₀ q 2 * M₁ q 0 * M₂ q 1 - M₀ q 2 * M₁ q 1 * M₂ q 0) := by
    funext q
    simp only [ipDet3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hdet_eq]
  have hd_t : ∀ a b c : Fin 3, DifferentiableAt ℂ (fun q => M₀ q a * M₁ q b * M₂ q c) p :=
    fun a b c => ((hc0 a).fun_mul (hc1 b)).fun_mul (hc2 c)
  rw [ip_dvec_add (((hd_t 0 1 2).fun_sub (hd_t 0 2 1)).fun_sub ((hd_t 1 0 2).fun_sub (hd_t 1 2 0)))
        ((hd_t 2 0 1).fun_sub (hd_t 2 1 0)),
      ip_dvec_sub ((hd_t 0 1 2).fun_sub (hd_t 0 2 1)) ((hd_t 1 0 2).fun_sub (hd_t 1 2 0)),
      ip_dvec_sub (hd_t 0 1 2) (hd_t 0 2 1),
      ip_dvec_sub (hd_t 1 0 2) (hd_t 1 2 0),
      ip_dvec_sub (hd_t 2 0 1) (hd_t 2 1 0),
      htriple 0 1 2, htriple 0 2 1, htriple 1 0 2, htriple 1 2 0, htriple 2 0 1, htriple 2 1 0]
  simp only [ipDet3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem ip_det3_neg_first (v₀ v₁ v₂ : Fin 3 → ℂ) :
    ipDet3 (-v₀) v₁ v₂ = -ipDet3 v₀ v₁ v₂ := by
  simp only [ipDet3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.neg_apply]
  ring

private theorem ip_det3_smul_first (s : ℂ) (v₀ v₁ v₂ : Fin 3 → ℂ) :
    ipDet3 (s • v₀) v₁ v₂ = s * ipDet3 v₀ v₁ v₂ := by
  simp only [ipDet3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem ip_det3_shear_general (s : ℂ) (v₀ v₁ v₂ : Fin 3 → ℂ) (t₁ t₂ : ℂ) :
    ipDet3 (s • v₀) (v₁ + t₁ • v₀) (v₂ + t₂ • v₀) = ipDet3 (s • v₀) v₁ v₂ := by
  simp only [ipDet3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

private theorem ip_det3_lin_zero_extract {v₀ v₁ v₂ : Fin 3 → ℂ} {c₀ c₁ c₂ : ℂ}
    (hden : ipDet3 v₀ v₁ v₂ ≠ 0)
    (hsum : c₀ • v₀ + c₁ • v₁ + c₂ • v₂ = 0) : c₁ = 0 ∧ c₂ = 0 := by
  have h1 : c₁ * ipDet3 v₀ v₁ v₂ = ipDet3 v₀ (c₀ • v₀ + c₁ • v₁ + c₂ • v₂) v₂ := by
    simp only [ipDet3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : c₂ * ipDet3 v₀ v₁ v₂ = ipDet3 v₀ v₁ (c₀ • v₀ + c₁ • v₁ + c₂ • v₂) := by
    simp only [ipDet3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum] at h1 h2
  have hz1 : ipDet3 v₀ 0 v₂ = 0 := by
    simp only [ipDet3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
    ring
  have hz2 : ipDet3 v₀ v₁ 0 = 0 := by
    simp only [ipDet3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
    ring
  rw [hz1] at h1; rw [hz2] at h2
  exact ⟨(mul_eq_zero.mp h1).resolve_right hden, (mul_eq_zero.mp h2).resolve_right hden⟩

private theorem ip_det3_trace_rows (v₀ v₁ v₂ : Fin 3 → ℂ)
    (r00 r01 r02 a00 a10 s1 a01 a11 s2 : ℂ) :
    ipDet3 (r00 • v₀ + r01 • v₁ + r02 • v₂) v₁ v₂ +
    ipDet3 v₀ (a00 • v₁ + a10 • v₂ + s1 • v₀) v₂ +
    ipDet3 v₀ v₁ (a01 • v₁ + a11 • v₂ + s2 • v₀) =
      (r00 + a00 + a11) * ipDet3 v₀ v₁ v₂ := by
  simp only [ipDet3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

private theorem ip_lieBr_add_left {V₁ V₂ W : IP → IP} {p : IP}
    (h₁ : DifferentiableAt ℂ V₁ p) (h₂ : DifferentiableAt ℂ V₂ p) :
    ipLieBr (fun q => V₁ q + V₂ q) W p = ipLieBr V₁ W p + ipLieBr V₂ W p := by
  unfold ipLieBr; rw [fderiv_fun_add h₁ h₂, add_apply, map_add]; abel

private theorem ip_lieBr_add_right {V W₁ W₂ : IP → IP} {p : IP}
    (h₁ : DifferentiableAt ℂ W₁ p) (h₂ : DifferentiableAt ℂ W₂ p) :
    ipLieBr V (fun q => W₁ q + W₂ q) p = ipLieBr V W₁ p + ipLieBr V W₂ p := by
  unfold ipLieBr; rw [fderiv_fun_add h₁ h₂, add_apply, map_add]; abel

private theorem ip_lieBr_sub_left {V₁ V₂ W : IP → IP} {p : IP}
    (h₁ : DifferentiableAt ℂ V₁ p) (h₂ : DifferentiableAt ℂ V₂ p) :
    ipLieBr (fun q => V₁ q - V₂ q) W p = ipLieBr V₁ W p - ipLieBr V₂ W p := by
  unfold ipLieBr; rw [fderiv_fun_sub h₁ h₂, sub_apply, map_sub]; abel

private theorem ip_lieBr_sub_right {V W₁ W₂ : IP → IP} {p : IP}
    (h₁ : DifferentiableAt ℂ W₁ p) (h₂ : DifferentiableAt ℂ W₂ p) :
    ipLieBr V (fun q => W₁ q - W₂ q) p = ipLieBr V W₁ p - ipLieBr V W₂ p := by
  unfold ipLieBr; rw [fderiv_fun_sub h₁ h₂, sub_apply, map_sub]; abel

private theorem ip_lieBr_smul_left {f : IP → ℂ} {V W : IP → IP} {p : IP}
    (hf : DifferentiableAt ℂ f p) (hV : DifferentiableAt ℂ V p) :
    ipLieBr (fun q => f q • V q) W p = f p • ipLieBr V W p - ipDvec W f p • V p := by
  unfold ipLieBr ipDvec; rw [fderiv_fun_smul hf hV]
  simp only [map_smul, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_sub]; abel

private theorem ip_lieBr_smul_right {V W : IP → IP} {g : IP → ℂ} {p : IP}
    (hg : DifferentiableAt ℂ g p) (hW : DifferentiableAt ℂ W p) :
    ipLieBr V (fun q => g q • W q) p = g p • ipLieBr V W p + ipDvec V g p • W p := by
  unfold ipLieBr ipDvec; rw [fderiv_fun_smul hg hW]
  simp only [map_smul, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_sub]; abel

private theorem ip_lieBr_self (V : IP → IP) (p : IP) : ipLieBr V V p = 0 := sub_self _

/-! ### Part 2: Primed spin-connection algebra & `D_7_alpha_fields` alignment -/

private def ipGB (M : SpinConnectionAlgebra.SpinMatrix) (ζ : ℂ) : ℂ :=
  M 0 1 - 2 * ζ * M 0 0 - ζ ^ 2 * M 1 0

private def ipLB (M : SpinConnectionAlgebra.SpinMatrix) (ζ : ℂ) : ℂ :=
  -(M 0 0 + ζ * M 1 0)

private theorem ip_traceFree_11 {M : SpinConnectionAlgebra.SpinMatrix}
    (h : SpinConnectionAlgebra.TraceFree M) : M 1 1 = -M 0 0 := by
  unfold SpinConnectionAlgebra.TraceFree at h
  rw [Fin.sum_univ_two] at h
  linear_combination h

private theorem ip_lincomb4_eq {W : Type*} [AddCommGroup W] [Module ℂ W] (v : Index → W)
    {a00 a01 a10 a11 b00 b01 b10 b11 : ℂ}
    (h00 : a00 = b00) (h01 : a01 = b01) (h10 : a10 = b10) (h11 : a11 = b11) :
    a00 • v (0, 0) + a01 • v (0, 1) + a10 • v (1, 0) + a11 • v (1, 1) =
    b00 • v (0, 0) + b01 • v (0, 1) + b10 • v (1, 0) + b11 • v (1, 1) := by
  rw [h00, h01, h10, h11]

private theorem ip_omega_action_X {W : Type*} [AddCommGroup W] [Module ℂ W]
    (v : Index → W) {ω_mat : Matrix Index Index ℂ}
    {α_mat β_mat : SpinConnectionAlgebra.SpinMatrix}
    (hβ : SpinConnectionAlgebra.TraceFree β_mat)
    (hsum : ω_mat = SpinConnectionAlgebra.tensorSum α_mat β_mat)
    (B : SpinIndex) (ζ : ℂ) :
    let xv : SpinIndex → W := fun D => ζ • v (D, 0) - v (D, 1)
    (∑ c : Index, (ζ * ω_mat c (B, 0) - ω_mat c (B, 1)) • v c) =
      (∑ D : SpinIndex, α_mat D B • xv D) + ipLB β_mat ζ • xv B - ipGB β_mat ζ • v (B, 0) := by
  have hβ11 : β_mat 1 1 = -β_mat 0 0 := ip_traceFree_11 hβ
  revert B
  apply ip_fin2_cases
  · intro xv
    have hL : (∑ c : Index, (ζ * ω_mat c (0, 0) - ω_mat c (0, 1)) • v c) =
        (ζ * ω_mat (0, 0) (0, 0) - ω_mat (0, 0) (0, 1)) • v (0, 0) +
        (ζ * ω_mat (0, 1) (0, 0) - ω_mat (0, 1) (0, 1)) • v (0, 1) +
        (ζ * ω_mat (1, 0) (0, 0) - ω_mat (1, 0) (0, 1)) • v (1, 0) +
        (ζ * ω_mat (1, 1) (0, 0) - ω_mat (1, 1) (0, 1)) • v (1, 1) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; abel
    have hR : (∑ D : SpinIndex, α_mat D 0 • xv D) + ipLB β_mat ζ • xv 0 - ipGB β_mat ζ • v (0, 0) =
        (α_mat 0 0 * ζ + ipLB β_mat ζ * ζ - ipGB β_mat ζ) • v (0, 0) +
        (-(α_mat 0 0 + ipLB β_mat ζ)) • v (0, 1) +
        (α_mat 1 0 * ζ) • v (1, 0) +
        (-α_mat 1 0) • v (1, 1) := by
      rw [Fin.sum_univ_two]
      simp only [xv, smul_sub, smul_smul, sub_smul, add_smul, neg_smul]; abel
    rw [hL, hR]
    apply ip_lincomb4_eq v <;>
      (rw [hsum]; norm_num [SpinConnectionAlgebra.tensorSum, ipLB, ipGB, hβ11]; try ring)
  · intro xv
    have hL : (∑ c : Index, (ζ * ω_mat c (1, 0) - ω_mat c (1, 1)) • v c) =
        (ζ * ω_mat (0, 0) (1, 0) - ω_mat (0, 0) (1, 1)) • v (0, 0) +
        (ζ * ω_mat (0, 1) (1, 0) - ω_mat (0, 1) (1, 1)) • v (0, 1) +
        (ζ * ω_mat (1, 0) (1, 0) - ω_mat (1, 0) (1, 1)) • v (1, 0) +
        (ζ * ω_mat (1, 1) (1, 0) - ω_mat (1, 1) (1, 1)) • v (1, 1) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; abel
    have hR : (∑ D : SpinIndex, α_mat D 1 • xv D) + ipLB β_mat ζ • xv 1 - ipGB β_mat ζ • v (1, 0) =
        (α_mat 0 1 * ζ) • v (0, 0) +
        (-α_mat 0 1) • v (0, 1) +
        (α_mat 1 1 * ζ + ipLB β_mat ζ * ζ - ipGB β_mat ζ) • v (1, 0) +
        (-(α_mat 1 1 + ipLB β_mat ζ)) • v (1, 1) := by
      rw [Fin.sum_univ_two]
      simp only [xv, smul_sub, smul_smul, sub_smul, add_smul, neg_smul]; abel
    rw [hL, hR]
    apply ip_lincomb4_eq v <;>
      (rw [hsum]; norm_num [SpinConnectionAlgebra.tensorSum, ipLB, ipGB, hβ11]; try ring)

private theorem ip_omega_action_Ef0 {W : Type*} [AddCommGroup W] [Module ℂ W]
    (v : Index → W) {ω_mat : Matrix Index Index ℂ}
    {α_mat β_mat : SpinConnectionAlgebra.SpinMatrix}
    (hsum : ω_mat = SpinConnectionAlgebra.tensorSum α_mat β_mat)
    (B : SpinIndex) (ζ : ℂ) :
    let xv : SpinIndex → W := fun D => ζ • v (D, 0) - v (D, 1)
    (∑ c : Index, ω_mat c (B, 0) • v c) =
      (∑ D : SpinIndex, α_mat D B • v (D, 0)) - ipLB β_mat ζ • v (B, 0) - β_mat 1 0 • xv B := by
  revert B
  apply ip_fin2_cases
  · intro xv
    have hL : (∑ c : Index, ω_mat c (0, 0) • v c) =
        ω_mat (0, 0) (0, 0) • v (0, 0) + ω_mat (0, 1) (0, 0) • v (0, 1) +
        ω_mat (1, 0) (0, 0) • v (1, 0) + ω_mat (1, 1) (0, 0) • v (1, 1) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; abel
    have hR : (∑ D : SpinIndex, α_mat D 0 • v (D, 0)) - ipLB β_mat ζ • v (0, 0) - β_mat 1 0 • xv 0 =
        (α_mat 0 0 - ipLB β_mat ζ - β_mat 1 0 * ζ) • v (0, 0) +
        (β_mat 1 0) • v (0, 1) +
        (α_mat 1 0) • v (1, 0) +
        (0 : ℂ) • v (1, 1) := by
      rw [Fin.sum_univ_two]
      simp only [xv, smul_sub, smul_smul, sub_smul, zero_smul]; abel
    rw [hL, hR]
    apply ip_lincomb4_eq v <;>
      (rw [hsum]; norm_num [SpinConnectionAlgebra.tensorSum, ipLB]; try ring)
  · intro xv
    have hL : (∑ c : Index, ω_mat c (1, 0) • v c) =
        ω_mat (0, 0) (1, 0) • v (0, 0) + ω_mat (0, 1) (1, 0) • v (0, 1) +
        ω_mat (1, 0) (1, 0) • v (1, 0) + ω_mat (1, 1) (1, 0) • v (1, 1) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; abel
    have hR : (∑ D : SpinIndex, α_mat D 1 • v (D, 0)) - ipLB β_mat ζ • v (1, 0) - β_mat 1 0 • xv 1 =
        (α_mat 0 1) • v (0, 0) +
        (0 : ℂ) • v (0, 1) +
        (α_mat 1 1 - ipLB β_mat ζ - β_mat 1 0 * ζ) • v (1, 0) +
        (β_mat 1 0) • v (1, 1) := by
      rw [Fin.sum_univ_two]
      simp only [xv, smul_sub, smul_smul, sub_smul, zero_smul]; abel
    rw [hL, hR]
    apply ip_lincomb4_eq v <;>
      (rw [hsum]; norm_num [SpinConnectionAlgebra.tensorSum, ipLB]; try ring)

private theorem ip_primedSpinConnDir_smul (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (c : ℂ) (v : Point) :
    primedSpinConnDir g E x (c • v) = c • primedSpinConnDir g E x v := by
  unfold primedSpinConnDir
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro m _
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul]

private theorem ip_primedSpinConnDir_add (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x v₁ v₂ : Point) :
    primedSpinConnDir g E x (v₁ + v₂) =
      primedSpinConnDir g E x v₁ + primedSpinConnDir g E x v₂ := by
  unfold primedSpinConnDir
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro m _
  simp only [Pi.add_apply, add_smul]

private theorem ip_primedSpinConnDir_sub (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x v₁ v₂ : Point) :
    primedSpinConnDir g E x (v₁ - v₂) =
      primedSpinConnDir g E x v₁ - primedSpinConnDir g E x v₂ := by
  unfold primedSpinConnDir
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro m _
  simp only [Pi.sub_apply, sub_smul]

private theorem ip_primedSpinConnDir_sum {ι' : Type*} (s : Finset ι')
    (g : MetricField) (E : Point → Matrix Index Index ℂ) (x : Point) (v : ι' → Point) :
    primedSpinConnDir g E x (∑ k ∈ s, v k) = ∑ k ∈ s, primedSpinConnDir g E x (v k) := by
  unfold primedSpinConnDir
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro m _
  rw [Finset.sum_apply, Finset.sum_smul]

private theorem ip_primedSpinConnDir_frame (g : MetricField) (E : Point → Matrix Index Index ℂ)
    (x : Point) (a : Index) :
    primedSpinConnDir g E x (fun m => E x m a) =
      SpinConnectionAlgebra.beta ((E x)⁻¹ * Matrix.of (fun m b =>
        (∑ p : Index, E x p a * coordPartial p (fun y => E y m b) x) +
          ∑ p : Index, ∑ q : Index,
            E x p a * connection g (ordinaryMetricInverse g) x p q m * E x q b)) := by
  have hsum : (∑ p : Index, E x p a • frameConnMatrix g E x p) =
      (E x)⁻¹ * Matrix.of (fun m b =>
        (∑ p : Index, E x p a * coordPartial p (fun y => E y m b) x) +
          ∑ p : Index, ∑ q : Index,
            E x p a * connection g (ordinaryMetricInverse g) x p q m * E x q b) := by
    have h1 : (∑ p : Index, E x p a • frameConnMatrix g E x p) =
        (E x)⁻¹ * ∑ p : Index, E x p a • (ActualMatrixGaugeCurvature.matrixPartial p E x +
          coordConnMatrix g x p * E x) := by
      rw [Matrix.mul_sum]
      apply Finset.sum_congr rfl; intro p _
      unfold frameConnMatrix
      rw [Matrix.mul_smul]
    rw [h1]; congr 1
    ext m b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      ActualMatrixGaugeCurvature.matrixPartial, coordConnMatrix, Matrix.of_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _; ring
  rw [← hsum]
  ext p' q'
  simp only [primedSpinConnDir, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  unfold primedSpinConn SpinConnectionAlgebra.beta
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  conv_lhs =>
    arg 2; ext c
    rw [mul_left_comm, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem ip_alphaSpinQuad_eq_gB (M : SpinConnectionAlgebra.SpinMatrix)
    (hTr : SpinConnectionAlgebra.TraceFree M) (ζ : ℂ) :
    alphaSpinQuad M false ζ = ipGB M ζ := by
  have h11 : M 1 1 = -M 0 0 := ip_traceFree_11 hTr
  simp only [alphaSpinQuad, alphaPiLow, alphaPiUp, epsilonUpper, epsilonLower, ipGB,
    Fin.sum_univ_two, Bool.false_eq_true, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, h11]
  ring

private theorem ip_alphaLineAlpha_eq_lB (M : SpinConnectionAlgebra.SpinMatrix)
    (hTr : SpinConnectionAlgebra.TraceFree M) (ζ : ℂ) :
    alphaLineAlpha M false ζ = ipLB M ζ := by
  have h11 : M 1 1 = -M 0 0 := ip_traceFree_11 hTr
  simp only [alphaLineAlpha, ipLB, Bool.false_eq_true, ↓reduceIte, h11]; ring

private theorem ip_alphaSpinQuad_smul (c : ℂ) (M : SpinConnectionAlgebra.SpinMatrix)
    (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (c • M) a ζ = c * alphaSpinQuad M a ζ := by
  unfold alphaSpinQuad
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro A' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro B' _
  simp only [Matrix.smul_apply, smul_eq_mul]; ring

private theorem ip_alphaSpinQuad_add (M₁ M₂ : SpinConnectionAlgebra.SpinMatrix)
    (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (M₁ + M₂) a ζ = alphaSpinQuad M₁ a ζ + alphaSpinQuad M₂ a ζ := by
  unfold alphaSpinQuad
  simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private theorem ip_alphaSpinQuad_sub (M₁ M₂ : SpinConnectionAlgebra.SpinMatrix)
    (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (M₁ - M₂) a ζ = alphaSpinQuad M₁ a ζ - alphaSpinQuad M₂ a ζ := by
  unfold alphaSpinQuad
  simp only [Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

private theorem ip_alphaSpinQuad_sum {ι' : Type*} (s : Finset ι')
    (M : ι' → SpinConnectionAlgebra.SpinMatrix) (a : Bool) (ζ : ℂ) :
    alphaSpinQuad (∑ k ∈ s, M k) a ζ = ∑ k ∈ s, alphaSpinQuad (M k) a ζ := by
  unfold alphaSpinQuad
  simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => arg 2; ext A'; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private theorem ip_alphaLineAlpha_smul (c : ℂ) (M : SpinConnectionAlgebra.SpinMatrix)
    (a : Bool) (ζ : ℂ) :
    alphaLineAlpha (c • M) a ζ = c * alphaLineAlpha M a ζ := by
  cases a <;> simp only [alphaLineAlpha, Bool.false_eq_true, ↓reduceIte, Matrix.smul_apply,
    smul_eq_mul] <;> ring

private theorem ip_alphaLineAlpha_sub (M₁ M₂ : SpinConnectionAlgebra.SpinMatrix)
    (a : Bool) (ζ : ℂ) :
    alphaLineAlpha (M₁ - M₂) a ζ = alphaLineAlpha M₁ a ζ - alphaLineAlpha M₂ a ζ := by
  cases a <;> simp only [alphaLineAlpha, Bool.false_eq_true, ↓reduceIte, Matrix.sub_apply] <;> ring

private theorem ip_alphaSpaceVec_false_eq (E : Point → Matrix Index Index ℂ)
    (C : SpinIndex) (p : IP) :
    alphaSpaceVec E false C p = -(p.2 • (fun m => E p.1 m (C, 0)) - (fun m => E p.1 m (C, 1))) := by
  funext m
  unfold alphaSpaceVec
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower, Bool.false_eq_true, ↓reduceIte,
    Fin.isValue, zero_ne_one, one_ne_zero, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  match C with
  | 0 => simp only [↓reduceIte, one_ne_zero, mul_zero, add_zero]; ring
  | 1 => simp only [↓reduceIte, zero_ne_one, mul_zero, zero_add]; ring

private theorem ip_alphaSpaceVec_true_eq_smul (E : Point → Matrix Index Index ℂ)
    (C : SpinIndex) (x : Point) (ξ : ℂ) (hξ : ξ ≠ 0) :
    alphaSpaceVec E true C (x, ξ) = ξ • alphaSpaceVec E false C (x, ξ⁻¹) := by
  funext m
  unfold alphaSpaceVec
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    alphaPiUp, alphaPiLow, epsilonUpper, epsilonLower, Bool.false_eq_true, ↓reduceIte,
    Fin.isValue, zero_ne_one, one_ne_zero, Pi.smul_apply, smul_eq_mul]
  match C with
  | 0 => simp only [↓reduceIte, one_ne_zero, mul_zero, add_zero]; field_simp [hξ]
  | 1 => simp only [↓reduceIte, zero_ne_one, mul_zero, zero_add]; field_simp [hξ]

private theorem ip_alphaSpinQuad_true_eq (M : SpinConnectionAlgebra.SpinMatrix)
    (ξ : ℂ) (hξ : ξ ≠ 0) :
    alphaSpinQuad M true ξ = ξ ^ 2 * alphaSpinQuad M false ξ⁻¹ := by
  simp only [alphaSpinQuad, alphaPiLow, alphaPiUp, epsilonUpper, epsilonLower,
    Fin.sum_univ_two, Bool.false_eq_true, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero]
  field_simp [hξ]

private theorem ip_alphaLineAlpha_true_swap (M : SpinConnectionAlgebra.SpinMatrix)
    (hTr : SpinConnectionAlgebra.TraceFree M) (ξ : ℂ) (hξ : ξ ≠ 0) :
    -ξ ^ 2 * alphaSpinQuad M false ξ⁻¹ + ξ * alphaLineAlpha M false ξ⁻¹ =
      alphaLineAlpha (ξ • M) true ξ := by
  have h11 : M 1 1 = -M 0 0 := ip_traceFree_11 hTr
  simp only [alphaSpinQuad, alphaLineAlpha, alphaPiLow, alphaPiUp, epsilonUpper, epsilonLower,
    Fin.sum_univ_two, Bool.false_eq_true, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
    Matrix.smul_apply, smul_eq_mul, h11]
  field_simp [hξ]; ring

/-! ### Part 3: Chart neighborhood at a given chart `i` & atlas helpers -/

private theorem ip_atlasSame_inChart_and_coord {ι : Type} {U : ι → Set (Fin 3 → ℂ)}
    {O : ι → ι → Set (Fin 3 → ℂ)} {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hAtlas : IsHoloAtlas 3 U O φ) {p₁ p₂ : ι × (Fin 3 → ℂ)} {i : ι}
    (hsame : AtlasSame O φ p₁ p₂) (hin : AtlasInChart O p₁ i) :
    AtlasInChart O p₂ i ∧ atlasCoord φ p₁ i = atlasCoord φ p₂ i := by
  rcases hsame with ⟨h12, hφ12⟩
  have h21 : p₂.2 ∈ O p₂.1 p₁.1 := by rw [← hφ12]; exact hAtlas.2.2.2.2.1 p₁.1 p₂.1 h12
  have hback : φ p₂.1 p₁.1 p₂.2 = p₁.2 := by rw [← hφ12]; exact hAtlas.2.2.2.2.2.1 p₁.1 p₂.1 _ h12
  have hcoc := hAtlas.2.2.2.2.2.2.1 p₂.1 p₁.1 i p₂.2 h21 (by rwa [hback])
  refine ⟨hcoc.1, ?_⟩
  have h2 := hcoc.2
  rw [hback] at h2
  exact h2

private theorem ip_open_chart_nbhd_at (hOsgood : T_holo_osgood)
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {r₀ : ℝ} (hAtlas : IsHoloAtlas 3 U O φ) (a : Bool)
    (hHol : IsAtlasHolOn O φ (ball (0 : Point) r₀ ×ˢ Set.univ) (fun q : IP => ℓ q.1 a q.2))
    {x₀ : Point} (hx₀ : x₀ ∈ ball (0 : Point) r₀) (ζ₀ : ℂ) {i : ι}
    (hi₀ : AtlasInChart O (ℓ x₀ a ζ₀) i) :
    ∃ W₀ : Set IP,
      IsOpen W₀ ∧ (x₀, ζ₀) ∈ W₀ ∧ W₀ ⊆ ball (0 : Point) r₀ ×ˢ Set.univ ∧
      (∀ q ∈ W₀, AtlasInChart O (ℓ q.1 a q.2) i ∧ atlasCoord φ (ℓ q.1 a q.2) i ∈ U i) ∧
      (∀ c : Fin 3, AnalyticOnNhd ℂ (fun q : IP => atlasCoord φ (ℓ q.1 a q.2) i c) W₀) := by
  obtain ⟨j, hj_in, hj_diff⟩ := hHol (x₀, ζ₀) ⟨hx₀, Set.mem_univ _⟩
  have hmem_ji : atlasCoord φ (ℓ x₀ a ζ₀) j ∈ O j i := by
    have hj0 := hj_in.self_of_nhds
    have hji := hAtlas.2.2.2.2.1 (ℓ x₀ a ζ₀).1 j hj0
    have hback := hAtlas.2.2.2.2.2.1 (ℓ x₀ a ζ₀).1 j _ hj0
    exact (hAtlas.2.2.2.2.2.2.1 j (ℓ x₀ a ζ₀).1 i _ hji (by rwa [hback])).1
  have hcont_j : ContinuousAt (fun q : IP => atlasCoord φ (ℓ q.1 a q.2) j) (x₀, ζ₀) :=
    hj_diff.continuousAt
  have hpre_Oji : ∀ᶠ q in 𝓝 (x₀, ζ₀), atlasCoord φ (ℓ q.1 a q.2) j ∈ O j i :=
    hcont_j.preimage_mem_nhds ((hAtlas.2.1 j i).1.mem_nhds hmem_ji)
  have hi_ev : ∀ᶠ q in 𝓝 (x₀, ζ₀), AtlasInChart O (ℓ q.1 a q.2) i := by
    filter_upwards [hj_in, hpre_Oji] with q hqj hqji
    exact (hAtlas.2.2.2.2.2.2.1 (ℓ q.1 a q.2).1 j i (ℓ q.1 a q.2).2 hqj hqji).1
  obtain ⟨W₁, hW₁_sub, hW₁_open, hq₀W₁⟩ := _root_.mem_nhds_iff.mp hi_ev
  let W₀ : Set IP := W₁ ∩ (ball (0 : Point) r₀ ×ˢ Set.univ)
  have hW₀_open : IsOpen W₀ := hW₁_open.inter (isOpen_ball.prod isOpen_univ)
  have hq₀W₀ : (x₀, ζ₀) ∈ W₀ := ⟨hq₀W₁, hx₀, Set.mem_univ _⟩
  have hIn : ∀ q ∈ W₀, AtlasInChart O (ℓ q.1 a q.2) i := fun q hq => hW₁_sub hq.1
  have hInU : ∀ q ∈ W₀, atlasCoord φ (ℓ q.1 a q.2) i ∈ U i := fun q hq =>
    (hAtlas.2.1 i (ℓ q.1 a q.2).1).2
      (hAtlas.2.2.2.2.1 (ℓ q.1 a q.2).1 i (hIn q hq))
  have hDiffOn : DifferentiableOn ℂ (fun q : IP => atlasCoord φ (ℓ q.1 a q.2) i) W₀ := by
    intro q hq
    obtain ⟨j', hj'_in, hj'_diff⟩ := hHol q hq.2
    have htrans : ∀ᶠ q' in 𝓝 q,
        atlasCoord φ (ℓ q'.1 a q'.2) i = φ j' i (atlasCoord φ (ℓ q'.1 a q'.2) j') := by
      filter_upwards [hW₀_open.mem_nhds hq, hj'_in] with q' hq' hq'j
      have hq'i := hIn q' hq'
      have hji := hAtlas.2.2.2.2.1 _ j' hq'j
      have hback := hAtlas.2.2.2.2.2.1 _ j' _ hq'j
      have hstep := (hAtlas.2.2.2.2.2.2.1 j' (ℓ q'.1 a q'.2).1 i _ hji (by rwa [hback])).2
      rwa [hback] at hstep
    have hmem_j'i : atlasCoord φ (ℓ q.1 a q.2) j' ∈ O j' i := by
      have hq'j := hj'_in.self_of_nhds
      have hq'i := hIn q hq
      have hji := hAtlas.2.2.2.2.1 _ j' hq'j
      have hback := hAtlas.2.2.2.2.2.1 _ j' _ hq'j
      exact (hAtlas.2.2.2.2.2.2.1 j' (ℓ q.1 a q.2).1 i _ hji (by rwa [hback])).1
    have hφ_diff : DifferentiableAt ℂ (φ j' i) (atlasCoord φ (ℓ q.1 a q.2) j') :=
      (hAtlas.2.2.2.1 j' i).differentiableAt ((hAtlas.2.1 j' i).1.mem_nhds hmem_j'i)
    exact ((hφ_diff.comp q hj'_diff).congr_of_eventuallyEq htrans).differentiableWithinAt
  have hAn : ∀ c : Fin 3, AnalyticOnNhd ℂ (fun q : IP => atlasCoord φ (ℓ q.1 a q.2) i c) W₀ :=
    fun c => hOsgood IP W₀ (fun q => atlasCoord φ (ℓ q.1 a q.2) i c) hW₀_open
      (fun q hq => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) c).differentiableAt.comp_differentiableWithinAt q (hDiffOn q hq)))
  exact ⟨W₀, hW₀_open, hq₀W₀, Set.inter_subset_right, fun q hq => ⟨hIn q hq, hInU q hq⟩, hAn⟩

private theorem ip_dvec_Z_fst {f : Point → ℂ} {p : IP} (hf : DifferentiableAt ℂ f p.1) :
    ipDvec (fun _ => ((0 : Point), (1 : ℂ))) (fun q : IP => f q.1) p = 0 := by
  change fderiv ℂ (f ∘ Prod.fst) p ((0 : Point), (1 : ℂ)) = 0
  have hcomp := hf.hasFDerivAt.comp p (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt
  rw [hcomp.fderiv]; simp

private theorem ip_dvec_Z_snd (p : IP) :
    ipDvec (fun _ => ((0 : Point), (1 : ℂ))) (fun q : IP => q.2) p = 1 := by
  change fderiv ℂ (ContinuousLinearMap.snd ℂ Point ℂ) p ((0 : Point), (1 : ℂ)) = 1
  rw [(ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt.fderiv]; rfl

private theorem ip_dvec_base_fst {V : Point → Point} {f : Point → ℂ} {p : IP}
    (hf : DifferentiableAt ℂ f p.1) :
    ipDvec (fun q : IP => (V q.1, (0 : ℂ))) (fun q : IP => f q.1) p =
      ∑ s : Index, V p.1 s * coordPartial s f p.1 := by
  change fderiv ℂ (f ∘ Prod.fst) p (V p.1, (0 : ℂ)) = _
  have hcomp := hf.hasFDerivAt.comp p (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt
  rw [hcomp.fderiv]
  change fderiv ℂ f p.1 (V p.1) = _
  have hv : V p.1 = ∑ s : Index, V p.1 s • (Pi.single s (1 : ℂ) : Point) := by
    funext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  apply Finset.sum_congr rfl; intro s _
  rw [map_smul, smul_eq_mul, ← ActualSpinTaylor.coordPartial_eq_fderiv f p.1 hf s]

private theorem ip_dvec_base_snd (V : Point → Point) (p : IP) :
    ipDvec (fun q : IP => (V q.1, (0 : ℂ))) (fun q : IP => q.2) p = 0 := by
  change fderiv ℂ (ContinuousLinearMap.snd ℂ Point ℂ) p (V p.1, (0 : ℂ)) = 0
  rw [(ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt.fderiv]; rfl

/-! ### Part 4: North chart (`a = false`) pullback identities (Steps 1–3) -/

private theorem ip_north_identities (hOsgood : T_holo_osgood)
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β_coc : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ}
    {r₀ : ℝ} {g₀ : MetricField} {E₀ : Point → Matrix Index Index ℂ}
    {u : MPt → SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ)}
    {k : MPt → Bool → ℂ → ι → ℂ}
    {ω : Point → Index → Matrix Index Index ℂ}
    {α β : Point → Index → SpinConnectionAlgebra.SpinMatrix}
    (hU : IsOrdinaryUnlabeled U O φ ℓ lam aK τ β_coc κ)
    (hHol : IsAtlasHolOn O φ (ball (0 : Point) r₀ ×ˢ Set.univ) (fun q : IP => ℓ q.1 false q.2))
    (hE₀_an : ∀ i j, AnalyticOnNhd ℂ (fun x => E₀ x i j) (ball (0 : Point) r₀))
    (hE₀_det : ∀ x ∈ ball (0 : Point) r₀, (E₀ x).det ≠ 0)
    (hAt : ∀ x ∈ ball (0 : Point) r₀,
      IsOrdinaryMarking O φ (fun y => ℓ (x + (E₀ x).mulVec y)) (u x) ∧
      IsLineCentralCalibration O φ lam τ (ℓ x) (k x) ∧
      IsOrdinaryRootCalibration O φ (fun y => ℓ (x + (E₀ x).mulVec y)) aK (k x) (u x))
    (hk_diff : ∀ i, DifferentiableOn ℂ (fun p : IP => k p.1 false p.2 i)
      {p : IP | p.1 ∈ ball (0 : Point) r₀ ∧ AtlasInChart O (ℓ p.1 false p.2) i})
    (hu_diff : ∀ A i, DifferentiableOn ℂ (fun p : IP => u p.1 A false p.2 i)
      {p : IP | p.1 ∈ ball (0 : Point) r₀ ∧ AtlasInChart O (ℓ p.1 false p.2) i})
    (hβ_an : ∀ a p' q', AnalyticOnNhd ℂ (fun x => β x a p' q') (ball (0 : Point) r₀))
    (hβ_eq : ∀ x ∈ ball (0 : Point) r₀, ∀ a : Index,
      primedSpinConnDir g₀ E₀ x (fun m => E₀ x m a) = β x a)
    (hDecomp : ∀ x ∈ ball (0 : Point) r₀, ∀ a : Index,
      SpinConnectionAlgebra.TraceFree (α x a) ∧
      SpinConnectionAlgebra.TraceFree (β x a) ∧
      ω x a = SpinConnectionAlgebra.tensorSum (α x a) (β x a))
    (hBr : ∀ x ∈ ball (0 : Point) r₀, ∀ a b m : Index,
      (∑ p : Index, E₀ x p a * coordPartial p (fun y => E₀ y m b) x) -
        (∑ p : Index, E₀ x p b * coordPartial p (fun y => E₀ y m a) x) =
        ∑ c : Index, (ω x a c b - ω x b c a) * E₀ x m c)
    {p₀ : IP} {i : ι} (hx₀ : p₀.1 ∈ ball (0 : Point) r₀)
    (hi₀ : AtlasInChart O (ℓ p₀.1 false p₀.2) i) :
    (∀ C : SpinIndex,
      fderiv ℂ (fun q : IP => atlasCoord φ (ℓ q.1 false q.2) i) p₀ (alphaField g₀ E₀ false C p₀) = 0) ∧
    (∀ C : SpinIndex,
      fderiv ℂ (fun q : IP => k q.1 false q.2 i) p₀ (alphaField g₀ E₀ false C p₀) =
        alphaLineAlpha (primedSpinConnDir g₀ E₀ p₀.1 (alphaSpaceVec E₀ false C p₀)) false p₀.2 *
          k p₀.1 false p₀.2 i) ∧
    (∀ W : IP,
      k p₀.1 false p₀.2 i ^ 2 *
        τ i (atlasCoord φ (ℓ p₀.1 false p₀.2) i)
          (fderiv ℂ (fun q : IP => atlasCoord φ (ℓ q.1 false q.2) i) p₀ W) =
        alphaThetaForm g₀ E₀ false p₀ W) := by
  have hAtlas : IsHoloAtlas 3 U O φ := hU.1.1
  have haK_diff : ∀ i', DifferentiableOn ℂ (aK i') (U i') := fun i' => (hU.1.2.2.2.2.2.1 i').1
  have hτ_diff : ∀ i', DifferentiableOn ℂ (τ i') (U i') := hU.1.2.2.2.2.2.2.2.1
  obtain ⟨W₀, hW₀_open, hp₀W₀, hW₀_sub, hInU, hH_an⟩ :=
    ip_open_chart_nbhd_at hOsgood hAtlas false hHol hx₀ p₀.2 hi₀
  let H : IP → (Fin 3 → ℂ) := fun q => atlasCoord φ (ℓ q.1 false q.2) i
  let k_i : IP → ℂ := fun q => k q.1 false q.2 i
  let u_i : SpinIndex → IP → (Fin 3 → ℂ) := fun A q => u q.1 A false q.2 i
  let Ef : Index → IP → IP := fun a q => (fun m => E₀ q.1 m a, 0)
  let Z : IP → IP := fun _ => (0, 1)
  let X : SpinIndex → IP → IP := fun D q => q.2 • Ef (D, 0) q - Ef (D, 1) q
  let G_Ef : Index → IP → ℂ := fun a q => ipGB (β q.1 a) q.2
  let L_Ef : Index → IP → ℂ := fun a q => ipLB (β q.1 a) q.2
  let G_X : SpinIndex → IP → ℂ := fun D q => q.2 * G_Ef (D, 0) q - G_Ef (D, 1) q
  let L_X : SpinIndex → IP → ℂ := fun D q => q.2 * L_Ef (D, 0) q - L_Ef (D, 1) q
  have hW₀_mem : ∀ q ∈ W₀, q.1 ∈ ball (0 : Point) r₀ := fun q hq => (hW₀_sub hq).1
  have hH_diffAt : ∀ q ∈ W₀, DifferentiableAt ℂ H q := fun q hq =>
    differentiableAt_pi.mpr fun c => (hH_an c q hq).differentiableAt
  have hZ_diffAt : ∀ q : IP, DifferentiableAt ℂ Z q := fun q => differentiableAt_const _
  have hEf_diffAt : ∀ q ∈ W₀, ∀ a : Index, DifferentiableAt ℂ (Ef a) q := by
    intro q hq a
    have h1 : DifferentiableAt ℂ (fun q' : IP => fun m => E₀ q'.1 m a) q :=
      differentiableAt_pi.mpr fun m =>
        ((hE₀_an m a q.1 (hW₀_mem q hq)).differentiableAt).comp q differentiableAt_fst
    exact h1.prodMk (differentiableAt_const (0 : ℂ))
  have hX_diffAt : ∀ q ∈ W₀, ∀ D : SpinIndex, DifferentiableAt ℂ (X D) q := fun q hq D =>
    (differentiableAt_snd.fun_smul (hEf_diffAt q hq (D, 0))).fun_sub (hEf_diffAt q hq (D, 1))
  have hk_diffAt : ∀ q ∈ W₀, DifferentiableAt ℂ k_i q := fun q hq =>
    (hk_diff i).differentiableAt (Filter.mem_of_superset (hW₀_open.mem_nhds hq)
      fun q' hq' => ⟨hW₀_mem q' hq', (hInU q' hq').1⟩)
  have hu_diffAt : ∀ q ∈ W₀, ∀ A : SpinIndex, DifferentiableAt ℂ (u_i A) q := fun q hq A =>
    (hu_diff A i).differentiableAt (Filter.mem_of_superset (hW₀_open.mem_nhds hq)
      fun q' hq' => ⟨hW₀_mem q' hq', (hInU q' hq').1⟩)
  have hG_Ef_diffAt : ∀ q ∈ W₀, ∀ a : Index, DifferentiableAt ℂ (G_Ef a) q := by
    intro q hq a
    have hb : ∀ p' q', DifferentiableAt ℂ (fun p : IP => β p.1 a p' q') q := fun p' q' =>
      ((hβ_an a p' q' q.1 (hW₀_mem q hq)).differentiableAt).comp q differentiableAt_fst
    exact ((hb 0 1).fun_sub (((differentiableAt_const (2 : ℂ)).fun_mul differentiableAt_snd).fun_mul
      (hb 0 0))).fun_sub ((differentiableAt_snd.fun_pow 2).fun_mul (hb 1 0))
  have hdvec_Z_H : ∀ q ∈ W₀, ipDvec Z H q = curveVel φ (ℓ q.1) false q.2 i := by
    intro q hq
    have hcurve : HasDerivAt (fun ζ' : ℂ => (q.1, ζ')) (Z q) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact ((hH_diffAt q hq).hasFDerivAt.comp_hasDerivAt q.2 hcurve).deriv.symm
  have hdvec_Ef_H : ∀ q ∈ W₀, ∀ a : Index,
      ipDvec (Ef a) H q =
        deriv (fun s : ℂ => atlasCoord φ (ℓ (q.1 + (E₀ q.1).mulVec (s • Pi.single a (1 : ℂ))) false q.2) i) 0 := by
    intro q hq a
    have hvec : (E₀ q.1).mulVec (Pi.single a (1 : ℂ)) = fun m => E₀ q.1 m a := by
      funext m; simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [Pi.single_eq_of_ne hca]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hline : HasDerivAt (fun s : ℂ => (q.1 + s • (fun m => E₀ q.1 m a), q.2)) (Ef a q) 0 :=
      (DirectionalDerivatives.hasDerivAt_affine_line (E := Point) q.1
        (fun m => E₀ q.1 m a)).prodMk (hasDerivAt_const (0 : ℂ) q.2)
    have hcomp := (hH_diffAt q hq).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hline (by simp)
    have hfun : (fun s : ℂ => H (q.1 + s • (fun m => E₀ q.1 m a), q.2)) =
        (fun s : ℂ => atlasCoord φ (ℓ (q.1 + (E₀ q.1).mulVec (s • Pi.single a (1 : ℂ))) false q.2) i) := by
      funext s; simp only [H, Matrix.mulVec_smul, hvec]
    rw [← hfun]; exact hcomp.deriv.symm
  have hmark0 : ∀ q ∈ W₀, ∀ D : SpinIndex,
      ∃ t : ℂ, ipDvec (Ef (D, 0)) H q = u_i D q + t • ipDvec Z H q := by
    intro q hq D
    have hM := (hAt q.1 (hW₀_mem q hq)).1.2.2 (Pi.single (D, 0) (1 : ℂ)) false q.2 i
      (by simpa only [Matrix.mulVec_zero, add_zero] using (hInU q hq).1)
    rcases hM with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hsum : (∑ A : SpinIndex, (∑ A' : SpinIndex,
        (Pi.single (D, (0 : SpinIndex)) (1 : ℂ) : MPt) (A, A') * p1LinearCoeff false q.2 A') •
          u q.1 A false q.2 i) = u_i D q := by
      rw [Finset.sum_eq_single D]
      · rw [Finset.sum_eq_single (0 : SpinIndex)]
        · simp [p1LinearCoeff, u_i]
        · intro A' _ hA'
          have hne : (D, A') ≠ (D, (0 : SpinIndex)) := fun h => hA' (congrArg Prod.snd h)
          simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro A _ hAD
        have hz : (∑ A' : SpinIndex,
            (Pi.single (D, (0 : SpinIndex)) (1 : ℂ) : MPt) (A, A') * p1LinearCoeff false q.2 A') = 0 := by
          apply Finset.sum_eq_zero; intro A' _
          have hne : (A, A') ≠ (D, (0 : SpinIndex)) := fun h => hAD (congrArg Prod.fst h)
          simp [Pi.single_eq_of_ne hne]
        rw [hz, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hdvec_Ef_H q hq (D, 0), hsum] at ht
    have hcv : curveVel φ (fun a ζ => ℓ (q.1 + (E₀ q.1).mulVec 0) a ζ) false q.2 i = ipDvec Z H q := by
      rw [hdvec_Z_H q hq]; simp only [curveVel, Matrix.mulVec_zero, add_zero]
    rw [hcv] at ht; exact eq_add_of_sub_eq' ht
  have hmark1 : ∀ q ∈ W₀, ∀ D : SpinIndex,
      ∃ t : ℂ, ipDvec (Ef (D, 1)) H q = q.2 • u_i D q + t • ipDvec Z H q := by
    intro q hq D
    have hM := (hAt q.1 (hW₀_mem q hq)).1.2.2 (Pi.single (D, 1) (1 : ℂ)) false q.2 i
      (by simpa only [Matrix.mulVec_zero, add_zero] using (hInU q hq).1)
    rcases hM with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hsum : (∑ A : SpinIndex, (∑ A' : SpinIndex,
        (Pi.single (D, (1 : SpinIndex)) (1 : ℂ) : MPt) (A, A') * p1LinearCoeff false q.2 A') •
          u q.1 A false q.2 i) = q.2 • u_i D q := by
      rw [Finset.sum_eq_single D]
      · rw [Finset.sum_eq_single (1 : SpinIndex)]
        · simp [p1LinearCoeff, u_i]
        · intro A' _ hA'
          have hne : (D, A') ≠ (D, (1 : SpinIndex)) := fun h => hA' (congrArg Prod.snd h)
          simp [Pi.single_eq_of_ne hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro A _ hAD
        have hz : (∑ A' : SpinIndex,
            (Pi.single (D, (1 : SpinIndex)) (1 : ℂ) : MPt) (A, A') * p1LinearCoeff false q.2 A') = 0 := by
          apply Finset.sum_eq_zero; intro A' _
          have hne : (A, A') ≠ (D, (1 : SpinIndex)) := fun h => hAD (congrArg Prod.fst h)
          simp [Pi.single_eq_of_ne hne]
        rw [hz, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hdvec_Ef_H q hq (D, 1), hsum] at ht
    have hcv : curveVel φ (fun a ζ => ℓ (q.1 + (E₀ q.1).mulVec 0) a ζ) false q.2 i = ipDvec Z H q := by
      rw [hdvec_Z_H q hq]; simp only [curveVel, Matrix.mulVec_zero, add_zero]
    rw [hcv] at ht; exact eq_add_of_sub_eq' ht
  let den : IP → ℂ := fun q => ipDet3 (ipDvec Z H q) (u_i 0 q) (u_i 1 q)
  have hroot : ∀ q ∈ W₀,
      aK i (H q) * k_i q ^ 4 * ipDet3 (-ipDvec Z H q) (u_i 0 q) (u_i 1 q) = 1 := by
    intro q hq
    have hR := (hAt q.1 (hW₀_mem q hq)).2.2 false q.2 i
      (by simpa only [Matrix.mulVec_zero, add_zero] using (hInU q hq).1)
    simpa only [Matrix.mulVec_zero, add_zero, Bool.false_eq_true, ↓reduceIte, neg_one_smul,
      hdvec_Z_H q hq, ipDet3, H, k_i, u_i] using hR
  have hden_ne : ∀ q ∈ W₀, den q ≠ 0 := by
    intro q hq h0
    have hr := hroot q hq
    rw [ip_det3_neg_first, show ipDet3 (ipDvec Z H q) (u_i 0 q) (u_i 1 q) = den q from rfl, h0,
      neg_zero, mul_zero] at hr
    exact zero_ne_one hr
  have hk_ne : ∀ q ∈ W₀, k_i q ≠ 0 := fun q hq =>
    (hAt q.1 (hW₀_mem q hq)).2.1.2.2.2.1 false q.2 i (hInU q hq).1
  have hcentral : ∀ q ∈ W₀, k_i q ^ 2 * τ i (H q) (ipDvec Z H q) = -1 := by
    intro q hq
    have hC := (hAt q.1 (hW₀_mem q hq)).2.1.2.2.2.2 false q.2 i (hInU q hq).1
    simpa only [Bool.false_eq_true, ↓reduceIte, hdvec_Z_H q hq, H, k_i] using hC
  let γ : SpinIndex → IP → ℂ := fun D q => -(ipDet3 (ipDvec (X D) H q) (u_i 0 q) (u_i 1 q)) / den q
  let L : SpinIndex → IP → IP := fun D q => X D q + γ D q • Z q
  have hker_L : ∀ q ∈ W₀, ∀ D : SpinIndex, ipDvec (L D) H q = 0 := by
    intro q hq D
    obtain ⟨t0, ht0⟩ := hmark0 q hq D
    obtain ⟨t1, ht1⟩ := hmark1 q hq D
    have hX_prop : ipDvec (X D) H q = (q.2 * t0 - t1) • ipDvec Z H q := by
      unfold ipDvec
      change fderiv ℂ H q (q.2 • Ef (D, 0) q - Ef (D, 1) q) = _
      rw [map_sub, map_smul]
      change q.2 • ipDvec (Ef (D, 0)) H q - ipDvec (Ef (D, 1)) H q = _
      rw [ht0, ht1]; simp only [smul_add, smul_smul, sub_smul]; abel
    have hγ_val : γ D q = -(q.2 * t0 - t1) := by
      dsimp only [γ]; rw [hX_prop, ip_det3_smul_first]
      change -((q.2 * t0 - t1) * den q) / den q = _
      field_simp [hden_ne q hq]
    unfold ipDvec
    change fderiv ℂ H q (X D q + γ D q • Z q) = 0
    rw [map_add, map_smul]
    change ipDvec (X D) H q + γ D q • ipDvec Z H q = 0
    rw [hX_prop, hγ_val, neg_smul, add_neg_cancel]
  have hγ_diffAt : ∀ q ∈ W₀, ∀ D : SpinIndex, DifferentiableAt ℂ (γ D) q := by
    intro q hq D
    have hnum := (ip_differentiableAt_det3 (ip_dvec_vec3_diffAt (fun c => hH_an c q hq) (hX_diffAt q hq D))
      (hu_diffAt q hq 0) (hu_diffAt q hq 1)).fun_neg
    have hden := ip_differentiableAt_det3 (ip_dvec_vec3_diffAt (fun c => hH_an c q hq) (hZ_diffAt q))
      (hu_diffAt q hq 0) (hu_diffAt q hq 1)
    have hden_inv : DifferentiableAt ℂ (fun q' => (den q')⁻¹) q :=
      (differentiableAt_inv (hden_ne q hq)).comp q hden
    simpa only [γ, div_eq_mul_inv] using hnum.fun_mul hden_inv
  have hL_diffAt : ∀ q ∈ W₀, ∀ D : SpinIndex, DifferentiableAt ℂ (L D) q := fun q hq D =>
    (hX_diffAt q hq D).fun_add ((hγ_diffAt q hq D).fun_smul (hZ_diffAt q))
  have hlie_Z_Ef : ∀ q ∈ W₀, ∀ a : Index, ipLieBr Z (Ef a) q = 0 := by
    intro q hq a
    have hfZ : fderiv ℂ Z q = 0 := (hasFDerivAt_const ((0 : Point), (1 : ℂ)) q).fderiv
    have hfEf : fderiv ℂ (Ef a) q (Z q) = 0 := by
      have h1 : HasFDerivAt (fun q' : IP => fun m => E₀ q'.1 m a)
          ((fderiv ℂ (fun y : Point => fun m => E₀ y m a) q.1).comp
            (ContinuousLinearMap.fst ℂ Point ℂ)) q :=
        (differentiableAt_pi.mpr fun m => (hE₀_an m a q.1 (hW₀_mem q hq)).differentiableAt).hasFDerivAt.comp
          q (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt
      rw [(h1.prodMk (hasFDerivAt_const (0 : ℂ) q)).fderiv]
      ext <;> simp [Z]
    unfold ipLieBr; rw [hfZ, hfEf]; simp
  have hlie_Ef_Ef : ∀ q ∈ W₀, ∀ a b' : Index,
      ipLieBr (Ef a) (Ef b') q = ∑ c : Index, (ω q.1 a c b' - ω q.1 b' c a) • Ef c q := by
    intro q hq a b'
    have hf_apply : ∀ (u_idx v_idx : Index),
        fderiv ℂ (Ef v_idx) q (Ef u_idx q) =
          (fun m => ∑ p : Index, E₀ q.1 p u_idx * coordPartial p (fun y => E₀ y m v_idx) q.1, 0) := by
      intro u_idx v_idx
      have h1 : HasFDerivAt (fun q' : IP => fun m => E₀ q'.1 m v_idx)
          ((fderiv ℂ (fun y : Point => fun m => E₀ y m v_idx) q.1).comp
            (ContinuousLinearMap.fst ℂ Point ℂ)) q :=
        (differentiableAt_pi.mpr fun m => (hE₀_an m v_idx q.1 (hW₀_mem q hq)).differentiableAt).hasFDerivAt.comp
          q (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt
      rw [(h1.prodMk (hasFDerivAt_const (0 : ℂ) q)).fderiv]
      refine Prod.ext ?_ (by simp)
      funext m
      have hdm : DifferentiableAt ℂ (fun y => E₀ y m v_idx) q.1 :=
        (hE₀_an m v_idx q.1 (hW₀_mem q hq)).differentiableAt
      have hproj := ip_dvec_base_fst (V := fun y => fun m' => E₀ y m' u_idx) (p := q) hdm
      have hcomp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) m).hasFDerivAt.comp q h1
      have hproj2 : ((fderiv ℂ (fun y : Point => fun m' => E₀ y m' v_idx) q.1) (fun m' => E₀ q.1 m' u_idx)) m =
          ipDvec (Ef u_idx) (fun q' : IP => E₀ q'.1 m v_idx) q := by
        unfold ipDvec; exact (congrArg (fun L : IP →L[ℂ] ℂ => L (Ef u_idx q)) hcomp.fderiv).symm
      exact hproj2.trans hproj
    unfold ipLieBr; rw [hf_apply a b', hf_apply b' a]
    refine Prod.ext ?_ (by rw [Prod.snd_sum]; simp [Ef])
    funext m
    simp only [Prod.fst_sub, Pi.sub_apply, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst,
      Pi.smul_apply, smul_eq_mul, Ef]
    exact hBr q.1 (hW₀_mem q hq) a b' m
  have hlie_Z_X : ∀ q ∈ W₀, ∀ D : SpinIndex, ipLieBr Z (X D) q = Ef (D, 0) q := by
    intro q hq D
    change ipLieBr Z (fun q' => q'.2 • Ef (D, 0) q' - Ef (D, 1) q') q = _
    rw [ip_lieBr_sub_right (differentiableAt_snd.fun_smul (hEf_diffAt q hq (D, 0))) (hEf_diffAt q hq (D, 1)),
      ip_lieBr_smul_right differentiableAt_snd (hEf_diffAt q hq (D, 0)),
      hlie_Z_Ef q hq (D, 0), hlie_Z_Ef q hq (D, 1), ip_dvec_Z_snd q]
    simp
  have hlie_X_Z : ∀ q ∈ W₀, ∀ D : SpinIndex, ipLieBr (X D) Z q = -Ef (D, 0) q := by
    intro q hq D
    have hanti : ipLieBr (X D) Z q = -ipLieBr Z (X D) q := (neg_sub _ _).symm
    rw [hanti, hlie_Z_X q hq D]
  have hlie_X_Ef : ∀ q ∈ W₀, ∀ D : SpinIndex, ∀ b' : Index,
      ipLieBr (X D) (Ef b') q =
        ∑ c : Index, (q.2 * (ω q.1 (D, 0) c b' - ω q.1 b' c (D, 0)) -
          (ω q.1 (D, 1) c b' - ω q.1 b' c (D, 1))) • Ef c q := by
    intro q hq D b'
    change ipLieBr (fun q' => q'.2 • Ef (D, 0) q' - Ef (D, 1) q') (Ef b') q = _
    rw [ip_lieBr_sub_left (differentiableAt_snd.fun_smul (hEf_diffAt q hq (D, 0))) (hEf_diffAt q hq (D, 1)),
      ip_lieBr_smul_left differentiableAt_snd (hEf_diffAt q hq (D, 0)),
      ip_dvec_base_snd (fun y m => E₀ y m b') q, zero_smul, sub_zero,
      hlie_Ef_Ef q hq (D, 0) b', hlie_Ef_Ef q hq (D, 1) b',
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro c _; rw [smul_smul, ← sub_smul]
  -- STEP 1: `γ D q = G_X D q`
  have hγ_eq : ∀ q ∈ W₀, ∀ D : SpinIndex, γ D q = G_X D q := by
    intro q hq
    let αX : SpinIndex → SpinConnectionAlgebra.SpinMatrix :=
      fun D => q.2 • α q.1 (D, 0) - α q.1 (D, 1)
    let βX : SpinIndex → SpinConnectionAlgebra.SpinMatrix :=
      fun D => q.2 • β q.1 (D, 0) - β q.1 (D, 1)
    let ωX : SpinIndex → Matrix Index Index ℂ :=
      fun D => q.2 • ω q.1 (D, 0) - ω q.1 (D, 1)
    have hωX_dec : ∀ D : SpinIndex,
        SpinConnectionAlgebra.TraceFree (βX D) ∧
        ωX D = SpinConnectionAlgebra.tensorSum (αX D) (βX D) := by
      intro D
      have h0 := hDecomp q.1 (hW₀_mem q hq) (D, 0)
      have h1 := hDecomp q.1 (hW₀_mem q hq) (D, 1)
      refine ⟨?_, ?_⟩
      · have ht0 := h0.2.1; have ht1 := h1.2.1
        unfold SpinConnectionAlgebra.TraceFree at ht0 ht1 ⊢
        rw [Fin.sum_univ_two] at ht0 ht1 ⊢
        simp only [βX, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        linear_combination q.2 * ht0 - ht1
      · ext ⟨a1, a2⟩ ⟨b1, b2⟩
        have e0 := congrFun (congrFun h0.2.2 (a1, a2)) (b1, b2)
        have e1 := congrFun (congrFun h1.2.2 (a1, a2)) (b1, b2)
        simp only [ωX, αX, βX, SpinConnectionAlgebra.tensorSum, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul] at e0 e1 ⊢
        rw [e0, e1]; ring
    have hgB_βX : ∀ D : SpinIndex, ipGB (βX D) q.2 = G_X D q := fun D => by
      simp only [G_X, G_Ef, ipGB, βX, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hlB_βX : ∀ D : SpinIndex, ipLB (βX D) q.2 = L_X D q := fun D => by
      simp only [L_X, L_Ef, ipLB, βX, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hlie_X0_X1 : ipLieBr (X 0) (X 1) q =
        (αX 0 0 1 - αX 1 0 0 - L_X 1 q) • X 0 q +
        (αX 0 1 1 - αX 1 1 0 + L_X 0 q) • X 1 q -
        G_X 0 q • Ef (1, 0) q + G_X 1 q • Ef (0, 0) q := by
      have hX1 : ipLieBr (X 0) (X 1) q = q.2 • ipLieBr (X 0) (Ef (1, 0)) q - ipLieBr (X 0) (Ef (1, 1)) q := by
        change ipLieBr (X 0) (fun q' => q'.2 • Ef (1, 0) q' - Ef (1, 1) q') q = _
        have hdX0 : ipDvec (X 0) (fun q' : IP => q'.2) q = 0 := by
          change fderiv ℂ (ContinuousLinearMap.snd ℂ Point ℂ) q (X 0 q) = 0
          rw [(ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt.fderiv]; simp [X, Ef]
        rw [ip_lieBr_sub_right (differentiableAt_snd.fun_smul (hEf_diffAt q hq (1, 0))) (hEf_diffAt q hq (1, 1)),
          ip_lieBr_smul_right differentiableAt_snd (hEf_diffAt q hq (1, 0)), hdX0, zero_smul, add_zero]
      rw [hX1, hlie_X_Ef q hq 0 (1, 0), hlie_X_Ef q hq 0 (1, 1),
        Finset.smul_sum, ← Finset.sum_sub_distrib]
      have hsplit : (∑ c : Index,
          (q.2 • (q.2 * (ω q.1 (0, 0) c (1, 0) - ω q.1 (1, 0) c (0, 0)) -
            (ω q.1 (0, 1) c (1, 0) - ω q.1 (1, 0) c (0, 1))) • Ef c q -
           (q.2 * (ω q.1 (0, 0) c (1, 1) - ω q.1 (1, 1) c (0, 0)) -
            (ω q.1 (0, 1) c (1, 1) - ω q.1 (1, 1) c (0, 1))) • Ef c q)) =
          (∑ c : Index, (q.2 * ωX 0 c (1, 0) - ωX 0 c (1, 1)) • Ef c q) -
          (∑ c : Index, (q.2 * ωX 1 c (0, 0) - ωX 1 c (0, 1)) • Ef c q) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro c _
        rw [smul_smul, ← sub_smul, ← sub_smul]; congr 1
        simp only [ωX, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hsplit,
        ip_omega_action_X (fun c => Ef c q) (hωX_dec 0).1 (hωX_dec 0).2 1 q.2,
        ip_omega_action_X (fun c => Ef c q) (hωX_dec 1).1 (hωX_dec 1).2 0 q.2]
      dsimp only
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hgB_βX 0, hgB_βX 1, hlB_βX 0, hlB_βX 1]
      change _ = _
      simp only [sub_smul, add_smul]; abel
    have hlie_L0_L1 : ∃ c0 c1 cZ : ℂ,
        ipLieBr (L 0) (L 1) q =
          c0 • X 0 q + c1 • X 1 q + (γ 0 q - G_X 0 q) • Ef (1, 0) q +
          (G_X 1 q - γ 1 q) • Ef (0, 0) q + cZ • Z q := by
      have h1 : ipLieBr (L 0) (L 1) q =
          ipLieBr (X 0) (X 1) q + ipLieBr (X 0) (fun q' => γ 1 q' • Z q') q +
          ipLieBr (fun q' => γ 0 q' • Z q') (X 1) q +
          ipLieBr (fun q' => γ 0 q' • Z q') (fun q' => γ 1 q' • Z q') q := by
        change ipLieBr (fun q' => X 0 q' + γ 0 q' • Z q') (fun q' => X 1 q' + γ 1 q' • Z q') q = _
        rw [ip_lieBr_add_left (hX_diffAt q hq 0) ((hγ_diffAt q hq 0).fun_smul (hZ_diffAt q)),
          ip_lieBr_add_right (hX_diffAt q hq 1) ((hγ_diffAt q hq 1).fun_smul (hZ_diffAt q)),
          ip_lieBr_add_right (hX_diffAt q hq 1) ((hγ_diffAt q hq 1).fun_smul (hZ_diffAt q))]
        abel
      have h2 : ipLieBr (X 0) (fun q' => γ 1 q' • Z q') q =
          -(γ 1 q • Ef (0, 0) q) + ipDvec (X 0) (γ 1) q • Z q := by
        rw [ip_lieBr_smul_right (hγ_diffAt q hq 1) (hZ_diffAt q), hlie_X_Z q hq 0, smul_neg]
      have h3 : ipLieBr (fun q' => γ 0 q' • Z q') (X 1) q =
          γ 0 q • Ef (1, 0) q - ipDvec (X 1) (γ 0) q • Z q := by
        rw [ip_lieBr_smul_left (hγ_diffAt q hq 0) (hZ_diffAt q), hlie_Z_X q hq 1]
      have h4 : ipLieBr (fun q' => γ 0 q' • Z q') (fun q' => γ 1 q' • Z q') q =
          (γ 0 q * ipDvec Z (γ 1) q - γ 1 q * ipDvec Z (γ 0) q) • Z q := by
        rw [ip_lieBr_smul_right (hγ_diffAt q hq 1) (hZ_diffAt q),
          ip_lieBr_smul_left (hγ_diffAt q hq 0) (hZ_diffAt q),
          ip_lieBr_self, smul_zero, zero_sub, smul_neg, smul_smul,
          show ipDvec (fun q' => γ 0 q' • Z q') (γ 1) q = γ 0 q * ipDvec Z (γ 1) q from by
            unfold ipDvec; rw [map_smul, smul_eq_mul]]
        rw [sub_smul, mul_comm (γ 1 q)]; abel
      refine ⟨αX 0 0 1 - αX 1 0 0 - L_X 1 q, αX 0 1 1 - αX 1 1 0 + L_X 0 q,
        ipDvec (X 0) (γ 1) q - ipDvec (X 1) (γ 0) q +
          (γ 0 q * ipDvec Z (γ 1) q - γ 1 q * ipDvec Z (γ 0) q), ?_⟩
      rw [h1, hlie_X0_X1, h2, h3, h4]; simp only [sub_smul, add_smul]; abel
    rcases hlie_L0_L1 with ⟨c0, c1, cZ, hlie_eq⟩
    have hd_zero : ipDvec (ipLieBr (L 0) (L 1)) H q = 0 := by
      have hker0 : ipDvec (L 0) H =ᶠ[𝓝 q] 0 :=
        Filter.eventually_of_mem (hW₀_open.mem_nhds hq) fun q' hq' => hker_L q' hq' 0
      have hker1 : ipDvec (L 1) H =ᶠ[𝓝 q] 0 :=
        Filter.eventually_of_mem (hW₀_open.mem_nhds hq) fun q' hq' => hker_L q' hq' 1
      rw [← ip_dvec_of_ker_eq_lieBr (fun c => hH_an c q hq) (hL_diffAt q hq 0) (hL_diffAt q hq 1) hker0]
      exact ip_dvec_zero_of_nhds hker1
    obtain ⟨t0, ht0⟩ := hmark0 q hq 0
    obtain ⟨t1, ht1⟩ := hmark0 q hq 1
    have hX_to_Z : ∀ D : SpinIndex, ipDvec (X D) H q = (-γ D q) • ipDvec Z H q := by
      intro D
      have hk := hker_L q hq D
      unfold ipDvec at hk ⊢
      change fderiv ℂ H q (X D q + γ D q • Z q) = 0 at hk
      rw [map_add, map_smul] at hk
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hk
    have hcomb : (c0 * (-γ 0 q) + c1 * (-γ 1 q) + (γ 0 q - G_X 0 q) * t1 +
        (G_X 1 q - γ 1 q) * t0 + cZ) • ipDvec Z H q +
        (G_X 1 q - γ 1 q) • u_i 0 q + (γ 0 q - G_X 0 q) • u_i 1 q = 0 := by
      have h := hd_zero; unfold ipDvec at h
      rw [hlie_eq, map_add, map_add, map_add, map_add,
        map_smul, map_smul, map_smul, map_smul, map_smul] at h
      change c0 • ipDvec (X 0) H q + c1 • ipDvec (X 1) H q +
        (γ 0 q - G_X 0 q) • ipDvec (Ef (1, 0)) H q +
        (G_X 1 q - γ 1 q) • ipDvec (Ef (0, 0)) H q + cZ • ipDvec Z H q = 0 at h
      rw [hX_to_Z 0, hX_to_Z 1, ht0, ht1] at h
      rw [← h]; simp only [smul_add, add_smul, smul_smul]; abel
    obtain ⟨heq1, heq0⟩ := ip_det3_lin_zero_extract (hden_ne q hq) hcomb
    apply ip_fin2_cases
    · exact sub_eq_zero.mp heq0
    · exact (sub_eq_zero.mp heq1).symm
  -- Derivative of `G_Ef` and `γ` along `Z`
  have hdvec_Z_GEf : ∀ q ∈ W₀, ∀ a : Index, ipDvec Z (G_Ef a) q = 2 * L_Ef a q := by
    intro q hq a
    have hb : ∀ p' q', DifferentiableAt ℂ (fun p : IP => β p.1 a p' q') q := fun p' q' =>
      ((hβ_an a p' q' q.1 (hW₀_mem q hq)).differentiableAt).comp q differentiableAt_fst
    have hzb : ∀ p' q', ipDvec Z (fun p : IP => β p.1 a p' q') q = 0 := fun p' q' =>
      ip_dvec_Z_fst (hβ_an a p' q' q.1 (hW₀_mem q hq)).differentiableAt
    dsimp only [G_Ef, ipGB, L_Ef, ipLB]
    rw [ip_dvec_sub ((hb 0 1).fun_sub (((differentiableAt_const (2 : ℂ)).fun_mul differentiableAt_snd).fun_mul (hb 0 0)))
          ((differentiableAt_snd.fun_pow 2).fun_mul (hb 1 0)),
        ip_dvec_sub (hb 0 1) (((differentiableAt_const (2 : ℂ)).fun_mul differentiableAt_snd).fun_mul (hb 0 0)),
        ip_dvec_mul ((differentiableAt_const (2 : ℂ)).fun_mul differentiableAt_snd) (hb 0 0),
        ip_dvec_mul (differentiableAt_const (2 : ℂ)) differentiableAt_snd,
        ip_dvec_mul (differentiableAt_snd.fun_pow 2) (hb 1 0),
        ip_dvec_pow2 differentiableAt_snd, ip_dvec_const, ip_dvec_Z_snd q, hzb 0 1, hzb 0 0, hzb 1 0]
    ring
  have hdvec_Z_γ : ∀ q ∈ W₀, ∀ D : SpinIndex, ipDvec Z (γ D) q = G_Ef (D, 0) q + 2 * L_X D q := by
    intro q hq D
    have heq : γ D =ᶠ[𝓝 q] G_X D :=
      Filter.eventually_of_mem (hW₀_open.mem_nhds hq) fun q' hq' => hγ_eq q' hq' D
    rw [ip_dvec_congr_nhds heq]; dsimp only [G_X, L_X]
    rw [ip_dvec_sub (differentiableAt_snd.fun_mul (hG_Ef_diffAt q hq (D, 0))) (hG_Ef_diffAt q hq (D, 1)),
      ip_dvec_mul differentiableAt_snd (hG_Ef_diffAt q hq (D, 0)),
      ip_dvec_Z_snd q, hdvec_Z_GEf q hq (D, 0), hdvec_Z_GEf q hq (D, 1)]
    ring
  have hlie_L_Z : ∀ q ∈ W₀, ∀ D : SpinIndex,
      ipLieBr (L D) Z q = -Ef (D, 0) q - ipDvec Z (γ D) q • Z q := by
    intro q hq D
    change ipLieBr (fun q' => X D q' + γ D q' • Z q') Z q = _
    rw [ip_lieBr_add_left (hX_diffAt q hq D) ((hγ_diffAt q hq D).fun_smul (hZ_diffAt q)),
      ip_lieBr_smul_left (hγ_diffAt q hq D) (hZ_diffAt q),
      hlie_X_Z q hq D, ip_lieBr_self, smul_zero, zero_sub]
    abel
  -- STEP 2: `ipDvec (L D) k_i q = L_X D q * k_i q`
  have hdvec_L_k : ∀ q ∈ W₀, ∀ D : SpinIndex, ipDvec (L D) k_i q = L_X D q * k_i q := by
    intro q hq D
    let Dfun : IP → ℂ := fun q' => ipDet3 (-ipDvec Z H q') (ipDvec (Ef (0, 0)) H q') (ipDvec (Ef (1, 0)) H q')
    have hDfun_eq : ∀ q' ∈ W₀, aK i (H q') * k_i q' ^ 4 * Dfun q' = 1 := by
      intro q' hq'
      obtain ⟨t0, ht0⟩ := hmark0 q' hq' 0
      obtain ⟨t1, ht1⟩ := hmark0 q' hq' 1
      have hsh : Dfun q' = ipDet3 (-ipDvec Z H q') (u_i 0 q') (u_i 1 q') := by
        dsimp only [Dfun]; rw [ht0, ht1]
        simpa only [neg_one_smul] using ip_det3_shear_general (-1) (ipDvec Z H q') (u_i 0 q') (u_i 1 q') t0 t1
      rw [hsh]; exact hroot q' hq'
    have hD_ne : Dfun q ≠ 0 := by
      intro h0; have h := hDfun_eq q hq; rw [h0, mul_zero] at h; exact zero_ne_one h
    have haK_ne : aK i (H q) ≠ 0 := (hU.1.2.2.2.2.2.1 i).2 (H q) (hInU q hq).2
    have hD_diffAt : DifferentiableAt ℂ Dfun q :=
      ip_differentiableAt_det3
        (ip_dvec_vec3_diffAt (fun c => hH_an c q hq) (hZ_diffAt q)).fun_neg
        (ip_dvec_vec3_diffAt (fun c => hH_an c q hq) (hEf_diffAt q hq (0, 0)))
        (ip_dvec_vec3_diffAt (fun c => hH_an c q hq) (hEf_diffAt q hq (1, 0)))
    have haK_diffAt : DifferentiableAt ℂ (aK i) (H q) :=
      (haK_diff i).differentiableAt ((hAtlas.1 i).mem_nhds (hInU q hq).2)
    have hdiff_prod : 4 * ipDvec (L D) k_i q * Dfun q + k_i q * ipDvec (L D) Dfun q = 0 := by
      have hconst : (fun q' => aK i (H q') * k_i q' ^ 4 * Dfun q') =ᶠ[𝓝 q] (fun _ => (1 : ℂ)) :=
        Filter.eventually_of_mem (hW₀_open.mem_nhds hq) hDfun_eq
      have hd0 : ipDvec (L D) (fun q' => aK i (H q') * k_i q' ^ 4 * Dfun q') q = 0 := by
        rw [ip_dvec_congr_nhds hconst, ip_dvec_const]
      have haKH : DifferentiableAt ℂ (fun q' => aK i (H q')) q := haK_diffAt.comp q (hH_diffAt q hq)
      have haK0 : ipDvec (L D) (fun q' => aK i (H q')) q = 0 :=
        ip_dvec_zero_comp (hH_diffAt q hq) haK_diffAt (hker_L q hq D)
      rw [ip_dvec_mul (haKH.fun_mul ((hk_diffAt q hq).fun_pow 4)) hD_diffAt,
        ip_dvec_mul haKH ((hk_diffAt q hq).fun_pow 4),
        haK0, zero_mul, zero_add, ip_dvec_pow4 (hk_diffAt q hq)] at hd0
      have hfac : aK i (H q) * k_i q ^ 3 ≠ 0 := mul_ne_zero haK_ne (pow_ne_zero 3 (hk_ne q hq))
      have hfac_eq : aK i (H q) * k_i q ^ 3 *
          (4 * ipDvec (L D) k_i q * Dfun q + k_i q * ipDvec (L D) Dfun q) = 0 := by
        linear_combination hd0
      exact (mul_eq_zero.mp hfac_eq).resolve_left hfac
    have hkerD : ipDvec (L D) H =ᶠ[𝓝 q] 0 :=
      Filter.eventually_of_mem (hW₀_open.mem_nhds hq) fun q' hq' => hker_L q' hq' D
    have hrow0 : ipDvec (L D) (fun q' => -ipDvec Z H q') q =
        (-ipDvec Z (γ D) q) • (-ipDvec Z H q) +
        (if D = 0 then (1 : ℂ) else 0) • ipDvec (Ef (0, 0)) H q +
        (if D = 1 then (1 : ℂ) else 0) • ipDvec (Ef (1, 0)) H q := by
      rw [ip_dvec_neg, ip_dvec_of_ker_eq_lieBr (fun c => hH_an c q hq) (hL_diffAt q hq D) (hZ_diffAt q) hkerD]
      unfold ipDvec; rw [hlie_L_Z q hq D, map_sub, map_neg, map_smul]
      have hD_cases : D = 0 ∨ D = 1 := by fin_cases D <;> simp
      rcases hD_cases with rfl | rfl
      · rw [ip_ite_spin_00, ip_ite_spin_01, one_smul, zero_smul, add_zero, neg_smul, smul_neg]; abel
      · rw [ip_ite_spin_10, ip_ite_spin_11, zero_smul, add_zero, one_smul, neg_smul, smul_neg]; abel
    have hX_to_Z : ∀ E : SpinIndex, ipDvec (X E) H q = (-γ E q) • ipDvec Z H q := by
      intro E; have hk := hker_L q hq E; unfold ipDvec at hk ⊢
      change fderiv ℂ H q (X E q + γ E q • Z q) = 0 at hk
      rw [map_add, map_smul] at hk; rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hk
    let αXD : SpinConnectionAlgebra.SpinMatrix := q.2 • α q.1 (D, 0) - α q.1 (D, 1)
    let βXD : SpinConnectionAlgebra.SpinMatrix := q.2 • β q.1 (D, 0) - β q.1 (D, 1)
    let ωXD : Matrix Index Index ℂ := q.2 • ω q.1 (D, 0) - ω q.1 (D, 1)
    have hωXD_dec : ωXD = SpinConnectionAlgebra.tensorSum αXD βXD := by
      have h0 := (hDecomp q.1 (hW₀_mem q hq) (D, 0)).2.2
      have h1 := (hDecomp q.1 (hW₀_mem q hq) (D, 1)).2.2
      ext ⟨a1, a2⟩ ⟨b1, b2⟩
      have e0 := congrFun (congrFun h0 (a1, a2)) (b1, b2)
      have e1 := congrFun (congrFun h1 (a1, a2)) (b1, b2)
      simp only [ωXD, αXD, βXD, SpinConnectionAlgebra.tensorSum, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul] at e0 e1 ⊢
      rw [e0, e1]; ring
    have hαXD_tr : αXD 0 0 + αXD 1 1 = 0 := by
      have h0 := (hDecomp q.1 (hW₀_mem q hq) (D, 0)).1
      have h1 := (hDecomp q.1 (hW₀_mem q hq) (D, 1)).1
      unfold SpinConnectionAlgebra.TraceFree at h0 h1
      rw [Fin.sum_univ_two] at h0 h1
      simp only [αXD, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination q.2 * h0 - h1
    have hlB_βXD : ipLB βXD q.2 = L_X D q := by
      simp only [L_X, L_Ef, ipLB, βXD, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hrowB : ∀ B : SpinIndex, ∃ sB : ℂ,
        ipDvec (L D) (ipDvec (Ef (B, 0)) H) q =
          (αXD 0 B - (if B = 0 then L_X D q else 0) + (if D = 0 then G_Ef (B, 0) q else 0)) •
            ipDvec (Ef (0, 0)) H q +
          (αXD 1 B - (if B = 1 then L_X D q else 0) + (if D = 1 then G_Ef (B, 0) q else 0)) •
            ipDvec (Ef (1, 0)) H q +
          sB • (-ipDvec Z H q) := by
      intro B
      have hbr : ipLieBr (L D) (Ef (B, 0)) q =
          (∑ c : Index, ωXD c (B, 0) • Ef c q) -
          (∑ c : Index, (q.2 * ω q.1 (B, 0) c (D, 0) - ω q.1 (B, 0) c (D, 1)) • Ef c q) -
          ipDvec (Ef (B, 0)) (γ D) q • Z q := by
        change ipLieBr (fun q' => X D q' + γ D q' • Z q') (Ef (B, 0)) q = _
        rw [ip_lieBr_add_left (hX_diffAt q hq D) ((hγ_diffAt q hq D).fun_smul (hZ_diffAt q)),
          ip_lieBr_smul_left (hγ_diffAt q hq D) (hZ_diffAt q),
          hlie_Z_Ef q hq (B, 0), smul_zero, zero_sub, hlie_X_Ef q hq D (B, 0)]
        have hsp : (∑ c : Index,
            (q.2 * (ω q.1 (D, 0) c (B, 0) - ω q.1 (B, 0) c (D, 0)) -
              (ω q.1 (D, 1) c (B, 0) - ω q.1 (B, 0) c (D, 1))) • Ef c q) =
            (∑ c : Index, ωXD c (B, 0) • Ef c q) -
            (∑ c : Index, (q.2 * ω q.1 (B, 0) c (D, 0) - ω q.1 (B, 0) c (D, 1)) • Ef c q) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro c _
          rw [← sub_smul]; congr 1
          simp only [ωXD, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hsp]; abel
      have hdeB := hDecomp q.1 (hW₀_mem q hq) (B, 0)
      rw [ip_omega_action_Ef0 (fun c => Ef c q) hωXD_dec B q.2,
        ip_omega_action_X (fun c => Ef c q) hdeB.2.1 hdeB.2.2 D q.2] at hbr
      dsimp only at hbr
      rw [hlB_βXD, Fin.sum_univ_two, Fin.sum_univ_two] at hbr
      have hX_eval : ∀ E : SpinIndex,
          q.2 • fderiv ℂ H q (Ef (E, 0) q) - fderiv ℂ H q (Ef (E, 1) q) = (-γ E q) • ipDvec Z H q := by
        intro E; rw [← map_smul, ← map_sub]; exact hX_to_Z E
      refine ⟨βXD 1 0 * (-γ B q) + α q.1 (B, 0) 0 D * (-γ 0 q) +
        α q.1 (B, 0) 1 D * (-γ 1 q) + L_Ef (B, 0) q * (-γ D q) +
        ipDvec (Ef (B, 0)) (γ D) q, ?_⟩
      rw [ip_dvec_of_ker_eq_lieBr (fun c => hH_an c q hq) (hL_diffAt q hq D) (hEf_diffAt q hq (B, 0)) hkerD]
      have happly : ipDvec (ipLieBr (L D) (Ef (B, 0))) H q = fderiv ℂ H q (ipLieBr (L D) (Ef (B, 0)) q) := rfl
      rw [happly, hbr]
      simp only [map_sub, map_add, map_smul]
      rw [hX_eval 0, hX_eval 1, hX_eval B, hX_eval D]
      have hB_cases : B = 0 ∨ B = 1 := by fin_cases B <;> simp
      have hD_cases : D = 0 ∨ D = 1 := by fin_cases D <;> simp
      rcases hB_cases with rfl | rfl <;> rcases hD_cases with rfl | rfl
      · rw [ip_ite_spin_00, ip_ite_spin_00, ip_ite_spin_01, ip_ite_spin_01, sub_zero, add_zero]
        dsimp only [ipDvec, L_Ef, G_Ef]; simp only [sub_smul, add_smul, smul_neg, smul_smul]; abel
      · rw [ip_ite_spin_00, ip_ite_spin_10, ip_ite_spin_01, ip_ite_spin_11, sub_zero, add_zero]
        dsimp only [ipDvec, L_Ef, G_Ef]; simp only [sub_smul, add_smul, smul_neg, smul_smul]; abel
      · rw [ip_ite_spin_10, ip_ite_spin_00, ip_ite_spin_11, ip_ite_spin_01, sub_zero, add_zero]
        dsimp only [ipDvec, L_Ef, G_Ef]; simp only [sub_smul, add_smul, smul_neg, smul_smul]; abel
      · rw [ip_ite_spin_10, ip_ite_spin_10, ip_ite_spin_11, ip_ite_spin_11, sub_zero, add_zero]
        dsimp only [ipDvec, L_Ef, G_Ef]; simp only [sub_smul, add_smul, smul_neg, smul_smul]; abel
    obtain ⟨s0, hs0⟩ := hrowB 0
    obtain ⟨s1, hs1⟩ := hrowB 1
    have hdD : ipDvec (L D) Dfun q = (-4 * L_X D q) * Dfun q := by
      have hm0 := (ip_dvec_vec3_diffAt (fun c => hH_an c q hq) (hZ_diffAt q)).fun_neg
      have hm1 := ip_dvec_vec3_diffAt (fun c => hH_an c q hq) (hEf_diffAt q hq (0, 0))
      have hm2 := ip_dvec_vec3_diffAt (fun c => hH_an c q hq) (hEf_diffAt q hq (1, 0))
      change ipDvec (L D) (fun q' => ipDet3 (-ipDvec Z H q') (ipDvec (Ef (0, 0)) H q') (ipDvec (Ef (1, 0)) H q')) q = _
      rw [ip_dvec_det3 hm0 hm1 hm2, hrow0, hs0, hs1]
      rw [ip_det3_trace_rows (-ipDvec Z H q) (ipDvec (Ef (0, 0)) H q) (ipDvec (Ef (1, 0)) H q)]
      change _ = (-4 * L_X D q) * ipDet3 (-ipDvec Z H q) (ipDvec (Ef (0, 0)) H q) (ipDvec (Ef (1, 0)) H q)
      congr 1; rw [hdvec_Z_γ q hq D]
      have hD_cases : D = 0 ∨ D = 1 := by fin_cases D <;> simp
      rcases hD_cases with rfl | rfl
      · rw [ip_ite_spin_00, ip_ite_spin_00, ip_ite_spin_11, ip_ite_spin_01]; linear_combination hαXD_tr
      · rw [ip_ite_spin_00, ip_ite_spin_10, ip_ite_spin_11, ip_ite_spin_11]; linear_combination hαXD_tr
    rw [hdD] at hdiff_prod
    have hEq : 4 * Dfun q * (ipDvec (L D) k_i q - L_X D q * k_i q) = 0 := by
      linear_combination hdiff_prod
    exact sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_left (mul_ne_zero (by norm_num) hD_ne))
  -- STEP 3: `k_i q ^ 2 * τ i (H q) (ipDvec (Ef a) H q) = G_Ef a q`
  let T : (IP → IP) → IP → ℂ := fun V q => τ i (H q) (ipDvec V H q)
  have hT_Ef0 : ∀ q ∈ W₀, ∀ D : SpinIndex, k_i q ^ 2 * T (Ef (D, 0)) q = G_Ef (D, 0) q := by
    intro q hq D
    have hkerD : ipDvec (L D) H =ᶠ[𝓝 q] 0 :=
      Filter.eventually_of_mem (hW₀_open.mem_nhds hq) fun q' hq' => hker_L q' hq' D
    have hτ_at : DifferentiableAt ℂ (τ i) (H q) :=
      (hτ_diff i).differentiableAt ((hAtlas.1 i).mem_nhds (hInU q hq).2)
    have hlie := ip_pullback_oneform_lie (fun c => hH_an c q hq) hτ_at (hL_diffAt q hq D) (hZ_diffAt q) hkerD
    have hτH : DifferentiableAt ℂ (fun q' => τ i (H q')) q := hτ_at.comp q (hH_diffAt q hq)
    have hTZ_diff : DifferentiableAt ℂ (T Z) q :=
      hτH.clm_apply (ip_dvec_vec3_diffAt (fun c => hH_an c q hq) (hZ_diffAt q))
    have hLHS : k_i q ^ 2 * ipDvec (L D) (T Z) q = 2 * L_X D q := by
      have hconst : (fun q' => k_i q' ^ 2 * T Z q') =ᶠ[𝓝 q] (fun _ => (-1 : ℂ)) :=
        Filter.eventually_of_mem (hW₀_open.mem_nhds hq) hcentral
      have hd0 : ipDvec (L D) (fun q' => k_i q' ^ 2 * T Z q') q = 0 := by
        rw [ip_dvec_congr_nhds hconst, ip_dvec_const]
      rw [ip_dvec_mul ((hk_diffAt q hq).fun_pow 2) hTZ_diff, ip_dvec_pow2 (hk_diffAt q hq),
        hdvec_L_k q hq D] at hd0
      have hc := hcentral q hq
      linear_combination hd0 - 2 * L_X D q * hc
    have hRHS : k_i q ^ 2 * ipDvec (L D) (T Z) q =
        -(k_i q ^ 2 * T (Ef (D, 0)) q) + G_Ef (D, 0) q + 2 * L_X D q := by
      change k_i q ^ 2 * ipDvec (L D) (fun q' => τ i (H q') (ipDvec Z H q')) q = _
      rw [hlie]; unfold ipDvec
      rw [hlie_L_Z q hq D, map_sub, map_neg, map_smul, map_sub, map_neg, map_smul, smul_eq_mul]
      change k_i q ^ 2 * (-T (Ef (D, 0)) q - ipDvec Z (γ D) q * T Z q) = _
      have hc := hcentral q hq; rw [hdvec_Z_γ q hq D]
      linear_combination -(G_Ef (D, 0) q + 2 * L_X D q) * hc
    linear_combination hRHS - hLHS
  have hT_Ef : ∀ q ∈ W₀, ∀ a : Index, k_i q ^ 2 * T (Ef a) q = G_Ef a q := by
    intro q hq ⟨D, a'⟩
    revert a'; apply ip_fin2_cases
    · exact hT_Ef0 q hq D
    · have hk0 : T (L D) q = 0 := by dsimp only [T]; rw [hker_L q hq D, map_zero]
      have hexp : T (L D) q = q.2 * T (Ef (D, 0)) q - T (Ef (D, 1)) q + γ D q * T Z q := by
        dsimp only [T, ipDvec]
        change τ i (H q) (fderiv ℂ H q (q.2 • Ef (D, 0) q - Ef (D, 1) q + γ D q • Z q)) = _
        simp only [map_add, map_sub, map_smul, smul_eq_mul]
      rw [hexp, hγ_eq q hq D] at hk0
      have hc := hcentral q hq; have h0 := hT_Ef0 q hq D; dsimp only [G_X] at hk0
      linear_combination -k_i q ^ 2 * hk0 + q.2 * h0 + (q.2 * G_Ef (D, 0) q - G_Ef (D, 1) q) * hc
  -- Translate to `alphaField`, `alphaLineAlpha`, `alphaThetaForm` at `p₀`
  have hB_space : ∀ C : SpinIndex,
      primedSpinConnDir g₀ E₀ p₀.1 (alphaSpaceVec E₀ false C p₀) =
        -(p₀.2 • β p₀.1 (C, 0) - β p₀.1 (C, 1)) := by
    intro C
    rw [ip_alphaSpaceVec_false_eq,
      show -(p₀.2 • (fun m => E₀ p₀.1 m (C, 0)) - fun m => E₀ p₀.1 m (C, 1)) =
        (-1 : ℂ) • (p₀.2 • (fun m => E₀ p₀.1 m (C, 0)) - fun m => E₀ p₀.1 m (C, 1)) from by
        rw [neg_one_smul],
      ip_primedSpinConnDir_smul, ip_primedSpinConnDir_sub, ip_primedSpinConnDir_smul,
      hβ_eq p₀.1 hx₀ (C, 0), hβ_eq p₀.1 hx₀ (C, 1), neg_one_smul]
  have halphaField_eq : ∀ C : SpinIndex, alphaField g₀ E₀ false C p₀ = -L C p₀ := by
    intro C
    refine Prod.ext ?_ ?_
    · simp only [alphaField, alphaHorizLift, L, X, Ef, Z, Prod.fst_neg, Prod.fst_add,
        Prod.smul_fst, Prod.fst_sub, smul_zero, add_zero]
      exact ip_alphaSpaceVec_false_eq E₀ C p₀
    · simp only [alphaField, alphaHorizLift, L, X, Ef, Z, Bool.false_eq_true, ↓reduceIte,
        one_mul, Prod.snd_neg, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, sub_zero,
        smul_eq_mul, mul_one, hγ_eq p₀ hp₀W₀ C]
      rw [hB_space C, show -(p₀.2 • β p₀.1 (C, 0) - β p₀.1 (C, 1)) =
        (-1 : ℂ) • (p₀.2 • β p₀.1 (C, 0) - β p₀.1 (C, 1)) from (neg_one_smul _ _).symm,
        ip_alphaSpinQuad_smul, ip_alphaSpinQuad_sub, ip_alphaSpinQuad_smul,
        ip_alphaSpinQuad_eq_gB _ (hDecomp p₀.1 hx₀ (C, 0)).2.1,
        ip_alphaSpinQuad_eq_gB _ (hDecomp p₀.1 hx₀ (C, 1)).2.1]
      dsimp only [G_X, G_Ef]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro C
    rw [halphaField_eq C, map_neg]
    have hk := hker_L p₀ hp₀W₀ C
    unfold ipDvec at hk; rw [hk, neg_zero]
  · intro C
    rw [halphaField_eq C, map_neg, hB_space C,
      show -(p₀.2 • β p₀.1 (C, 0) - β p₀.1 (C, 1)) =
        (-1 : ℂ) • (p₀.2 • β p₀.1 (C, 0) - β p₀.1 (C, 1)) from (neg_one_smul _ _).symm,
      ip_alphaLineAlpha_smul, ip_alphaLineAlpha_sub, ip_alphaLineAlpha_smul,
      ip_alphaLineAlpha_eq_lB _ (hDecomp p₀.1 hx₀ (C, 0)).2.1,
      ip_alphaLineAlpha_eq_lB _ (hDecomp p₀.1 hx₀ (C, 1)).2.1]
    have hdk := hdvec_L_k p₀ hp₀W₀ C
    unfold ipDvec at hdk
    rw [hdk]
    dsimp only [L_X, L_Ef, k_i]; ring
  · intro W
    let c : Index → ℂ := (E₀ p₀.1)⁻¹.mulVec W.1
    have hW1 : W.1 = ∑ a : Index, c a • (fun m => E₀ p₀.1 m a) := by
      have h1 : (E₀ p₀.1).mulVec c = W.1 := by
        dsimp only [c]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hE₀_det p₀.1 hx₀)),
          Matrix.one_mulVec]
      funext m
      have hm := congrFun h1.symm m
      simpa only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using hm
    have hW_dec : W = W.2 • Z p₀ + ∑ a : Index, c a • Ef a p₀ := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sum, Z, Ef, smul_zero, zero_add]
        exact hW1
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, Z, Ef, smul_eq_mul, mul_one,
          mul_zero, Finset.sum_const_zero, add_zero]
    have hB_W : primedSpinConnDir g₀ E₀ p₀.1 W.1 = ∑ a : Index, c a • β p₀.1 a := by
      rw [hW1, ip_primedSpinConnDir_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [ip_primedSpinConnDir_smul, hβ_eq p₀.1 hx₀ a]
    conv_lhs => rw [hW_dec]
    rw [map_add, map_smul, map_sum, map_add, map_smul, map_sum, smul_eq_mul, mul_add]
    have hZ_term : k_i p₀ ^ 2 * (W.2 * τ i (H p₀) (fderiv ℂ H p₀ (Z p₀))) = -W.2 := by
      have hc := hcentral p₀ hp₀W₀; unfold ipDvec at hc
      linear_combination W.2 * hc
    have hEf_term : k_i p₀ ^ 2 * (∑ a : Index, τ i (H p₀) (fderiv ℂ H p₀ (c a • Ef a p₀))) =
        alphaSpinQuad (primedSpinConnDir g₀ E₀ p₀.1 W.1) false p₀.2 := by
      rw [hB_W, ip_alphaSpinQuad_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [map_smul, map_smul, smul_eq_mul, ip_alphaSpinQuad_smul,
        ip_alphaSpinQuad_eq_gB _ (hDecomp p₀.1 hx₀ a).2.1]
      have hTa := hT_Ef p₀ hp₀W₀ a
      dsimp only [T, ipDvec, G_Ef] at hTa
      linear_combination c a * hTa
    unfold alphaThetaForm
    simp only [Bool.false_eq_true, ↓reduceIte]
    change k_i p₀ ^ 2 * (W.2 * τ i (H p₀) (fderiv ℂ H p₀ (Z p₀))) +
      k_i p₀ ^ 2 * (∑ a : Index, τ i (H p₀) (fderiv ℂ H p₀ (c a • Ef a p₀))) =
      -W.2 + alphaSpinQuad (primedSpinConnDir g₀ E₀ p₀.1 W.1) false p₀.2
    rw [hZ_term, hEf_term]


/-! ### Part 5: Main Theorem -/

theorem S_7_1_ordinary_incidence_north_v1
    (hScale : T_7_1_holomorphic_scale_frame)
    (hFramed : T_7_1_framed_connection_curvature)
    (hOsgood : T_holo_osgood) :
    T_7_1_ordinary_incidence_north := by
  intro ι U O φ ℓ lam aK τ β_coc κ hU
  obtain ⟨r, g, E, u, k, hr, hHol, hg_an, hg_sym, hg0, hE_an, hE0, hE_orth, hAt, hk0,
    hk_diff, hu_diff⟩ := hScale hU
  have hFr := hFramed g E r hr hg_an hg_sym hE_an (fun x hx => (hE_orth x hx).2)
  dsimp only at hFr
  set ω : Point → Index → Matrix Index Index ℂ := fun x a =>
    (E x)⁻¹ * Matrix.of (fun m b =>
      (∑ p : Index, E x p a * coordPartial p (fun y => E y m b) x) +
        ∑ p : Index, ∑ q : Index,
          E x p a * connection g (ordinaryMetricInverse g) x p q m * E x q b)
  set α : Point → Index → SpinConnectionAlgebra.SpinMatrix := fun x a =>
    SpinConnectionAlgebra.alpha (ω x a)
  set β : Point → Index → SpinConnectionAlgebra.SpinMatrix := fun x a =>
    SpinConnectionAlgebra.beta (ω x a)
  have hE_det : ∀ x ∈ ball (0 : Point) r, (E x).det ≠ 0 := fun x hx => (hFr.1 x hx).2
  have hω_an : ∀ a i j : Index, AnalyticOnNhd ℂ (fun x => ω x a i j) (ball (0 : Point) r) := hFr.2.1
  have hβ_an : ∀ a p' q', AnalyticOnNhd ℂ (fun x => β x a p' q') (ball (0 : Point) r) := by
    intro a p' q' x hx
    change AnalyticAt ℂ (fun y => (1 / 2 : ℂ) * ∑ c : SpinIndex, ω y a (c, p') (c, q')) x
    exact analyticAt_const.fun_mul
      (Finset.analyticAt_fun_sum Finset.univ fun c _ => hω_an a (c, p') (c, q') x hx)
  have hDecomp : ∀ x ∈ ball (0 : Point) r, ∀ a : Index,
      SpinConnectionAlgebra.TraceFree (α x a) ∧
      SpinConnectionAlgebra.TraceFree (β x a) ∧
      ω x a = SpinConnectionAlgebra.tensorSum (α x a) (β x a) := fun x hx a =>
    ⟨(hFr.2.2.1 x hx a).2.1, (hFr.2.2.1 x hx a).2.2.1, (hFr.2.2.1 x hx a).2.2.2⟩
  have hBr := hFr.2.2.2.1
  have hβ_eq : ∀ x ∈ ball (0 : Point) r, ∀ a : Index,
      primedSpinConnDir g E x (fun m => E x m a) = β x a := fun x _ a =>
    ip_primedSpinConnDir_frame g E x a
  have hB_tr : ∀ x ∈ ball (0 : Point) r, ∀ v : Point,
      SpinConnectionAlgebra.TraceFree (primedSpinConnDir g E x v) := by
    intro x hx v
    let c : Index → ℂ := (E x)⁻¹.mulVec v
    have hv : v = ∑ a : Index, c a • (fun m => E x m a) := by
      have h1 : (E x).mulVec c = v := by
        dsimp only [c]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hE_det x hx)),
          Matrix.one_mulVec]
      funext m
      have hm := congrFun h1.symm m
      simpa only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm] using hm
    rw [hv, ip_primedSpinConnDir_sum]
    unfold SpinConnectionAlgebra.TraceFree
    simp only [Matrix.sum_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro a _
    rw [ip_primedSpinConnDir_smul, hβ_eq x hx a]
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hta := (hDecomp x hx a).2.1
    unfold SpinConnectionAlgebra.TraceFree at hta
    rw [hta, mul_zero]
  have hprimed_cont : ∀ (m : Index) (p' q' : SpinIndex) (x₀ : Point), x₀ ∈ ball (0 : Point) r →
      ContinuousAt (fun x => primedSpinConn g E x m p' q') x₀ := by
    intro m p' q' x₀ hx₀
    have heq : (fun x => primedSpinConn g E x m p' q') =ᶠ[𝓝 x₀]
        fun x => ∑ a : Index, (E x)⁻¹ a m * β x a p' q' := by
      filter_upwards [isOpen_ball.mem_nhds hx₀] with x hx
      have hEm : (Pi.single m (1 : ℂ) : Point) = ∑ a : Index, (E x)⁻¹ a m • (fun r' => E x r' a) := by
        have h1 : (E x).mulVec ((E x)⁻¹.mulVec (Pi.single m (1 : ℂ))) = Pi.single m (1 : ℂ) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hE_det x hx)),
            Matrix.one_mulVec]
        funext r'
        have hr' := congrFun h1.symm r'
        conv_rhs at hr' => rw [Matrix.mulVec, dotProduct]
        have hcol : ∀ a : Index, ((E x)⁻¹.mulVec (Pi.single m (1 : ℂ))) a = (E x)⁻¹ a m := fun a => by
          simp only [Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single m]
          · simp
          · intro b _ hbm; simp [Pi.single_eq_of_ne hbm]
          · intro h; exact absurd (Finset.mem_univ m) h
        simp_rw [hcol] at hr'
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hr'
      have hdir : primedSpinConnDir g E x (Pi.single m (1 : ℂ)) = primedSpinConn g E x m := by
        unfold primedSpinConnDir
        rw [Finset.sum_eq_single m]
        · simp
        · intro b _ hbm; simp [Pi.single_eq_of_ne hbm]
        · intro h; exact absurd (Finset.mem_univ m) h
      rw [← hdir, hEm, ip_primedSpinConnDir_sum]
      simp only [Matrix.sum_apply]
      apply Finset.sum_congr rfl; intro a _
      rw [ip_primedSpinConnDir_smul, hβ_eq x hx a, Matrix.smul_apply, smul_eq_mul]
    have hcont_rhs : ContinuousAt (fun x => ∑ a : Index, (E x)⁻¹ a m * β x a p' q') x₀ := by
      have han : AnalyticAt ℂ (fun x => ∑ a : Index, (E x)⁻¹ a m * β x a p' q') x₀ :=
        Finset.analyticAt_fun_sum Finset.univ fun a _ =>
          (AnalyticMatrixInverse.analyticAt_inverse_component E
            (fun r' s' => hE_an r' s' x₀ hx₀) (hE_det x₀ hx₀) a m).mul (hβ_an a p' q' x₀ hx₀)
      exact han.continuousAt
    exact hcont_rhs.congr heq.symm
  have hNorth : ∀ (p : IP) (i : ι), p.1 ∈ ball (0 : Point) r → AtlasInChart O (ℓ p.1 false p.2) i →
      (∀ C : SpinIndex,
        fderiv ℂ (fun q : IP => atlasCoord φ (ℓ q.1 false q.2) i) p (alphaField g E false C p) = 0) ∧
      (∀ C : SpinIndex,
        fderiv ℂ (fun q : IP => k q.1 false q.2 i) p (alphaField g E false C p) =
          alphaLineAlpha (primedSpinConnDir g E p.1 (alphaSpaceVec E false C p)) false p.2 *
            k p.1 false p.2 i) ∧
      (∀ W : IP,
        k p.1 false p.2 i ^ 2 *
          τ i (atlasCoord φ (ℓ p.1 false p.2) i)
            (fderiv ℂ (fun q : IP => atlasCoord φ (ℓ q.1 false q.2) i) p W) =
          alphaThetaForm g E false p W) :=
    fun p i hx hi => ip_north_identities hOsgood hU (hHol false) hE_an hE_det
      (fun x hx' => ⟨(hAt x hx').2.1, (hAt x hx').2.2.1, (hAt x hx').2.2.2⟩)
      (hk_diff false) (fun A => hu_diff A false) hβ_an hβ_eq hDecomp hBr hx hi
  exact ⟨r, g, E, u, k, hr, hHol, hg_an, hg_sym, hg0, hE_an, hE0, hE_orth, hAt, hk0,
    hk_diff, hu_diff, hB_tr, hprimed_cont, hNorth⟩

end ProjectiveTwistorEinsteinGerms.Cards
