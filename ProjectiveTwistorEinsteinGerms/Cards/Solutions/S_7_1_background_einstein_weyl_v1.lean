module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_background_einstein_weyl
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_holomorphic_scale_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_physical_scale_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_framed_connection_curvature
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_spin_curvature_algebra
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_exists_normal_isometric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_radial_frame_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualDoubleCovariantNaturality
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Solution for `T_7_1_background_einstein_weyl`

Proves Proposition 7.1 (parts a2 and b, manuscript L1326–1407) for any independent unlabeled
ordinary object `IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ` (arbitrary `Λ : ℂ`, including `Λ = 0`,
with no contactness hypothesis on `τ`) and any physical scale `g`:
1. Extracts a holomorphic calibrated physical-scale frame `(g₀, E₀, u, k)` on `Metric.ball 0 r₀`
   via `T_7_1_holomorphic_scale_frame` and its framed Levi-Civita connection `(ω, α, β)` via
   `T_7_1_framed_connection_curvature`.
2. Uses coordinate-free Fréchet calculus (`dvec`, `lieBr`) on `P = Point × ℂ` and `T_holo_osgood`
   to execute the 4-step incidence derivation:
   - `[L_0, L_1] ∈ ker dH` forces the horizontal lift coefficient `γ_C = Γ_β(X_C)`;
   - differentiating `aK · k⁴ · det(-∂_ζ H, ∂_{E_{00}} H, ∂_{E_{10}} H) = 1` along `L_C` gives
     `L_C(k) = Λ_β(X_C) · k`;
   - applying `pullback_oneform_lie` to `(L_C, Z)` determines `k² τ(dH(E_a)) = Γ_β(E_a)`;
   - applying `pullback_oneform_lie` to `(L_C, E_b)` gives the cubic primed spin-curvature
     vanishing identity at every `(x₀, ζ₀) ∈ Metric.ball 0 r₀ × ℂ`.
3. Applies `T_7_1_spin_curvature_algebra` (cubic vanishing, `SO(4, ℂ)` invariance, Schur's lemma,
   and negative-record vanishing on a marked normal ball via `T_4_1_exists_normal_isometric`,
   `T_4_1_radial_frame_exists`, `ActualDoubleCovariantNaturality.full_curvature_formula`, and
   `T_4_1_record_fixed_mark_invariant`), then transfers all conclusions from `g₀` to any physical
   scale `g` via `T_7_1_physical_scale_unique`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open ActualMetricCovariantSlotCommutator ActualCoordinateCalculus DirectionalDerivatives
open scoped Topology BigOperators Matrix

/-! ### Part 1: Coordinate-free Fréchet calculus on `P = Point × ℂ` -/

private abbrev P := Point × ℂ

private def dvec {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (V : P → P) (F : P → G) (p : P) : G :=
  fderiv ℂ F p (V p)

private def lieBr (V W : P → P) (p : P) : P :=
  fderiv ℂ W p (V p) - fderiv ℂ V p (W p)

private def det3 (v₀ v₁ v₂ : Fin 3 → ℂ) : ℂ :=
  (Matrix.of ![v₀, v₁, v₂]).det

private lemma fin2_cases_bg {Q : SpinIndex → Prop} (h0 : Q 0) (h1 : Q 1) : ∀ i : SpinIndex, Q i := by
  intro i; fin_cases i; exact h0; exact h1

private lemma ite_spin_00 {α : Type*} (a b : α) : (if (0 : SpinIndex) = 0 then a else b) = a := by simp
private lemma ite_spin_01 {α : Type*} (a b : α) : (if (0 : SpinIndex) = 1 then a else b) = b := by simp
private lemma ite_spin_10 {α : Type*} (a b : α) : (if (1 : SpinIndex) = 0 then a else b) = b := by simp
private lemma ite_spin_11 {α : Type*} (a b : α) : (if (1 : SpinIndex) = 1 then a else b) = a := by simp

private lemma dvec_add {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {V : P → P} {F₁ F₂ : P → G} {p : P}
    (h₁ : DifferentiableAt ℂ F₁ p) (h₂ : DifferentiableAt ℂ F₂ p) :
    dvec V (fun q => F₁ q + F₂ q) p = dvec V F₁ p + dvec V F₂ p := by
  unfold dvec
  rw [fderiv_fun_add h₁ h₂, add_apply]

private lemma dvec_sub {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {V : P → P} {F₁ F₂ : P → G} {p : P}
    (h₁ : DifferentiableAt ℂ F₁ p) (h₂ : DifferentiableAt ℂ F₂ p) :
    dvec V (fun q => F₁ q - F₂ q) p = dvec V F₁ p - dvec V F₂ p := by
  unfold dvec
  rw [fderiv_fun_sub h₁ h₂, sub_apply]

private lemma dvec_neg {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {V : P → P} {F : P → G} {p : P} :
    dvec V (fun q => -F q) p = -dvec V F p := by
  unfold dvec
  rw [fderiv_fun_neg, neg_apply]

private lemma dvec_const {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (V : P → P) (c : G) (p : P) :
    dvec V (fun _ => c) p = 0 := by
  unfold dvec
  rw [(hasFDerivAt_const c p).fderiv]
  rfl

private lemma dvec_mul {V : P → P} {f₁ f₂ : P → ℂ} {p : P}
    (h₁ : DifferentiableAt ℂ f₁ p) (h₂ : DifferentiableAt ℂ f₂ p) :
    dvec V (fun q => f₁ q * f₂ q) p = dvec V f₁ p * f₂ p + f₁ p * dvec V f₂ p := by
  unfold dvec
  rw [fderiv_fun_mul h₁ h₂]
  simp [mul_comm, add_comm]

private lemma dvec_pow2 {V : P → P} {f : P → ℂ} {p : P}
    (hf : DifferentiableAt ℂ f p) :
    dvec V (fun q => f q ^ 2) p = 2 * f p * dvec V f p := by
  have heq : (fun q => f q ^ 2) = (fun q => f q * f q) := funext fun q => sq (f q)
  rw [heq, dvec_mul hf hf]
  ring

private lemma dvec_pow4 {V : P → P} {f : P → ℂ} {p : P}
    (hf : DifferentiableAt ℂ f p) :
    dvec V (fun q => f q ^ 4) p = 4 * f p ^ 3 * dvec V f p := by
  have heq : (fun q => f q ^ 4) = (fun q => (f q ^ 2) * (f q ^ 2)) :=
    funext fun q => by ring
  have hf2 : DifferentiableAt ℂ (fun q => f q ^ 2) p := hf.fun_pow 2
  rw [heq, dvec_mul hf2 hf2, dvec_pow2 hf]
  ring

private lemma dvec_congr_nhds {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {V : P → P} {F₁ F₂ : P → G} {p : P}
    (h : F₁ =ᶠ[𝓝 p] F₂) : dvec V F₁ p = dvec V F₂ p := by
  unfold dvec
  rw [h.fderiv_eq (𝕜 := ℂ)]

private lemma dvec_zero_of_nhds {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {V : P → P} {F : P → G} {p : P}
    (h : F =ᶠ[𝓝 p] 0) : dvec V F p = 0 := by
  rw [dvec_congr_nhds h]
  exact dvec_const V 0 p

private lemma dvec_proj {n : ℕ} {V : P → P} {H : P → (Fin n → ℂ)} {p : P}
    (hH : DifferentiableAt ℂ H p) (c : Fin n) :
    dvec V (fun q => H q c) p = dvec V H p c := by
  unfold dvec
  have hcomp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) c).hasFDerivAt.comp
    p hH.hasFDerivAt
  exact congrArg (fun L : P →L[ℂ] ℂ => L (V p)) hcomp.fderiv

private lemma dvec_zero_comp {G₁ G₂ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℂ G₂]
    {L : P → P} {H : P → G₁} {Φ : G₁ → G₂} {p : P}
    (hH : DifferentiableAt ℂ H p) (hΦ : DifferentiableAt ℂ Φ (H p))
    (hLH : dvec L H p = 0) :
    dvec L (fun q => Φ (H q)) p = 0 := by
  unfold dvec at hLH
  change fderiv ℂ (Φ ∘ H) p (L p) = 0
  rw [(hΦ.hasFDerivAt.comp p hH.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hLH, map_zero]

private lemma dvec_comm_eq_lieBr_scalar {V W : P → P} {f : P → ℂ} {p : P}
    (hf : AnalyticAt ℂ f p) (hV : DifferentiableAt ℂ V p) (hW : DifferentiableAt ℂ W p) :
    dvec V (dvec W f) p - dvec W (dvec V f) p = dvec (lieBr V W) f p := by
  have h1 : dvec V (dvec W f) p =
      fderiv ℂ f p (fderiv ℂ W p (V p)) + fderiv ℂ (fderiv ℂ f) p (V p) (W p) := by
    change fderiv ℂ (fun q => fderiv ℂ f q (W q)) p (V p) = _
    rw [fderiv_clm_apply hf.fderiv.differentiableAt hW]
    simp
  have h2 : dvec W (dvec V f) p =
      fderiv ℂ f p (fderiv ℂ V p (W p)) + fderiv ℂ (fderiv ℂ f) p (W p) (V p) := by
    change fderiv ℂ (fun q => fderiv ℂ f q (V q)) p (W p) = _
    rw [fderiv_clm_apply hf.fderiv.differentiableAt hV]
    simp
  have hsym : fderiv ℂ (fderiv ℂ f) p (V p) (W p) = fderiv ℂ (fderiv ℂ f) p (W p) (V p) := by
    have hcomm := DirectionalDerivatives.directional_commute hf (V p) (W p)
    change fderiv ℂ (DirectionalDerivatives.directional (W p) f) p (V p) =
      fderiv ℂ (DirectionalDerivatives.directional (V p) f) p (W p) at hcomm
    rw [DirectionalDerivatives.fderiv_directional hf,
      DirectionalDerivatives.fderiv_directional hf] at hcomm
    exact hcomm
  rw [h1, h2, hsym]
  unfold dvec lieBr
  rw [map_sub]
  ring

private lemma dvec_vec3_diffAt {V : P → P} {H : P → (Fin 3 → ℂ)} {p : P}
    (hH : ∀ c : Fin 3, AnalyticAt ℂ (fun q => H q c) p) (hV : DifferentiableAt ℂ V p) :
    DifferentiableAt ℂ (dvec V H) p := by
  have hH_nhds : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ H q := by
    have ha : ∀ᶠ q in 𝓝 p, ∀ c : Fin 3, AnalyticAt ℂ (fun q' => H q' c) q :=
      eventually_all.mpr fun c => (hH c).eventually_analyticAt
    exact ha.mono fun q hq => differentiableAt_pi.mpr fun c => (hq c).differentiableAt
  refine differentiableAt_pi.mpr fun c => ?_
  have heq : (fun q => dvec V H q c) =ᶠ[𝓝 p] (fun q => dvec V (fun q' => H q' c) q) :=
    hH_nhds.mono fun q hq => (dvec_proj hq c).symm
  exact ((hH c).fderiv.differentiableAt.clm_apply hV).congr_of_eventuallyEq heq

private lemma dvec_comm_eq_lieBr_vec3 {V W : P → P} {H : P → (Fin 3 → ℂ)} {p : P}
    (hH : ∀ c : Fin 3, AnalyticAt ℂ (fun q => H q c) p)
    (hV : DifferentiableAt ℂ V p) (hW : DifferentiableAt ℂ W p) :
    dvec V (dvec W H) p - dvec W (dvec V H) p = dvec (lieBr V W) H p := by
  have hH_nhds : ∀ᶠ q in 𝓝 p, DifferentiableAt ℂ H q := by
    have ha : ∀ᶠ q in 𝓝 p, ∀ c : Fin 3, AnalyticAt ℂ (fun q' => H q' c) q :=
      eventually_all.mpr fun c => (hH c).eventually_analyticAt
    exact ha.mono fun q hq => differentiableAt_pi.mpr fun c => (hq c).differentiableAt
  have hHp : DifferentiableAt ℂ H p := hH_nhds.self_of_nhds
  have hVW : DifferentiableAt ℂ (dvec W H) p := dvec_vec3_diffAt hH hW
  have hWV : DifferentiableAt ℂ (dvec V H) p := dvec_vec3_diffAt hH hV
  funext c
  rw [Pi.sub_apply, ← dvec_proj hVW c, ← dvec_proj hWV c, ← dvec_proj hHp c]
  have heW : (fun q => dvec W H q c) =ᶠ[𝓝 p] (fun q => dvec W (fun q' => H q' c) q) :=
    hH_nhds.mono fun q hq => (dvec_proj hq c).symm
  have heV : (fun q => dvec V H q c) =ᶠ[𝓝 p] (fun q => dvec V (fun q' => H q' c) q) :=
    hH_nhds.mono fun q hq => (dvec_proj hq c).symm
  rw [dvec_congr_nhds heW, dvec_congr_nhds heV]
  exact dvec_comm_eq_lieBr_scalar (hH c) hV hW

private lemma dvec_of_ker_eq_lieBr {L V : P → P} {H : P → (Fin 3 → ℂ)} {p : P}
    (hH : ∀ c : Fin 3, AnalyticAt ℂ (fun q => H q c) p)
    (hL : DifferentiableAt ℂ L p) (hV : DifferentiableAt ℂ V p)
    (hker : dvec L H =ᶠ[𝓝 p] 0) :
    dvec L (dvec V H) p = dvec (lieBr L V) H p := by
  have hcomm := dvec_comm_eq_lieBr_vec3 hH hL hV
  have h0 : dvec V (dvec L H) p = 0 := dvec_zero_of_nhds hker
  rw [h0, sub_zero] at hcomm
  exact hcomm

private lemma pullback_oneform_lie {L V : P → P} {H : P → (Fin 3 → ℂ)}
    {τ₀ : (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {p : P}
    (hH : ∀ c : Fin 3, AnalyticAt ℂ (fun q => H q c) p)
    (hτ : DifferentiableAt ℂ τ₀ (H p))
    (hL : DifferentiableAt ℂ L p) (hV : DifferentiableAt ℂ V p)
    (hker : dvec L H =ᶠ[𝓝 p] 0) :
    dvec L (fun q => τ₀ (H q) (dvec V H q)) p = τ₀ (H p) (dvec (lieBr L V) H p) := by
  have hHp : DifferentiableAt ℂ H p := differentiableAt_pi.mpr fun c => (hH c).differentiableAt
  have hc : DifferentiableAt ℂ (fun q => τ₀ (H q)) p := hτ.comp p hHp
  have hu : DifferentiableAt ℂ (dvec V H) p := dvec_vec3_diffAt hH hV
  have hcomp_zero : fderiv ℂ (fun q => τ₀ (H q)) p (L p) = 0 :=
    dvec_zero_comp hHp hτ hker.self_of_nhds
  change fderiv ℂ (fun q => τ₀ (H q) (dvec V H q)) p (L p) = _
  rw [fderiv_clm_apply hc hu]
  simp only [add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, hcomp_zero, zero_apply, add_zero]
  exact congrArg (τ₀ (H p)) (dvec_of_ker_eq_lieBr hH hL hV hker)

private lemma differentiableAt_det3 {M₀ M₁ M₂ : P → (Fin 3 → ℂ)} {p : P}
    (h₀ : DifferentiableAt ℂ M₀ p) (h₁ : DifferentiableAt ℂ M₁ p)
    (h₂ : DifferentiableAt ℂ M₂ p) :
    DifferentiableAt ℂ (fun q => det3 (M₀ q) (M₁ q) (M₂ q)) p := by
  have hc0 : ∀ i : Fin 3, DifferentiableAt ℂ (fun q => M₀ q i) p :=
    fun i => (differentiableAt_pi.mp h₀) i
  have hc1 : ∀ i : Fin 3, DifferentiableAt ℂ (fun q => M₁ q i) p :=
    fun i => (differentiableAt_pi.mp h₁) i
  have hc2 : ∀ i : Fin 3, DifferentiableAt ℂ (fun q => M₂ q i) p :=
    fun i => (differentiableAt_pi.mp h₂) i
  have t : ∀ a b c : Fin 3, DifferentiableAt ℂ (fun q => M₀ q a * M₁ q b * M₂ q c) p :=
    fun a b c => ((hc0 a).fun_mul (hc1 b)).fun_mul (hc2 c)
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  exact (((((t 0 1 2).fun_sub (t 0 2 1)).fun_sub (t 1 0 2)).fun_add (t 1 2 0)).fun_add
    (t 2 0 1)).fun_sub (t 2 1 0)

private lemma dvec_det3 {V : P → P} {M₀ M₁ M₂ : P → (Fin 3 → ℂ)} {p : P}
    (h₀ : DifferentiableAt ℂ M₀ p) (h₁ : DifferentiableAt ℂ M₁ p)
    (h₂ : DifferentiableAt ℂ M₂ p) :
    dvec V (fun q => det3 (M₀ q) (M₁ q) (M₂ q)) p =
      det3 (dvec V M₀ p) (M₁ p) (M₂ p) +
      det3 (M₀ p) (dvec V M₁ p) (M₂ p) +
      det3 (M₀ p) (M₁ p) (dvec V M₂ p) := by
  have hc0 : ∀ i : Fin 3, DifferentiableAt ℂ (fun q => M₀ q i) p :=
    fun i => (differentiableAt_pi.mp h₀) i
  have hc1 : ∀ i : Fin 3, DifferentiableAt ℂ (fun q => M₁ q i) p :=
    fun i => (differentiableAt_pi.mp h₁) i
  have hc2 : ∀ i : Fin 3, DifferentiableAt ℂ (fun q => M₂ q i) p :=
    fun i => (differentiableAt_pi.mp h₂) i
  have htriple : ∀ (a b c : Fin 3),
      dvec V (fun q => M₀ q a * M₁ q b * M₂ q c) p =
        dvec V M₀ p a * M₁ p b * M₂ p c +
        M₀ p a * dvec V M₁ p b * M₂ p c +
        M₀ p a * M₁ p b * dvec V M₂ p c := by
    intro a b c
    rw [dvec_mul ((hc0 a).fun_mul (hc1 b)) (hc2 c), dvec_mul (hc0 a) (hc1 b),
      dvec_proj h₀ a, dvec_proj h₁ b, dvec_proj h₂ c]
    ring
  have hdet_eq : (fun q => det3 (M₀ q) (M₁ q) (M₂ q)) = fun q =>
      ((M₀ q 0 * M₁ q 1 * M₂ q 2 - M₀ q 0 * M₁ q 2 * M₂ q 1) -
        (M₀ q 1 * M₁ q 0 * M₂ q 2 - M₀ q 1 * M₁ q 2 * M₂ q 0)) +
      (M₀ q 2 * M₁ q 0 * M₂ q 1 - M₀ q 2 * M₁ q 1 * M₂ q 0) := by
    funext q
    simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  rw [hdet_eq]
  have hd_t : ∀ a b c : Fin 3, DifferentiableAt ℂ (fun q => M₀ q a * M₁ q b * M₂ q c) p :=
    fun a b c => ((hc0 a).fun_mul (hc1 b)).fun_mul (hc2 c)
  rw [dvec_add (((hd_t 0 1 2).fun_sub (hd_t 0 2 1)).fun_sub ((hd_t 1 0 2).fun_sub (hd_t 1 2 0)))
        ((hd_t 2 0 1).fun_sub (hd_t 2 1 0)),
      dvec_sub ((hd_t 0 1 2).fun_sub (hd_t 0 2 1)) ((hd_t 1 0 2).fun_sub (hd_t 1 2 0)),
      dvec_sub (hd_t 0 1 2) (hd_t 0 2 1),
      dvec_sub (hd_t 1 0 2) (hd_t 1 2 0),
      dvec_sub (hd_t 2 0 1) (hd_t 2 1 0),
      htriple 0 1 2, htriple 0 2 1, htriple 1 0 2, htriple 1 2 0, htriple 2 0 1, htriple 2 1 0]
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

private lemma det3_neg_first (v₀ v₁ v₂ : Fin 3 → ℂ) :
    det3 (-v₀) v₁ v₂ = -det3 v₀ v₁ v₂ := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.neg_apply]
  ring

private lemma det3_smul_first (s : ℂ) (v₀ v₁ v₂ : Fin 3 → ℂ) :
    det3 (s • v₀) v₁ v₂ = s * det3 v₀ v₁ v₂ := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Pi.smul_apply, smul_eq_mul]
  ring

private lemma det3_shear (v₀ v₁ v₂ : Fin 3 → ℂ) (t₁ t₂ : ℂ) :
    det3 (-v₀) (v₁ + t₁ • v₀) (v₂ + t₂ • v₀) = det3 (-v₀) v₁ v₂ := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma det3_lin_zero_extract {v₀ v₁ v₂ : Fin 3 → ℂ} {c₀ c₁ c₂ : ℂ}
    (hden : det3 v₀ v₁ v₂ ≠ 0)
    (hsum : c₀ • v₀ + c₁ • v₁ + c₂ • v₂ = 0) : c₁ = 0 ∧ c₂ = 0 := by
  have h1 : c₁ * det3 v₀ v₁ v₂ = det3 v₀ (c₀ • v₀ + c₁ • v₁ + c₂ • v₂) v₂ := by
    simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : c₂ * det3 v₀ v₁ v₂ = det3 v₀ v₁ (c₀ • v₀ + c₁ • v₁ + c₂ • v₂) := by
    simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum] at h1 h2
  have hz1 : det3 v₀ 0 v₂ = 0 := by
    simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply]
    ring
  have hz2 : det3 v₀ v₁ 0 = 0 := by
    simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply]
    ring
  rw [hz1] at h1; rw [hz2] at h2
  exact ⟨(mul_eq_zero.mp h1).resolve_right hden, (mul_eq_zero.mp h2).resolve_right hden⟩

private lemma det3_trace_rows (v₀ v₁ v₂ : Fin 3 → ℂ)
    (r00 r01 r02 a00 a10 s1 a01 a11 s2 : ℂ) :
    det3 (r00 • v₀ + r01 • v₁ + r02 • v₂) v₁ v₂ +
    det3 v₀ (a00 • v₁ + a10 • v₂ + s1 • v₀) v₂ +
    det3 v₀ v₁ (a01 • v₁ + a11 • v₂ + s2 • v₀) =
      (r00 + a00 + a11) * det3 v₀ v₁ v₂ := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma lieBr_add_left {V₁ V₂ W : P → P} {p : P}
    (h₁ : DifferentiableAt ℂ V₁ p) (h₂ : DifferentiableAt ℂ V₂ p) :
    lieBr (fun q => V₁ q + V₂ q) W p = lieBr V₁ W p + lieBr V₂ W p := by
  unfold lieBr
  rw [fderiv_fun_add h₁ h₂, add_apply, map_add]
  abel

private lemma lieBr_add_right {V W₁ W₂ : P → P} {p : P}
    (h₁ : DifferentiableAt ℂ W₁ p) (h₂ : DifferentiableAt ℂ W₂ p) :
    lieBr V (fun q => W₁ q + W₂ q) p = lieBr V W₁ p + lieBr V W₂ p := by
  unfold lieBr
  rw [fderiv_fun_add h₁ h₂, add_apply, map_add]
  abel

private lemma lieBr_sub_left {V₁ V₂ W : P → P} {p : P}
    (h₁ : DifferentiableAt ℂ V₁ p) (h₂ : DifferentiableAt ℂ V₂ p) :
    lieBr (fun q => V₁ q - V₂ q) W p = lieBr V₁ W p - lieBr V₂ W p := by
  unfold lieBr
  rw [fderiv_fun_sub h₁ h₂, sub_apply, map_sub]
  abel

private lemma lieBr_sub_right {V W₁ W₂ : P → P} {p : P}
    (h₁ : DifferentiableAt ℂ W₁ p) (h₂ : DifferentiableAt ℂ W₂ p) :
    lieBr V (fun q => W₁ q - W₂ q) p = lieBr V W₁ p - lieBr V W₂ p := by
  unfold lieBr
  rw [fderiv_fun_sub h₁ h₂, sub_apply, map_sub]
  abel

private lemma lieBr_smul_left {f : P → ℂ} {V W : P → P} {p : P}
    (hf : DifferentiableAt ℂ f p) (hV : DifferentiableAt ℂ V p) :
    lieBr (fun q => f q • V q) W p = f p • lieBr V W p - dvec W f p • V p := by
  unfold lieBr dvec
  rw [fderiv_fun_smul hf hV]
  simp only [map_smul, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_sub]
  abel

private lemma lieBr_smul_right {V W : P → P} {g : P → ℂ} {p : P}
    (hg : DifferentiableAt ℂ g p) (hW : DifferentiableAt ℂ W p) :
    lieBr V (fun q => g q • W q) p = g p • lieBr V W p + dvec V g p • W p := by
  unfold lieBr dvec
  rw [fderiv_fun_smul hg hW]
  simp only [map_smul, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_sub]
  abel

private lemma lieBr_self (V : P → P) (p : P) : lieBr V V p = 0 := sub_self _

/-! ### Part 2: Primed spin-connection algebra (`gB`, `lB`) -/

private def gB (M : SpinConnectionAlgebra.SpinMatrix) (ζ : ℂ) : ℂ :=
  M 0 1 - 2 * ζ * M 0 0 - ζ ^ 2 * M 1 0

private def lB (M : SpinConnectionAlgebra.SpinMatrix) (ζ : ℂ) : ℂ :=
  -(M 0 0 + ζ * M 1 0)

private lemma traceFree_11 {M : SpinConnectionAlgebra.SpinMatrix}
    (h : SpinConnectionAlgebra.TraceFree M) : M 1 1 = -M 0 0 := by
  unfold SpinConnectionAlgebra.TraceFree at h
  rw [Fin.sum_univ_two] at h
  linear_combination h

private lemma gB_comm_traceFree {M₁ M₂ : SpinConnectionAlgebra.SpinMatrix}
    (h₁ : SpinConnectionAlgebra.TraceFree M₁) (h₂ : SpinConnectionAlgebra.TraceFree M₂) (ζ : ℂ) :
    2 * gB M₁ ζ * lB M₂ ζ - 2 * lB M₁ ζ * gB M₂ ζ = gB (M₁ * M₂ - M₂ * M₁) ζ := by
  have ht1 : M₁ 1 1 = -M₁ 0 0 := traceFree_11 h₁
  have ht2 : M₂ 1 1 = -M₂ 0 0 := traceFree_11 h₂
  simp only [gB, lB, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, ht1, ht2]
  ring

private lemma lincomb4_eq {W : Type*} [AddCommGroup W] [Module ℂ W] (v : Index → W)
    {a00 a01 a10 a11 b00 b01 b10 b11 : ℂ}
    (h00 : a00 = b00) (h01 : a01 = b01) (h10 : a10 = b10) (h11 : a11 = b11) :
    a00 • v (0, 0) + a01 • v (0, 1) + a10 • v (1, 0) + a11 • v (1, 1) =
    b00 • v (0, 0) + b01 • v (0, 1) + b10 • v (1, 0) + b11 • v (1, 1) := by
  rw [h00, h01, h10, h11]

private lemma omega_action_X {W : Type*} [AddCommGroup W] [Module ℂ W]
    (v : Index → W) {ω_mat : Matrix Index Index ℂ}
    {α_mat β_mat : SpinConnectionAlgebra.SpinMatrix}
    (hβ : SpinConnectionAlgebra.TraceFree β_mat)
    (hsum : ω_mat = SpinConnectionAlgebra.tensorSum α_mat β_mat)
    (B : SpinIndex) (ζ : ℂ) :
    let xv : SpinIndex → W := fun D => ζ • v (D, 0) - v (D, 1)
    (∑ c : Index, (ζ * ω_mat c (B, 0) - ω_mat c (B, 1)) • v c) =
      (∑ D : SpinIndex, α_mat D B • xv D) + lB β_mat ζ • xv B - gB β_mat ζ • v (B, 0) := by
  have hβ11 : β_mat 1 1 = -β_mat 0 0 := traceFree_11 hβ
  revert B
  apply fin2_cases_bg
  · intro xv
    have hL : (∑ c : Index, (ζ * ω_mat c (0, 0) - ω_mat c (0, 1)) • v c) =
        (ζ * ω_mat (0, 0) (0, 0) - ω_mat (0, 0) (0, 1)) • v (0, 0) +
        (ζ * ω_mat (0, 1) (0, 0) - ω_mat (0, 1) (0, 1)) • v (0, 1) +
        (ζ * ω_mat (1, 0) (0, 0) - ω_mat (1, 0) (0, 1)) • v (1, 0) +
        (ζ * ω_mat (1, 1) (0, 0) - ω_mat (1, 1) (0, 1)) • v (1, 1) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; abel
    have hR : (∑ D : SpinIndex, α_mat D 0 • xv D) + lB β_mat ζ • xv 0 - gB β_mat ζ • v (0, 0) =
        (α_mat 0 0 * ζ + lB β_mat ζ * ζ - gB β_mat ζ) • v (0, 0) +
        (-(α_mat 0 0 + lB β_mat ζ)) • v (0, 1) +
        (α_mat 1 0 * ζ) • v (1, 0) +
        (-α_mat 1 0) • v (1, 1) := by
      rw [Fin.sum_univ_two]
      simp only [xv, smul_sub, smul_smul, sub_smul, add_smul, neg_smul]; abel
    rw [hL, hR]
    apply lincomb4_eq v <;>
      (rw [hsum]; norm_num [SpinConnectionAlgebra.tensorSum, lB, gB, hβ11]; try ring)
  · intro xv
    have hL : (∑ c : Index, (ζ * ω_mat c (1, 0) - ω_mat c (1, 1)) • v c) =
        (ζ * ω_mat (0, 0) (1, 0) - ω_mat (0, 0) (1, 1)) • v (0, 0) +
        (ζ * ω_mat (0, 1) (1, 0) - ω_mat (0, 1) (1, 1)) • v (0, 1) +
        (ζ * ω_mat (1, 0) (1, 0) - ω_mat (1, 0) (1, 1)) • v (1, 0) +
        (ζ * ω_mat (1, 1) (1, 0) - ω_mat (1, 1) (1, 1)) • v (1, 1) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; abel
    have hR : (∑ D : SpinIndex, α_mat D 1 • xv D) + lB β_mat ζ • xv 1 - gB β_mat ζ • v (1, 0) =
        (α_mat 0 1 * ζ) • v (0, 0) +
        (-α_mat 0 1) • v (0, 1) +
        (α_mat 1 1 * ζ + lB β_mat ζ * ζ - gB β_mat ζ) • v (1, 0) +
        (-(α_mat 1 1 + lB β_mat ζ)) • v (1, 1) := by
      rw [Fin.sum_univ_two]
      simp only [xv, smul_sub, smul_smul, sub_smul, add_smul, neg_smul]; abel
    rw [hL, hR]
    apply lincomb4_eq v <;>
      (rw [hsum]; norm_num [SpinConnectionAlgebra.tensorSum, lB, gB, hβ11]; try ring)

private lemma omega_action_Ef0 {W : Type*} [AddCommGroup W] [Module ℂ W]
    (v : Index → W) {ω_mat : Matrix Index Index ℂ}
    {α_mat β_mat : SpinConnectionAlgebra.SpinMatrix}
    (hsum : ω_mat = SpinConnectionAlgebra.tensorSum α_mat β_mat)
    (B : SpinIndex) (ζ : ℂ) :
    let xv : SpinIndex → W := fun D => ζ • v (D, 0) - v (D, 1)
    (∑ c : Index, ω_mat c (B, 0) • v c) =
      (∑ D : SpinIndex, α_mat D B • v (D, 0)) - lB β_mat ζ • v (B, 0) - β_mat 1 0 • xv B := by
  revert B
  apply fin2_cases_bg
  · intro xv
    have hL : (∑ c : Index, ω_mat c (0, 0) • v c) =
        ω_mat (0, 0) (0, 0) • v (0, 0) + ω_mat (0, 1) (0, 0) • v (0, 1) +
        ω_mat (1, 0) (0, 0) • v (1, 0) + ω_mat (1, 1) (0, 0) • v (1, 1) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; abel
    have hR : (∑ D : SpinIndex, α_mat D 0 • v (D, 0)) - lB β_mat ζ • v (0, 0) - β_mat 1 0 • xv 0 =
        (α_mat 0 0 - lB β_mat ζ - β_mat 1 0 * ζ) • v (0, 0) +
        (β_mat 1 0) • v (0, 1) +
        (α_mat 1 0) • v (1, 0) +
        (0 : ℂ) • v (1, 1) := by
      rw [Fin.sum_univ_two]
      simp only [xv, smul_sub, smul_smul, sub_smul, zero_smul]; abel
    rw [hL, hR]
    apply lincomb4_eq v <;>
      (rw [hsum]; norm_num [SpinConnectionAlgebra.tensorSum, lB]; try ring)
  · intro xv
    have hL : (∑ c : Index, ω_mat c (1, 0) • v c) =
        ω_mat (0, 0) (1, 0) • v (0, 0) + ω_mat (0, 1) (1, 0) • v (0, 1) +
        ω_mat (1, 0) (1, 0) • v (1, 0) + ω_mat (1, 1) (1, 0) • v (1, 1) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; abel
    have hR : (∑ D : SpinIndex, α_mat D 1 • v (D, 0)) - lB β_mat ζ • v (1, 0) - β_mat 1 0 • xv 1 =
        (α_mat 0 1) • v (0, 0) +
        (0 : ℂ) • v (0, 1) +
        (α_mat 1 1 - lB β_mat ζ - β_mat 1 0 * ζ) • v (1, 0) +
        (β_mat 1 0) • v (1, 1) := by
      rw [Fin.sum_univ_two]
      simp only [xv, smul_sub, smul_smul, sub_smul, zero_smul]; abel
    rw [hL, hR]
    apply lincomb4_eq v <;>
      (rw [hsum]; norm_num [SpinConnectionAlgebra.tensorSum, lB]; try ring)

/-! ### Part 3: Local chart neighborhood and incidence cubic vanishing -/

private lemma open_chart_nbhd (hOsgood : T_holo_osgood)
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {r₀ : ℝ} (hAtlas : IsHoloAtlas 3 U O φ)
    (hHol : IsAtlasHolOn O φ (Metric.ball (0 : Point) r₀ ×ˢ Set.univ)
      (fun q : P => ℓ q.1 false q.2))
    {x₀ : Point} (hx₀ : x₀ ∈ Metric.ball (0 : Point) r₀) (ζ₀ : ℂ) :
    ∃ (i : ι) (W₀ : Set P),
      IsOpen W₀ ∧ (x₀, ζ₀) ∈ W₀ ∧ W₀ ⊆ Metric.ball (0 : Point) r₀ ×ˢ Set.univ ∧
      (∀ q ∈ W₀, AtlasInChart O (ℓ q.1 false q.2) i ∧
        atlasCoord φ (ℓ q.1 false q.2) i ∈ U i) ∧
      (∀ c : Fin 3, AnalyticOnNhd ℂ (fun q : P => atlasCoord φ (ℓ q.1 false q.2) i c) W₀) := by
  obtain ⟨i, hi_in, _⟩ := hHol (x₀, ζ₀) ⟨hx₀, Set.mem_univ _⟩
  obtain ⟨W₁, hW₁_sub, hW₁_open, hq₀W₁⟩ := mem_nhds_iff.mp hi_in
  let W₀ : Set P := W₁ ∩ (Metric.ball (0 : Point) r₀ ×ˢ Set.univ)
  have hW₀_open : IsOpen W₀ := hW₁_open.inter (Metric.isOpen_ball.prod isOpen_univ)
  have hq₀W₀ : (x₀, ζ₀) ∈ W₀ := ⟨hq₀W₁, hx₀, Set.mem_univ _⟩
  have hIn : ∀ q ∈ W₀, AtlasInChart O (ℓ q.1 false q.2) i := fun q hq => hW₁_sub hq.1
  have hInU : ∀ q ∈ W₀, atlasCoord φ (ℓ q.1 false q.2) i ∈ U i := fun q hq =>
    (hAtlas.2.1 i (ℓ q.1 false q.2).1).2
      (hAtlas.2.2.2.2.1 (ℓ q.1 false q.2).1 i (hIn q hq))
  have hDiffOn : DifferentiableOn ℂ (fun q : P => atlasCoord φ (ℓ q.1 false q.2) i) W₀ := by
    intro q hq
    obtain ⟨j, hj_in, hj_diff⟩ := hHol q hq.2
    have htrans : ∀ᶠ q' in 𝓝 q,
        atlasCoord φ (ℓ q'.1 false q'.2) i = φ j i (atlasCoord φ (ℓ q'.1 false q'.2) j) := by
      filter_upwards [hW₀_open.mem_nhds hq, hj_in] with q' hq' hq'j
      have hq'i : (ℓ q'.1 false q'.2).2 ∈ O (ℓ q'.1 false q'.2).1 i := hIn q' hq'
      have hji : φ (ℓ q'.1 false q'.2).1 j (ℓ q'.1 false q'.2).2 ∈ O j (ℓ q'.1 false q'.2).1 :=
        hAtlas.2.2.2.2.1 _ j hq'j
      have hback : φ j (ℓ q'.1 false q'.2).1 (φ (ℓ q'.1 false q'.2).1 j (ℓ q'.1 false q'.2).2) =
          (ℓ q'.1 false q'.2).2 := hAtlas.2.2.2.2.2.1 _ j _ hq'j
      have hcoc := hAtlas.2.2.2.2.2.2.1 j (ℓ q'.1 false q'.2).1 i
        (φ (ℓ q'.1 false q'.2).1 j (ℓ q'.1 false q'.2).2) hji (by rwa [hback])
      have hstep := hcoc.2
      rw [hback] at hstep
      exact hstep
    have hmem_ji : atlasCoord φ (ℓ q.1 false q.2) j ∈ O j i := by
      have hq'j := hj_in.self_of_nhds
      have hq'i := hIn q hq
      have hji : φ (ℓ q.1 false q.2).1 j (ℓ q.1 false q.2).2 ∈ O j (ℓ q.1 false q.2).1 :=
        hAtlas.2.2.2.2.1 _ j hq'j
      have hback : φ j (ℓ q.1 false q.2).1 (φ (ℓ q.1 false q.2).1 j (ℓ q.1 false q.2).2) =
          (ℓ q.1 false q.2).2 := hAtlas.2.2.2.2.2.1 _ j _ hq'j
      exact (hAtlas.2.2.2.2.2.2.1 j (ℓ q.1 false q.2).1 i _ hji (by rwa [hback])).1
    have hφ_diff : DifferentiableAt ℂ (φ j i) (atlasCoord φ (ℓ q.1 false q.2) j) :=
      (hAtlas.2.2.2.1 j i).differentiableAt ((hAtlas.2.1 j i).1.mem_nhds hmem_ji)
    exact ((hφ_diff.comp q hj_diff).congr_of_eventuallyEq htrans).differentiableWithinAt
  have hAn : ∀ c : Fin 3, AnalyticOnNhd ℂ (fun q : P => atlasCoord φ (ℓ q.1 false q.2) i c) W₀ := by
    intro c
    exact hOsgood P W₀ (fun q => atlasCoord φ (ℓ q.1 false q.2) i c) hW₀_open
      (fun q hq => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) c).differentiableAt.comp_differentiableWithinAt q (hDiffOn q hq)))
  exact ⟨i, W₀, hW₀_open, hq₀W₀, Set.inter_subset_right, fun q hq => ⟨hIn q hq, hInU q hq⟩, hAn⟩

private lemma dvec_Z_fst {f : Point → ℂ} {p : P} (hf : DifferentiableAt ℂ f p.1) :
    dvec (fun _ => ((0 : Point), (1 : ℂ))) (fun q : P => f q.1) p = 0 := by
  change fderiv ℂ (f ∘ Prod.fst) p ((0 : Point), (1 : ℂ)) = 0
  have hcomp := hf.hasFDerivAt.comp p (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt
  rw [hcomp.fderiv]
  simp

private lemma dvec_Z_snd (p : P) :
    dvec (fun _ => ((0 : Point), (1 : ℂ))) (fun q : P => q.2) p = 1 := by
  change fderiv ℂ (ContinuousLinearMap.snd ℂ Point ℂ) p ((0 : Point), (1 : ℂ)) = 1
  rw [(ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt.fderiv]
  rfl

private lemma dvec_base_fst {V : Point → Point} {f : Point → ℂ} {p : P}
    (hf : DifferentiableAt ℂ f p.1) :
    dvec (fun q : P => (V q.1, (0 : ℂ))) (fun q : P => f q.1) p =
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

private lemma dvec_base_snd (V : Point → Point) (p : P) :
    dvec (fun q : P => (V q.1, (0 : ℂ))) (fun q : P => q.2) p = 0 := by
  change fderiv ℂ (ContinuousLinearMap.snd ℂ Point ℂ) p (V p.1, (0 : ℂ)) = 0
  rw [(ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt.fderiv]
  rfl

private lemma incidence_cubic_vanishing (hOsgood : T_holo_osgood)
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
    (hHol : IsAtlasHolOn O φ (Metric.ball (0 : Point) r₀ ×ˢ Set.univ)
      (fun q : P => ℓ q.1 false q.2))
    (hE₀_an : ∀ i j, AnalyticOnNhd ℂ (fun x => E₀ x i j) (Metric.ball (0 : Point) r₀))
    (hAt : ∀ x ∈ Metric.ball (0 : Point) r₀,
      IsOrdinaryMarking O φ (fun y => ℓ (x + (E₀ x).mulVec y)) (u x) ∧
      IsLineCentralCalibration O φ lam τ (ℓ x) (k x) ∧
      IsOrdinaryRootCalibration O φ (fun y => ℓ (x + (E₀ x).mulVec y)) aK (k x) (u x))
    (hk_diff : ∀ i, DifferentiableOn ℂ (fun p : P => k p.1 false p.2 i)
      {p : P | p.1 ∈ Metric.ball (0 : Point) r₀ ∧ AtlasInChart O (ℓ p.1 false p.2) i})
    (hu_diff : ∀ A i, DifferentiableOn ℂ (fun p : P => u p.1 A false p.2 i)
      {p : P | p.1 ∈ Metric.ball (0 : Point) r₀ ∧ AtlasInChart O (ℓ p.1 false p.2) i})
    (hβ_an : ∀ a p' q', AnalyticOnNhd ℂ (fun x => β x a p' q') (Metric.ball (0 : Point) r₀))
    (hDecomp : ∀ x ∈ Metric.ball (0 : Point) r₀, ∀ a : Index,
      SpinConnectionAlgebra.TraceFree (α x a) ∧
      SpinConnectionAlgebra.TraceFree (β x a) ∧
      ω x a = SpinConnectionAlgebra.tensorSum (α x a) (β x a))
    (hBr : ∀ x ∈ Metric.ball (0 : Point) r₀, ∀ a b m : Index,
      (∑ p : Index, E₀ x p a * coordPartial p (fun y => E₀ y m b) x) -
        (∑ p : Index, E₀ x p b * coordPartial p (fun y => E₀ y m a) x) =
        ∑ c : Index, (ω x a c b - ω x b c a) * E₀ x m c)
    (hBetaCurv : ∀ x ∈ Metric.ball (0 : Point) r₀, ∀ a b : Index, ∀ p' q' : SpinIndex,
      (∑ s : Index, E₀ x s a * coordPartial s (fun y => β y b p' q') x) -
        (∑ s : Index, E₀ x s b * coordPartial s (fun y => β y a p' q') x) +
        (β x a * β x b - β x b * β x a) p' q' -
        ∑ c : Index, (ω x a c b - ω x b c a) * β x c p' q' =
        SpinConnectionAlgebra.beta
          (fun e c => ∑ d : Index, metricInverse e d * framedCurvature g₀ E₀ x a b c d) p' q')
    {x₀ : Point} (hx₀ : x₀ ∈ Metric.ball (0 : Point) r₀)
    (C : SpinIndex) (b : Index) (ζ₀ : ℂ) :
    let Fminus : Index → Index → SpinConnectionAlgebra.SpinMatrix :=
      fun a b' => SpinConnectionAlgebra.beta
        (fun e c => ∑ d : Index, metricInverse e d * framedCurvature g₀ E₀ x₀ a b' c d)
    (ζ₀ * Fminus (C, 0) b 0 1 - Fminus (C, 1) b 0 1) -
      2 * ζ₀ * (ζ₀ * Fminus (C, 0) b 0 0 - Fminus (C, 1) b 0 0) -
      ζ₀ ^ 2 * (ζ₀ * Fminus (C, 0) b 1 0 - Fminus (C, 1) b 1 0) = 0 := by
  have hAtlas : IsHoloAtlas 3 U O φ := hU.1.1
  have haK_diff : ∀ i, DifferentiableOn ℂ (aK i) (U i) := fun i => (hU.1.2.2.2.2.2.1 i).1
  have hτ_diff : ∀ i, DifferentiableOn ℂ (τ i) (U i) := hU.1.2.2.2.2.2.2.2.1
  obtain ⟨i, W₀, hW₀_open, hq₀W₀, hW₀_sub, hInU, hH_an⟩ :=
    open_chart_nbhd hOsgood hAtlas hHol hx₀ ζ₀
  let H : P → (Fin 3 → ℂ) := fun q => atlasCoord φ (ℓ q.1 false q.2) i
  let k_i : P → ℂ := fun q => k q.1 false q.2 i
  let u_i : SpinIndex → P → (Fin 3 → ℂ) := fun A q => u q.1 A false q.2 i
  let Ef : Index → P → P := fun a q => (fun m => E₀ q.1 m a, 0)
  let Z : P → P := fun _ => (0, 1)
  let X : SpinIndex → P → P := fun D q => q.2 • Ef (D, 0) q - Ef (D, 1) q
  let G_Ef : Index → P → ℂ := fun a q => gB (β q.1 a) q.2
  let L_Ef : Index → P → ℂ := fun a q => lB (β q.1 a) q.2
  let G_X : SpinIndex → P → ℂ := fun D q => q.2 * G_Ef (D, 0) q - G_Ef (D, 1) q
  let L_X : SpinIndex → P → ℂ := fun D q => q.2 * L_Ef (D, 0) q - L_Ef (D, 1) q
  have hW₀_mem : ∀ q ∈ W₀, q.1 ∈ Metric.ball (0 : Point) r₀ := fun q hq => (hW₀_sub hq).1
  have hH_diffAt : ∀ q ∈ W₀, DifferentiableAt ℂ H q := fun q hq =>
    differentiableAt_pi.mpr fun c => (hH_an c q hq).differentiableAt
  have hZ_diffAt : ∀ q : P, DifferentiableAt ℂ Z q := fun q => differentiableAt_const _
  have hEf_diffAt : ∀ q ∈ W₀, ∀ a : Index, DifferentiableAt ℂ (Ef a) q := by
    intro q hq a
    have h1 : DifferentiableAt ℂ (fun q' : P => fun m => E₀ q'.1 m a) q :=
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
    have hb : ∀ p' q', DifferentiableAt ℂ (fun p : P => β p.1 a p' q') q := fun p' q' =>
      ((hβ_an a p' q' q.1 (hW₀_mem q hq)).differentiableAt).comp q differentiableAt_fst
    exact ((hb 0 1).fun_sub (((differentiableAt_const (2 : ℂ)).fun_mul differentiableAt_snd).fun_mul
      (hb 0 0))).fun_sub ((differentiableAt_snd.fun_pow 2).fun_mul (hb 1 0))
  have hG_X_diffAt : ∀ q ∈ W₀, ∀ D : SpinIndex, DifferentiableAt ℂ (G_X D) q := fun q hq D =>
    (differentiableAt_snd.fun_mul (hG_Ef_diffAt q hq (D, 0))).fun_sub (hG_Ef_diffAt q hq (D, 1))
  -- Relate `dvec` to `curveVel` and `IsOrdinaryMarking`
  have hdvec_Z_H : ∀ q ∈ W₀, dvec Z H q = curveVel φ (ℓ q.1) false q.2 i := by
    intro q hq
    have hcurve : HasDerivAt (fun ζ' : ℂ => (q.1, ζ')) (Z q) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    have hcomp := (hH_diffAt q hq).hasFDerivAt.comp_hasDerivAt q.2 hcurve
    exact hcomp.deriv.symm
  have hdvec_Ef_H : ∀ q ∈ W₀, ∀ a : Index,
      dvec (Ef a) H q =
        deriv (fun s : ℂ => atlasCoord φ (ℓ (q.1 + (E₀ q.1).mulVec (s • Pi.single a (1 : ℂ))) false q.2) i) 0 := by
    intro q hq a
    have hvec : (E₀ q.1).mulVec (Pi.single a (1 : ℂ)) = fun m => E₀ q.1 m a := by
      funext m
      simp only [Matrix.mulVec, dotProduct]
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
      funext s
      simp only [H, Matrix.mulVec_smul, hvec]
    rw [← hfun]
    exact hcomp.deriv.symm
  -- Marking relations in chart `i`
  have hmark0 : ∀ q ∈ W₀, ∀ D : SpinIndex,
      ∃ t : ℂ, dvec (Ef (D, 0)) H q = u_i D q + t • dvec Z H q := by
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
    have hcv : curveVel φ (fun a ζ => ℓ (q.1 + (E₀ q.1).mulVec 0) a ζ) false q.2 i = dvec Z H q := by
      rw [hdvec_Z_H q hq]
      simp only [curveVel, Matrix.mulVec_zero, add_zero]
    rw [hcv] at ht
    exact eq_add_of_sub_eq' ht
  have hmark1 : ∀ q ∈ W₀, ∀ D : SpinIndex,
      ∃ t : ℂ, dvec (Ef (D, 1)) H q = q.2 • u_i D q + t • dvec Z H q := by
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
    have hcv : curveVel φ (fun a ζ => ℓ (q.1 + (E₀ q.1).mulVec 0) a ζ) false q.2 i = dvec Z H q := by
      rw [hdvec_Z_H q hq]
      simp only [curveVel, Matrix.mulVec_zero, add_zero]
    rw [hcv] at ht
    exact eq_add_of_sub_eq' ht
  -- Root calibration and nonvanishing of `den`
  let den : P → ℂ := fun q => det3 (dvec Z H q) (u_i 0 q) (u_i 1 q)
  have hroot : ∀ q ∈ W₀,
      aK i (H q) * k_i q ^ 4 * det3 (-dvec Z H q) (u_i 0 q) (u_i 1 q) = 1 := by
    intro q hq
    have hR := (hAt q.1 (hW₀_mem q hq)).2.2 false q.2 i
      (by simpa only [Matrix.mulVec_zero, add_zero] using (hInU q hq).1)
    simpa only [Matrix.mulVec_zero, add_zero, Bool.false_eq_true, ↓reduceIte, neg_one_smul,
      hdvec_Z_H q hq, det3, H, k_i, u_i] using hR
  have hden_ne : ∀ q ∈ W₀, den q ≠ 0 := by
    intro q hq h0
    have hr := hroot q hq
    rw [det3_neg_first, show det3 (dvec Z H q) (u_i 0 q) (u_i 1 q) = den q from rfl, h0,
      neg_zero, mul_zero] at hr
    exact zero_ne_one hr
  have hk_ne : ∀ q ∈ W₀, k_i q ≠ 0 := fun q hq =>
    (hAt q.1 (hW₀_mem q hq)).2.1.2.2.2.1 false q.2 i (hInU q hq).1
  have hcentral : ∀ q ∈ W₀, k_i q ^ 2 * τ i (H q) (dvec Z H q) = -1 := by
    intro q hq
    have hC := (hAt q.1 (hW₀_mem q hq)).2.1.2.2.2.2 false q.2 i (hInU q hq).1
    simpa only [Bool.false_eq_true, ↓reduceIte, hdvec_Z_H q hq, H, k_i] using hC
  -- Define explicit holomorphic `γ D` and horizontal lifts `L D`
  let γ : SpinIndex → P → ℂ := fun D q => -(det3 (dvec (X D) H q) (u_i 0 q) (u_i 1 q)) / den q
  let L : SpinIndex → P → P := fun D q => X D q + γ D q • Z q
  have hker_L : ∀ q ∈ W₀, ∀ D : SpinIndex, dvec (L D) H q = 0 := by
    intro q hq D
    obtain ⟨t0, ht0⟩ := hmark0 q hq D
    obtain ⟨t1, ht1⟩ := hmark1 q hq D
    have hX_prop : dvec (X D) H q = (q.2 * t0 - t1) • dvec Z H q := by
      unfold dvec
      change fderiv ℂ H q (q.2 • Ef (D, 0) q - Ef (D, 1) q) = _
      rw [map_sub, map_smul]
      change q.2 • dvec (Ef (D, 0)) H q - dvec (Ef (D, 1)) H q = _
      rw [ht0, ht1]
      simp only [smul_add, smul_smul, sub_smul]
      abel
    have hγ_val : γ D q = -(q.2 * t0 - t1) := by
      dsimp only [γ]
      rw [hX_prop, det3_smul_first]
      change -((q.2 * t0 - t1) * den q) / den q = _
      field_simp [hden_ne q hq]
    unfold dvec
    change fderiv ℂ H q (X D q + γ D q • Z q) = 0
    rw [map_add, map_smul]
    change dvec (X D) H q + γ D q • dvec Z H q = 0
    rw [hX_prop, hγ_val, neg_smul, add_neg_cancel]
  have hγ_diffAt : ∀ q ∈ W₀, ∀ D : SpinIndex, DifferentiableAt ℂ (γ D) q := by
    intro q hq D
    have hnum := (differentiableAt_det3 (dvec_vec3_diffAt (fun c => hH_an c q hq) (hX_diffAt q hq D))
      (hu_diffAt q hq 0) (hu_diffAt q hq 1)).fun_neg
    have hden := differentiableAt_det3 (dvec_vec3_diffAt (fun c => hH_an c q hq) (hZ_diffAt q))
      (hu_diffAt q hq 0) (hu_diffAt q hq 1)
    have hden_inv : DifferentiableAt ℂ (fun q' => (den q')⁻¹) q :=
      (differentiableAt_inv (hden_ne q hq)).comp q hden
    simpa only [γ, div_eq_mul_inv] using hnum.fun_mul hden_inv
  have hL_diffAt : ∀ q ∈ W₀, ∀ D : SpinIndex, DifferentiableAt ℂ (L D) q := fun q hq D =>
    (hX_diffAt q hq D).fun_add ((hγ_diffAt q hq D).fun_smul (hZ_diffAt q))
  -- Lie brackets of `Z`, `Ef`, `X`
  have hlie_Z_Ef : ∀ q ∈ W₀, ∀ a : Index, lieBr Z (Ef a) q = 0 := by
    intro q hq a
    have hfZ : fderiv ℂ Z q = 0 := (hasFDerivAt_const ((0 : Point), (1 : ℂ)) q).fderiv
    have hfEf : fderiv ℂ (Ef a) q (Z q) = 0 := by
      have h1 : HasFDerivAt (fun q' : P => fun m => E₀ q'.1 m a)
          ((fderiv ℂ (fun y : Point => fun m => E₀ y m a) q.1).comp
            (ContinuousLinearMap.fst ℂ Point ℂ)) q :=
        (differentiableAt_pi.mpr fun m => (hE₀_an m a q.1 (hW₀_mem q hq)).differentiableAt).hasFDerivAt.comp
          q (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt
      have hprod := h1.prodMk (hasFDerivAt_const (0 : ℂ) q)
      rw [hprod.fderiv]
      ext <;> simp [Z]
    unfold lieBr
    rw [hfZ, hfEf]
    simp
  have hlie_Ef_Ef : ∀ q ∈ W₀, ∀ a b' : Index,
      lieBr (Ef a) (Ef b') q = ∑ c : Index, (ω q.1 a c b' - ω q.1 b' c a) • Ef c q := by
    intro q hq a b'
    have hf_apply : ∀ (u_idx v_idx : Index),
        fderiv ℂ (Ef v_idx) q (Ef u_idx q) =
          (fun m => ∑ p : Index, E₀ q.1 p u_idx * coordPartial p (fun y => E₀ y m v_idx) q.1, 0) := by
      intro u_idx v_idx
      have h1 : HasFDerivAt (fun q' : P => fun m => E₀ q'.1 m v_idx)
          ((fderiv ℂ (fun y : Point => fun m => E₀ y m v_idx) q.1).comp
            (ContinuousLinearMap.fst ℂ Point ℂ)) q :=
        (differentiableAt_pi.mpr fun m => (hE₀_an m v_idx q.1 (hW₀_mem q hq)).differentiableAt).hasFDerivAt.comp
          q (ContinuousLinearMap.fst ℂ Point ℂ).hasFDerivAt
      have hprod := h1.prodMk (hasFDerivAt_const (0 : ℂ) q)
      rw [hprod.fderiv]
      refine Prod.ext ?_ (by simp)
      funext m
      have hdm : DifferentiableAt ℂ (fun y => E₀ y m v_idx) q.1 :=
        (hE₀_an m v_idx q.1 (hW₀_mem q hq)).differentiableAt
      have hproj := dvec_base_fst (V := fun y => fun m' => E₀ y m' u_idx) (p := q) hdm
      have hcomp := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) m).hasFDerivAt.comp q h1
      have hproj2 : ((fderiv ℂ (fun y : Point => fun m' => E₀ y m' v_idx) q.1) (fun m' => E₀ q.1 m' u_idx)) m =
          dvec (Ef u_idx) (fun q' : P => E₀ q'.1 m v_idx) q := by
        unfold dvec
        exact (congrArg (fun L : P →L[ℂ] ℂ => L (Ef u_idx q)) hcomp.fderiv).symm
      exact hproj2.trans hproj
    unfold lieBr
    rw [hf_apply a b', hf_apply b' a]
    refine Prod.ext ?_ (by rw [Prod.snd_sum]; simp [Ef])
    funext m
    simp only [Prod.fst_sub, Pi.sub_apply, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst,
      Pi.smul_apply, smul_eq_mul, Ef]
    exact hBr q.1 (hW₀_mem q hq) a b' m
  have hlie_Z_X : ∀ q ∈ W₀, ∀ D : SpinIndex, lieBr Z (X D) q = Ef (D, 0) q := by
    intro q hq D
    change lieBr Z (fun q' => q'.2 • Ef (D, 0) q' - Ef (D, 1) q') q = _
    rw [lieBr_sub_right (differentiableAt_snd.fun_smul (hEf_diffAt q hq (D, 0))) (hEf_diffAt q hq (D, 1)),
      lieBr_smul_right differentiableAt_snd (hEf_diffAt q hq (D, 0)),
      hlie_Z_Ef q hq (D, 0), hlie_Z_Ef q hq (D, 1), dvec_Z_snd q]
    simp
  have hlie_X_Z : ∀ q ∈ W₀, ∀ D : SpinIndex, lieBr (X D) Z q = -Ef (D, 0) q := by
    intro q hq D
    have hanti : lieBr (X D) Z q = -lieBr Z (X D) q := (neg_sub _ _).symm
    rw [hanti, hlie_Z_X q hq D]
  have hlie_X_Ef : ∀ q ∈ W₀, ∀ D : SpinIndex, ∀ b' : Index,
      lieBr (X D) (Ef b') q =
        ∑ c : Index, (q.2 * (ω q.1 (D, 0) c b' - ω q.1 b' c (D, 0)) -
          (ω q.1 (D, 1) c b' - ω q.1 b' c (D, 1))) • Ef c q := by
    intro q hq D b'
    change lieBr (fun q' => q'.2 • Ef (D, 0) q' - Ef (D, 1) q') (Ef b') q = _
    rw [lieBr_sub_left (differentiableAt_snd.fun_smul (hEf_diffAt q hq (D, 0))) (hEf_diffAt q hq (D, 1)),
      lieBr_smul_left differentiableAt_snd (hEf_diffAt q hq (D, 0)),
      dvec_base_snd (fun y m => E₀ y m b') q, zero_smul, sub_zero,
      hlie_Ef_Ef q hq (D, 0) b', hlie_Ef_Ef q hq (D, 1) b',
      Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro c _
    rw [smul_smul, ← sub_smul]
  -- STEP 1: Prove `γ D q = G_X D q` for all `q ∈ W₀` and `D : SpinIndex`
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
    have hgB_βX : ∀ D : SpinIndex, gB (βX D) q.2 = G_X D q := by
      intro D
      simp only [G_X, G_Ef, gB, βX, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hlB_βX : ∀ D : SpinIndex, lB (βX D) q.2 = L_X D q := by
      intro D
      simp only [L_X, L_Ef, lB, βX, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hlie_X0_X1 : lieBr (X 0) (X 1) q =
        (αX 0 0 1 - αX 1 0 0 - L_X 1 q) • X 0 q +
        (αX 0 1 1 - αX 1 1 0 + L_X 0 q) • X 1 q -
        G_X 0 q • Ef (1, 0) q + G_X 1 q • Ef (0, 0) q := by
      have hX1 : lieBr (X 0) (X 1) q = q.2 • lieBr (X 0) (Ef (1, 0)) q - lieBr (X 0) (Ef (1, 1)) q := by
        change lieBr (X 0) (fun q' => q'.2 • Ef (1, 0) q' - Ef (1, 1) q') q = _
        have hdX0 : dvec (X 0) (fun q' : P => q'.2) q = 0 := by
          change fderiv ℂ (ContinuousLinearMap.snd ℂ Point ℂ) q (X 0 q) = 0
          rw [(ContinuousLinearMap.snd ℂ Point ℂ).hasFDerivAt.fderiv]
          simp [X, Ef]
        rw [lieBr_sub_right (differentiableAt_snd.fun_smul (hEf_diffAt q hq (1, 0))) (hEf_diffAt q hq (1, 1)),
          lieBr_smul_right differentiableAt_snd (hEf_diffAt q hq (1, 0)), hdX0, zero_smul, add_zero]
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
        rw [smul_smul, ← sub_smul, ← sub_smul]
        congr 1
        simp only [ωX, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hsplit,
        omega_action_X (fun c => Ef c q) (hωX_dec 0).1 (hωX_dec 0).2 1 q.2,
        omega_action_X (fun c => Ef c q) (hωX_dec 1).1 (hωX_dec 1).2 0 q.2]
      dsimp only
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hgB_βX 0, hgB_βX 1, hlB_βX 0, hlB_βX 1]
      change _ = _
      simp only [sub_smul, add_smul]
      abel
    have hlie_L0_L1 : ∃ c0 c1 cZ : ℂ,
        lieBr (L 0) (L 1) q =
          c0 • X 0 q + c1 • X 1 q + (γ 0 q - G_X 0 q) • Ef (1, 0) q +
          (G_X 1 q - γ 1 q) • Ef (0, 0) q + cZ • Z q := by
      have h1 : lieBr (L 0) (L 1) q =
          lieBr (X 0) (X 1) q + lieBr (X 0) (fun q' => γ 1 q' • Z q') q +
          lieBr (fun q' => γ 0 q' • Z q') (X 1) q +
          lieBr (fun q' => γ 0 q' • Z q') (fun q' => γ 1 q' • Z q') q := by
        change lieBr (fun q' => X 0 q' + γ 0 q' • Z q') (fun q' => X 1 q' + γ 1 q' • Z q') q = _
        rw [lieBr_add_left (hX_diffAt q hq 0) ((hγ_diffAt q hq 0).fun_smul (hZ_diffAt q)),
          lieBr_add_right (hX_diffAt q hq 1) ((hγ_diffAt q hq 1).fun_smul (hZ_diffAt q)),
          lieBr_add_right (hX_diffAt q hq 1) ((hγ_diffAt q hq 1).fun_smul (hZ_diffAt q))]
        abel
      have h2 : lieBr (X 0) (fun q' => γ 1 q' • Z q') q =
          -(γ 1 q • Ef (0, 0) q) + dvec (X 0) (γ 1) q • Z q := by
        rw [lieBr_smul_right (hγ_diffAt q hq 1) (hZ_diffAt q), hlie_X_Z q hq 0, smul_neg]
      have h3 : lieBr (fun q' => γ 0 q' • Z q') (X 1) q =
          γ 0 q • Ef (1, 0) q - dvec (X 1) (γ 0) q • Z q := by
        rw [lieBr_smul_left (hγ_diffAt q hq 0) (hZ_diffAt q), hlie_Z_X q hq 1]
      have h4 : lieBr (fun q' => γ 0 q' • Z q') (fun q' => γ 1 q' • Z q') q =
          (γ 0 q * dvec Z (γ 1) q - γ 1 q * dvec Z (γ 0) q) • Z q := by
        rw [lieBr_smul_right (hγ_diffAt q hq 1) (hZ_diffAt q),
          lieBr_smul_left (hγ_diffAt q hq 0) (hZ_diffAt q),
          lieBr_self, smul_zero, zero_sub, smul_neg, smul_smul,
          show dvec (fun q' => γ 0 q' • Z q') (γ 1) q = γ 0 q * dvec Z (γ 1) q from by
            unfold dvec; rw [map_smul, smul_eq_mul]]
        rw [sub_smul, mul_comm (γ 1 q)]
        abel
      refine ⟨αX 0 0 1 - αX 1 0 0 - L_X 1 q, αX 0 1 1 - αX 1 1 0 + L_X 0 q,
        dvec (X 0) (γ 1) q - dvec (X 1) (γ 0) q + (γ 0 q * dvec Z (γ 1) q - γ 1 q * dvec Z (γ 0) q), ?_⟩
      rw [h1, hlie_X0_X1, h2, h3, h4]
      simp only [sub_smul, add_smul]
      abel
    rcases hlie_L0_L1 with ⟨c0, c1, cZ, hlie_eq⟩
    have hd_zero : dvec (lieBr (L 0) (L 1)) H q = 0 := by
      have hker0 : dvec (L 0) H =ᶠ[𝓝 q] 0 :=
        Filter.eventually_of_mem (hW₀_open.mem_nhds hq) fun q' hq' => hker_L q' hq' 0
      have hker1 : dvec (L 1) H =ᶠ[𝓝 q] 0 :=
        Filter.eventually_of_mem (hW₀_open.mem_nhds hq) fun q' hq' => hker_L q' hq' 1
      rw [← dvec_of_ker_eq_lieBr (fun c => hH_an c q hq) (hL_diffAt q hq 0) (hL_diffAt q hq 1) hker0]
      exact dvec_zero_of_nhds hker1
    obtain ⟨t0, ht0⟩ := hmark0 q hq 0
    obtain ⟨t1, ht1⟩ := hmark0 q hq 1
    have hX_to_Z : ∀ D : SpinIndex, dvec (X D) H q = (-γ D q) • dvec Z H q := by
      intro D
      have hk := hker_L q hq D
      unfold dvec at hk ⊢
      change fderiv ℂ H q (X D q + γ D q • Z q) = 0 at hk
      rw [map_add, map_smul] at hk
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hk
    have hcomb : (c0 * (-γ 0 q) + c1 * (-γ 1 q) + (γ 0 q - G_X 0 q) * t1 +
        (G_X 1 q - γ 1 q) * t0 + cZ) • dvec Z H q +
        (G_X 1 q - γ 1 q) • u_i 0 q + (γ 0 q - G_X 0 q) • u_i 1 q = 0 := by
      have h := hd_zero
      unfold dvec at h
      rw [hlie_eq, map_add, map_add, map_add, map_add,
        map_smul, map_smul, map_smul, map_smul, map_smul] at h
      change c0 • dvec (X 0) H q + c1 • dvec (X 1) H q +
        (γ 0 q - G_X 0 q) • dvec (Ef (1, 0)) H q +
        (G_X 1 q - γ 1 q) • dvec (Ef (0, 0)) H q + cZ • dvec Z H q = 0 at h
      rw [hX_to_Z 0, hX_to_Z 1, ht0, ht1] at h
      rw [← h]
      simp only [smul_add, add_smul, smul_smul]
      abel
    obtain ⟨heq1, heq0⟩ := det3_lin_zero_extract (hden_ne q hq) hcomb
    apply fin2_cases_bg
    · exact sub_eq_zero.mp heq0
    · exact (sub_eq_zero.mp heq1).symm
  -- Derivative of `G_Ef` and `γ` along `Z`
  have hdvec_Z_GEf : ∀ q ∈ W₀, ∀ a : Index, dvec Z (G_Ef a) q = 2 * L_Ef a q := by
    intro q hq a
    have hb : ∀ p' q', DifferentiableAt ℂ (fun p : P => β p.1 a p' q') q := fun p' q' =>
      ((hβ_an a p' q' q.1 (hW₀_mem q hq)).differentiableAt).comp q differentiableAt_fst
    have hzb : ∀ p' q', dvec Z (fun p : P => β p.1 a p' q') q = 0 := fun p' q' =>
      dvec_Z_fst (hβ_an a p' q' q.1 (hW₀_mem q hq)).differentiableAt
    dsimp only [G_Ef, gB, L_Ef, lB]
    rw [dvec_sub ((hb 0 1).fun_sub (((differentiableAt_const (2 : ℂ)).fun_mul differentiableAt_snd).fun_mul (hb 0 0)))
          ((differentiableAt_snd.fun_pow 2).fun_mul (hb 1 0)),
        dvec_sub (hb 0 1) (((differentiableAt_const (2 : ℂ)).fun_mul differentiableAt_snd).fun_mul (hb 0 0)),
        dvec_mul ((differentiableAt_const (2 : ℂ)).fun_mul differentiableAt_snd) (hb 0 0),
        dvec_mul (differentiableAt_const (2 : ℂ)) differentiableAt_snd,
        dvec_mul (differentiableAt_snd.fun_pow 2) (hb 1 0),
        dvec_pow2 differentiableAt_snd, dvec_const, dvec_Z_snd q, hzb 0 1, hzb 0 0, hzb 1 0]
    ring
  have hdvec_Z_γ : ∀ q ∈ W₀, ∀ D : SpinIndex, dvec Z (γ D) q = G_Ef (D, 0) q + 2 * L_X D q := by
    intro q hq D
    have heq : γ D =ᶠ[𝓝 q] G_X D :=
      Filter.eventually_of_mem (hW₀_open.mem_nhds hq) fun q' hq' => hγ_eq q' hq' D
    rw [dvec_congr_nhds heq]
    dsimp only [G_X, L_X]
    rw [dvec_sub (differentiableAt_snd.fun_mul (hG_Ef_diffAt q hq (D, 0))) (hG_Ef_diffAt q hq (D, 1)),
      dvec_mul differentiableAt_snd (hG_Ef_diffAt q hq (D, 0)),
      dvec_Z_snd q, hdvec_Z_GEf q hq (D, 0), hdvec_Z_GEf q hq (D, 1)]
    ring
  -- Lie bracket `lieBr (L D) Z`
  have hlie_L_Z : ∀ q ∈ W₀, ∀ D : SpinIndex,
      lieBr (L D) Z q = -Ef (D, 0) q - dvec Z (γ D) q • Z q := by
    intro q hq D
    change lieBr (fun q' => X D q' + γ D q' • Z q') Z q = _
    rw [lieBr_add_left (hX_diffAt q hq D) ((hγ_diffAt q hq D).fun_smul (hZ_diffAt q)),
      lieBr_smul_left (hγ_diffAt q hq D) (hZ_diffAt q),
      hlie_X_Z q hq D, lieBr_self, smul_zero, zero_sub]
    abel
  -- STEP 2: Prove `dvec (L D) k_i q = L_X D q * k_i q` for all `q ∈ W₀` and `D`
  have hdvec_L_k : ∀ q ∈ W₀, ∀ D : SpinIndex, dvec (L D) k_i q = L_X D q * k_i q := by
    intro q hq D
    let Dfun : P → ℂ := fun q' => det3 (-dvec Z H q') (dvec (Ef (0, 0)) H q') (dvec (Ef (1, 0)) H q')
    have hDfun_eq : ∀ q' ∈ W₀, aK i (H q') * k_i q' ^ 4 * Dfun q' = 1 := by
      intro q' hq'
      obtain ⟨t0, ht0⟩ := hmark0 q' hq' 0
      obtain ⟨t1, ht1⟩ := hmark0 q' hq' 1
      have hsh : Dfun q' = det3 (-dvec Z H q') (u_i 0 q') (u_i 1 q') := by
        dsimp only [Dfun]
        rw [ht0, ht1]
        exact det3_shear (dvec Z H q') (u_i 0 q') (u_i 1 q') t0 t1
      rw [hsh]
      exact hroot q' hq'
    have hD_ne : Dfun q ≠ 0 := by
      intro h0
      have h := hDfun_eq q hq
      rw [h0, mul_zero] at h
      exact zero_ne_one h
    have haK_ne : aK i (H q) ≠ 0 := (hU.1.2.2.2.2.2.1 i).2 (H q) (hInU q hq).2
    have hD_diffAt : DifferentiableAt ℂ Dfun q :=
      differentiableAt_det3
        (dvec_vec3_diffAt (fun c => hH_an c q hq) (hZ_diffAt q)).fun_neg
        (dvec_vec3_diffAt (fun c => hH_an c q hq) (hEf_diffAt q hq (0, 0)))
        (dvec_vec3_diffAt (fun c => hH_an c q hq) (hEf_diffAt q hq (1, 0)))
    have haK_diffAt : DifferentiableAt ℂ (aK i) (H q) :=
      (haK_diff i).differentiableAt ((hAtlas.1 i).mem_nhds (hInU q hq).2)
    have hdiff_prod : 4 * dvec (L D) k_i q * Dfun q + k_i q * dvec (L D) Dfun q = 0 := by
      have hconst : (fun q' => aK i (H q') * k_i q' ^ 4 * Dfun q') =ᶠ[𝓝 q] (fun _ => (1 : ℂ)) :=
        Filter.eventually_of_mem (hW₀_open.mem_nhds hq) hDfun_eq
      have hd0 : dvec (L D) (fun q' => aK i (H q') * k_i q' ^ 4 * Dfun q') q = 0 := by
        rw [dvec_congr_nhds hconst, dvec_const]
      have haKH : DifferentiableAt ℂ (fun q' => aK i (H q')) q :=
        haK_diffAt.comp q (hH_diffAt q hq)
      have haK0 : dvec (L D) (fun q' => aK i (H q')) q = 0 :=
        dvec_zero_comp (hH_diffAt q hq) haK_diffAt (hker_L q hq D)
      rw [dvec_mul (haKH.fun_mul ((hk_diffAt q hq).fun_pow 4)) hD_diffAt,
        dvec_mul haKH ((hk_diffAt q hq).fun_pow 4),
        haK0, zero_mul, zero_add, dvec_pow4 (hk_diffAt q hq)] at hd0
      have hfac : aK i (H q) * k_i q ^ 3 ≠ 0 := mul_ne_zero haK_ne (pow_ne_zero 3 (hk_ne q hq))
      have hfac_eq : aK i (H q) * k_i q ^ 3 *
          (4 * dvec (L D) k_i q * Dfun q + k_i q * dvec (L D) Dfun q) = 0 := by
        linear_combination hd0
      exact (mul_eq_zero.mp hfac_eq).resolve_left hfac
    -- Compute `dvec (L D) Dfun q` via `dvec_det3`
    have hkerD : dvec (L D) H =ᶠ[𝓝 q] 0 :=
      Filter.eventually_of_mem (hW₀_open.mem_nhds hq) fun q' hq' => hker_L q' hq' D
    have hrow0 : dvec (L D) (fun q' => -dvec Z H q') q =
        (-dvec Z (γ D) q) • (-dvec Z H q) +
        (if D = 0 then (1 : ℂ) else 0) • dvec (Ef (0, 0)) H q +
        (if D = 1 then (1 : ℂ) else 0) • dvec (Ef (1, 0)) H q := by
      rw [dvec_neg, dvec_of_ker_eq_lieBr (fun c => hH_an c q hq) (hL_diffAt q hq D) (hZ_diffAt q) hkerD]
      unfold dvec
      rw [hlie_L_Z q hq D, map_sub, map_neg, map_smul]
      have hD_cases : D = 0 ∨ D = 1 := by fin_cases D <;> simp
      rcases hD_cases with rfl | rfl
      · rw [ite_spin_00, ite_spin_01, one_smul, zero_smul, add_zero, neg_smul, smul_neg]
        abel
      · rw [ite_spin_10, ite_spin_11, zero_smul, add_zero, one_smul, neg_smul, smul_neg]
        abel
    have hX_to_Z : ∀ E : SpinIndex, dvec (X E) H q = (-γ E q) • dvec Z H q := by
      intro E
      have hk := hker_L q hq E
      unfold dvec at hk ⊢
      change fderiv ℂ H q (X E q + γ E q • Z q) = 0 at hk
      rw [map_add, map_smul] at hk
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hk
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
    have hlB_βXD : lB βXD q.2 = L_X D q := by
      simp only [L_X, L_Ef, lB, βXD, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hrowB : ∀ B : SpinIndex, ∃ sB : ℂ,
        dvec (L D) (dvec (Ef (B, 0)) H) q =
          (αXD 0 B - (if B = 0 then L_X D q else 0) + (if D = 0 then G_Ef (B, 0) q else 0)) •
            dvec (Ef (0, 0)) H q +
          (αXD 1 B - (if B = 1 then L_X D q else 0) + (if D = 1 then G_Ef (B, 0) q else 0)) •
            dvec (Ef (1, 0)) H q +
          sB • (-dvec Z H q) := by
      intro B
      have hbr : lieBr (L D) (Ef (B, 0)) q =
          (∑ c : Index, ωXD c (B, 0) • Ef c q) -
          (∑ c : Index, (q.2 * ω q.1 (B, 0) c (D, 0) - ω q.1 (B, 0) c (D, 1)) • Ef c q) -
          dvec (Ef (B, 0)) (γ D) q • Z q := by
        change lieBr (fun q' => X D q' + γ D q' • Z q') (Ef (B, 0)) q = _
        rw [lieBr_add_left (hX_diffAt q hq D) ((hγ_diffAt q hq D).fun_smul (hZ_diffAt q)),
          lieBr_smul_left (hγ_diffAt q hq D) (hZ_diffAt q),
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
      rw [omega_action_Ef0 (fun c => Ef c q) hωXD_dec B q.2,
        omega_action_X (fun c => Ef c q) hdeB.2.1 hdeB.2.2 D q.2] at hbr
      dsimp only at hbr
      rw [hlB_βXD, Fin.sum_univ_two, Fin.sum_univ_two] at hbr
      have hX_eval : ∀ E : SpinIndex,
          q.2 • fderiv ℂ H q (Ef (E, 0) q) - fderiv ℂ H q (Ef (E, 1) q) = (-γ E q) • dvec Z H q := by
        intro E
        rw [← map_smul, ← map_sub]
        exact hX_to_Z E
      refine ⟨βXD 1 0 * (-γ B q) + α q.1 (B, 0) 0 D * (-γ 0 q) +
        α q.1 (B, 0) 1 D * (-γ 1 q) + L_Ef (B, 0) q * (-γ D q) +
        dvec (Ef (B, 0)) (γ D) q, ?_⟩
      rw [dvec_of_ker_eq_lieBr (fun c => hH_an c q hq) (hL_diffAt q hq D) (hEf_diffAt q hq (B, 0)) hkerD]
      have happly : dvec (lieBr (L D) (Ef (B, 0))) H q = fderiv ℂ H q (lieBr (L D) (Ef (B, 0)) q) := rfl
      rw [happly, hbr]
      simp only [map_sub, map_add, map_smul]
      rw [hX_eval 0, hX_eval 1, hX_eval B, hX_eval D]
      have hB_cases : B = 0 ∨ B = 1 := by fin_cases B <;> simp
      have hD_cases : D = 0 ∨ D = 1 := by fin_cases D <;> simp
      rcases hB_cases with rfl | rfl <;> rcases hD_cases with rfl | rfl
      · rw [ite_spin_00, ite_spin_00, ite_spin_01, ite_spin_01, sub_zero, add_zero]
        dsimp only [dvec, L_Ef, G_Ef]
        simp only [sub_smul, add_smul, smul_neg, smul_smul]; abel
      · rw [ite_spin_00, ite_spin_10, ite_spin_01, ite_spin_11, sub_zero, add_zero]
        dsimp only [dvec, L_Ef, G_Ef]
        simp only [sub_smul, add_smul, smul_neg, smul_smul]; abel
      · rw [ite_spin_10, ite_spin_00, ite_spin_11, ite_spin_01, sub_zero, add_zero]
        dsimp only [dvec, L_Ef, G_Ef]
        simp only [sub_smul, add_smul, smul_neg, smul_smul]; abel
      · rw [ite_spin_10, ite_spin_10, ite_spin_11, ite_spin_11, sub_zero, add_zero]
        dsimp only [dvec, L_Ef, G_Ef]
        simp only [sub_smul, add_smul, smul_neg, smul_smul]; abel
    obtain ⟨s0, hs0⟩ := hrowB 0
    obtain ⟨s1, hs1⟩ := hrowB 1
    have hdD : dvec (L D) Dfun q = (-4 * L_X D q) * Dfun q := by
      have hm0 : DifferentiableAt ℂ (fun q' => -dvec Z H q') q :=
        (dvec_vec3_diffAt (fun c => hH_an c q hq) (hZ_diffAt q)).fun_neg
      have hm1 : DifferentiableAt ℂ (dvec (Ef (0, 0)) H) q :=
        dvec_vec3_diffAt (fun c => hH_an c q hq) (hEf_diffAt q hq (0, 0))
      have hm2 : DifferentiableAt ℂ (dvec (Ef (1, 0)) H) q :=
        dvec_vec3_diffAt (fun c => hH_an c q hq) (hEf_diffAt q hq (1, 0))
      change dvec (L D) (fun q' => det3 (-dvec Z H q') (dvec (Ef (0, 0)) H q') (dvec (Ef (1, 0)) H q')) q = _
      rw [dvec_det3 hm0 hm1 hm2, hrow0, hs0, hs1]
      rw [det3_trace_rows (-dvec Z H q) (dvec (Ef (0, 0)) H q) (dvec (Ef (1, 0)) H q)]
      change _ = (-4 * L_X D q) * det3 (-dvec Z H q) (dvec (Ef (0, 0)) H q) (dvec (Ef (1, 0)) H q)
      congr 1
      rw [hdvec_Z_γ q hq D]
      have hD_cases : D = 0 ∨ D = 1 := by fin_cases D <;> simp
      rcases hD_cases with rfl | rfl
      · rw [ite_spin_00, ite_spin_00, ite_spin_11, ite_spin_01]
        linear_combination hαXD_tr
      · rw [ite_spin_00, ite_spin_10, ite_spin_11, ite_spin_11]
        linear_combination hαXD_tr
    rw [hdD] at hdiff_prod
    have hEq : 4 * Dfun q * (dvec (L D) k_i q - L_X D q * k_i q) = 0 := by
      linear_combination hdiff_prod
    have h4D : (4 : ℂ) * Dfun q ≠ 0 := mul_ne_zero (by norm_num) hD_ne
    exact sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_left h4D)
  -- STEP 3: Prove `k_i q ^ 2 * τ i (H q) (dvec (Ef a) H q) = G_Ef a q` for all `q ∈ W₀`, `a`
  let T : (P → P) → P → ℂ := fun V q => τ i (H q) (dvec V H q)
  have hT_Ef0 : ∀ q ∈ W₀, ∀ D : SpinIndex, k_i q ^ 2 * T (Ef (D, 0)) q = G_Ef (D, 0) q := by
    intro q hq D
    have hkerD : dvec (L D) H =ᶠ[𝓝 q] 0 :=
      Filter.eventually_of_mem (hW₀_open.mem_nhds hq) fun q' hq' => hker_L q' hq' D
    have hτ_at : DifferentiableAt ℂ (τ i) (H q) :=
      (hτ_diff i).differentiableAt ((hAtlas.1 i).mem_nhds (hInU q hq).2)
    have hlie := pullback_oneform_lie (fun c => hH_an c q hq) hτ_at (hL_diffAt q hq D) (hZ_diffAt q) hkerD
    have hτH : DifferentiableAt ℂ (fun q' => τ i (H q')) q := hτ_at.comp q (hH_diffAt q hq)
    have hTZ_diff : DifferentiableAt ℂ (T Z) q :=
      hτH.clm_apply (dvec_vec3_diffAt (fun c => hH_an c q hq) (hZ_diffAt q))
    have hLHS : k_i q ^ 2 * dvec (L D) (T Z) q = 2 * L_X D q := by
      have hconst : (fun q' => k_i q' ^ 2 * T Z q') =ᶠ[𝓝 q] (fun _ => (-1 : ℂ)) :=
        Filter.eventually_of_mem (hW₀_open.mem_nhds hq) hcentral
      have hd0 : dvec (L D) (fun q' => k_i q' ^ 2 * T Z q') q = 0 := by
        rw [dvec_congr_nhds hconst, dvec_const]
      rw [dvec_mul ((hk_diffAt q hq).fun_pow 2) hTZ_diff, dvec_pow2 (hk_diffAt q hq),
        hdvec_L_k q hq D] at hd0
      have hc := hcentral q hq
      linear_combination hd0 - 2 * L_X D q * hc
    have hRHS : k_i q ^ 2 * dvec (L D) (T Z) q =
        -(k_i q ^ 2 * T (Ef (D, 0)) q) + G_Ef (D, 0) q + 2 * L_X D q := by
      change k_i q ^ 2 * dvec (L D) (fun q' => τ i (H q') (dvec Z H q')) q = _
      rw [hlie]
      unfold dvec
      rw [hlie_L_Z q hq D, map_sub, map_neg, map_smul, map_sub, map_neg, map_smul, smul_eq_mul]
      change k_i q ^ 2 * (-T (Ef (D, 0)) q - dvec Z (γ D) q * T Z q) = _
      have hc := hcentral q hq
      rw [hdvec_Z_γ q hq D]
      linear_combination -(G_Ef (D, 0) q + 2 * L_X D q) * hc
    linear_combination hRHS - hLHS
  have hT_Ef : ∀ q ∈ W₀, ∀ a : Index, k_i q ^ 2 * T (Ef a) q = G_Ef a q := by
    intro q hq ⟨D, a'⟩
    revert a'
    apply fin2_cases_bg
    · exact hT_Ef0 q hq D
    · have hk0 : T (L D) q = 0 := by
        dsimp only [T]
        rw [hker_L q hq D, map_zero]
      have hexp : T (L D) q =
          q.2 * T (Ef (D, 0)) q - T (Ef (D, 1)) q + γ D q * T Z q := by
        dsimp only [T, dvec]
        change τ i (H q) (fderiv ℂ H q (q.2 • Ef (D, 0) q - Ef (D, 1) q + γ D q • Z q)) = _
        simp only [map_add, map_sub, map_smul, smul_eq_mul]
      rw [hexp, hγ_eq q hq D] at hk0
      have hc := hcentral q hq
      have h0 := hT_Ef0 q hq D
      dsimp only [G_X] at hk0
      linear_combination -k_i q ^ 2 * hk0 + q.2 * h0 + (q.2 * G_Ef (D, 0) q - G_Ef (D, 1) q) * hc
  -- STEP 4: Apply `pullback_oneform_lie` to `(L C, Ef b)` at `q₀ := (x₀, ζ₀)`!
  let q₀ : P := (x₀, ζ₀)
  have hkerC : dvec (L C) H =ᶠ[𝓝 q₀] 0 :=
    Filter.eventually_of_mem (hW₀_open.mem_nhds hq₀W₀) fun q' hq' => hker_L q' hq' C
  have hτ_at0 : DifferentiableAt ℂ (τ i) (H q₀) :=
    (hτ_diff i).differentiableAt ((hAtlas.1 i).mem_nhds (hInU q₀ hq₀W₀).2)
  have hlie_step4 := pullback_oneform_lie (fun c => hH_an c q₀ hq₀W₀) hτ_at0
    (hL_diffAt q₀ hq₀W₀ C) (hEf_diffAt q₀ hq₀W₀ b) hkerC
  have hτH0 : DifferentiableAt ℂ (fun q' => τ i (H q')) q₀ := hτ_at0.comp q₀ (hH_diffAt q₀ hq₀W₀)
  have hTEfb_diff : DifferentiableAt ℂ (T (Ef b)) q₀ :=
    hτH0.clm_apply (dvec_vec3_diffAt (fun c => hH_an c q₀ hq₀W₀) (hEf_diffAt q₀ hq₀W₀ b))
  have hLHS4 : k_i q₀ ^ 2 * dvec (L C) (T (Ef b)) q₀ =
      dvec (X C) (G_Ef b) q₀ + 2 * G_X C q₀ * L_Ef b q₀ - 2 * L_X C q₀ * G_Ef b q₀ := by
    have heq : (fun q' => k_i q' ^ 2 * T (Ef b) q') =ᶠ[𝓝 q₀] G_Ef b :=
      Filter.eventually_of_mem (hW₀_open.mem_nhds hq₀W₀) fun q' hq' => hT_Ef q' hq' b
    have hd := dvec_congr_nhds (V := L C) heq
    rw [dvec_mul ((hk_diffAt q₀ hq₀W₀).fun_pow 2) hTEfb_diff, dvec_pow2 (hk_diffAt q₀ hq₀W₀),
      hdvec_L_k q₀ hq₀W₀ C] at hd
    have hL_G : dvec (L C) (G_Ef b) q₀ =
        dvec (X C) (G_Ef b) q₀ + G_X C q₀ * (2 * L_Ef b q₀) := by
      unfold dvec
      change fderiv ℂ (G_Ef b) q₀ (X C q₀ + γ C q₀ • Z q₀) = _
      rw [map_add, map_smul, smul_eq_mul, hγ_eq q₀ hq₀W₀ C]
      exact congrArg (dvec (X C) (G_Ef b) q₀ + G_X C q₀ * ·) (hdvec_Z_GEf q₀ hq₀W₀ b)
    have hTb := hT_Ef q₀ hq₀W₀ b
    linear_combination hd + hL_G - 2 * L_X C q₀ * hTb
  have hRHS4 : k_i q₀ ^ 2 * dvec (L C) (T (Ef b)) q₀ =
      dvec (Ef b) (G_X C) q₀ +
      ∑ c : Index, (ζ₀ * (ω x₀ (C, 0) c b - ω x₀ b c (C, 0)) -
        (ω x₀ (C, 1) c b - ω x₀ b c (C, 1))) * G_Ef c q₀ := by
    change k_i q₀ ^ 2 * dvec (L C) (fun q' => τ i (H q') (dvec (Ef b) H q')) q₀ = _
    rw [hlie_step4]
    have hbr : lieBr (L C) (Ef b) q₀ =
        (∑ c : Index, (ζ₀ * (ω x₀ (C, 0) c b - ω x₀ b c (C, 0)) -
          (ω x₀ (C, 1) c b - ω x₀ b c (C, 1))) • Ef c q₀) -
        dvec (Ef b) (γ C) q₀ • Z q₀ := by
      change lieBr (fun q' => X C q' + γ C q' • Z q') (Ef b) q₀ = _
      rw [lieBr_add_left (hX_diffAt q₀ hq₀W₀ C) ((hγ_diffAt q₀ hq₀W₀ C).fun_smul (hZ_diffAt q₀)),
        lieBr_smul_left (hγ_diffAt q₀ hq₀W₀ C) (hZ_diffAt q₀),
        hlie_Z_Ef q₀ hq₀W₀ b, smul_zero, zero_sub, hlie_X_Ef q₀ hq₀W₀ C b]
      abel
    unfold dvec
    rw [hbr, map_sub, map_sum, map_smul, map_sub, map_sum, map_smul, smul_eq_mul, mul_sub,
      Finset.mul_sum]
    have hsum : (∑ c : Index, k_i q₀ ^ 2 *
        τ i (H q₀) (fderiv ℂ H q₀ ((ζ₀ * (ω x₀ (C, 0) c b - ω x₀ b c (C, 0)) -
          (ω x₀ (C, 1) c b - ω x₀ b c (C, 1))) • Ef c q₀))) =
        ∑ c : Index, (ζ₀ * (ω x₀ (C, 0) c b - ω x₀ b c (C, 0)) -
          (ω x₀ (C, 1) c b - ω x₀ b c (C, 1))) * G_Ef c q₀ := by
      apply Finset.sum_congr rfl; intro c _
      rw [map_smul, map_smul, smul_eq_mul]
      have hTc := hT_Ef q₀ hq₀W₀ c
      dsimp only [T, dvec] at hTc
      linear_combination (ζ₀ * (ω x₀ (C, 0) c b - ω x₀ b c (C, 0)) -
        (ω x₀ (C, 1) c b - ω x₀ b c (C, 1))) * hTc
    rw [hsum]
    have hγ_congr : dvec (Ef b) (γ C) q₀ = dvec (Ef b) (G_X C) q₀ :=
      dvec_congr_nhds (Filter.eventually_of_mem (hW₀_open.mem_nhds hq₀W₀) fun q' hq' => hγ_eq q' hq' C)
    have hc := hcentral q₀ hq₀W₀
    dsimp only [dvec] at hγ_congr hc ⊢
    rw [hγ_congr]
    linear_combination -fderiv ℂ (G_X C) q₀ (Ef b q₀) * hc
  -- Translate `dvec (Ef a) (G_Ef b') q₀` to `coordPartial` and match `hBetaCurv`
  have hdvec_Ef_GEf : ∀ (a b' : Index),
      dvec (Ef a) (G_Ef b') q₀ =
        gB (fun p' q' => ∑ s : Index, E₀ x₀ s a * coordPartial s (fun y => β y b' p' q') x₀) ζ₀ := by
    intro a b'
    have hb : ∀ p' q', DifferentiableAt ℂ (fun p : P => β p.1 b' p' q') q₀ := fun p' q' =>
      ((hβ_an b' p' q' q₀.1 hx₀).differentiableAt).comp q₀ differentiableAt_fst
    have hdb : ∀ p' q', dvec (Ef a) (fun p : P => β p.1 b' p' q') q₀ =
        ∑ s : Index, E₀ x₀ s a * coordPartial s (fun y => β y b' p' q') x₀ := fun p' q' =>
      dvec_base_fst (V := fun y m => E₀ y m a) (p := q₀) (hβ_an b' p' q' q₀.1 hx₀).differentiableAt
    have hdsnd : dvec (Ef a) (fun p : P => p.2) q₀ = 0 := dvec_base_snd (fun y m => E₀ y m a) q₀
    dsimp only [G_Ef, gB]
    rw [dvec_sub ((hb 0 1).fun_sub (((differentiableAt_const (2 : ℂ)).fun_mul differentiableAt_snd).fun_mul (hb 0 0)))
          ((differentiableAt_snd.fun_pow 2).fun_mul (hb 1 0)),
        dvec_sub (hb 0 1) (((differentiableAt_const (2 : ℂ)).fun_mul differentiableAt_snd).fun_mul (hb 0 0)),
        dvec_mul ((differentiableAt_const (2 : ℂ)).fun_mul differentiableAt_snd) (hb 0 0),
        dvec_mul (differentiableAt_const (2 : ℂ)) differentiableAt_snd,
        dvec_mul (differentiableAt_snd.fun_pow 2) (hb 1 0),
        dvec_pow2 differentiableAt_snd, dvec_const, hdsnd, hdb 0 1, hdb 0 0, hdb 1 0]
    ring
  have hdvec_XC_GEf : dvec (X C) (G_Ef b) q₀ =
      ζ₀ * dvec (Ef (C, 0)) (G_Ef b) q₀ - dvec (Ef (C, 1)) (G_Ef b) q₀ := by
    unfold dvec
    change fderiv ℂ (G_Ef b) q₀ (ζ₀ • Ef (C, 0) q₀ - Ef (C, 1) q₀) = _
    rw [map_sub, map_smul, smul_eq_mul]
  have hdvec_Efb_GX : dvec (Ef b) (G_X C) q₀ =
      ζ₀ * dvec (Ef b) (G_Ef (C, 0)) q₀ - dvec (Ef b) (G_Ef (C, 1)) q₀ := by
    dsimp only [G_X]
    rw [dvec_sub (differentiableAt_snd.fun_mul (hG_Ef_diffAt q₀ hq₀W₀ (C, 0)))
          (hG_Ef_diffAt q₀ hq₀W₀ (C, 1)),
      dvec_mul differentiableAt_snd (hG_Ef_diffAt q₀ hq₀W₀ (C, 0)),
      dvec_base_snd (fun y m => E₀ y m b) q₀]
    ring
  have hcomm_comb : 2 * G_X C q₀ * L_Ef b q₀ - 2 * L_X C q₀ * G_Ef b q₀ =
      ζ₀ * gB (β x₀ (C, 0) * β x₀ b - β x₀ b * β x₀ (C, 0)) ζ₀ -
      gB (β x₀ (C, 1) * β x₀ b - β x₀ b * β x₀ (C, 1)) ζ₀ := by
    have hc0 := gB_comm_traceFree (hDecomp x₀ hx₀ (C, 0)).2.1 (hDecomp x₀ hx₀ b).2.1 ζ₀
    have hc1 := gB_comm_traceFree (hDecomp x₀ hx₀ (C, 1)).2.1 (hDecomp x₀ hx₀ b).2.1 ζ₀
    dsimp only [G_X, L_X, G_Ef, L_Ef]
    linear_combination ζ₀ * hc0 - hc1
  have hcurv_eq : ∀ a : Index,
      gB (fun p' q' => ∑ s : Index, E₀ x₀ s a * coordPartial s (fun y => β y b p' q') x₀) ζ₀ -
      gB (fun p' q' => ∑ s : Index, E₀ x₀ s b * coordPartial s (fun y => β y a p' q') x₀) ζ₀ +
      gB (β x₀ a * β x₀ b - β x₀ b * β x₀ a) ζ₀ -
      (∑ c : Index, (ω x₀ a c b - ω x₀ b c a) * gB (β x₀ c) ζ₀) =
      gB (SpinConnectionAlgebra.beta
        (fun e c => ∑ d : Index, metricInverse e d * framedCurvature g₀ E₀ x₀ a b c d)) ζ₀ := by
    intro a
    have h01 := hBetaCurv x₀ hx₀ a b 0 1
    have h00 := hBetaCurv x₀ hx₀ a b 0 0
    have h10 := hBetaCurv x₀ hx₀ a b 1 0
    have hsum_gB : (∑ c : Index, (ω x₀ a c b - ω x₀ b c a) * gB (β x₀ c) ζ₀) =
        (∑ c : Index, (ω x₀ a c b - ω x₀ b c a) * β x₀ c 0 1) -
        2 * ζ₀ * (∑ c : Index, (ω x₀ a c b - ω x₀ b c a) * β x₀ c 0 0) -
        ζ₀ ^ 2 * (∑ c : Index, (ω x₀ a c b - ω x₀ b c a) * β x₀ c 1 0) := by
      dsimp only [gB]
      have h1 : ∀ c : Index,
          (ω x₀ a c b - ω x₀ b c a) * (β x₀ c 0 1 - 2 * ζ₀ * β x₀ c 0 0 - ζ₀ ^ 2 * β x₀ c 1 0) =
          (ω x₀ a c b - ω x₀ b c a) * β x₀ c 0 1 -
          2 * ζ₀ * ((ω x₀ a c b - ω x₀ b c a) * β x₀ c 0 0) -
          ζ₀ ^ 2 * ((ω x₀ a c b - ω x₀ b c a) * β x₀ c 1 0) := fun c => by ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum_gB]
    dsimp only [gB]
    linear_combination h01 - 2 * ζ₀ * h00 - ζ₀ ^ 2 * h10
  have hzero_step4 :
      dvec (X C) (G_Ef b) q₀ + 2 * G_X C q₀ * L_Ef b q₀ - 2 * L_X C q₀ * G_Ef b q₀ -
      (dvec (Ef b) (G_X C) q₀ +
        ∑ c : Index, (ζ₀ * (ω x₀ (C, 0) c b - ω x₀ b c (C, 0)) -
          (ω x₀ (C, 1) c b - ω x₀ b c (C, 1))) * G_Ef c q₀) = 0 := by
    linear_combination hRHS4 - hLHS4
  rw [hdvec_XC_GEf, hdvec_Efb_GX, hdvec_Ef_GEf (C, 0) b, hdvec_Ef_GEf (C, 1) b,
    hdvec_Ef_GEf b (C, 0), hdvec_Ef_GEf b (C, 1)] at hzero_step4
  have hsum_split :
      (∑ c : Index, (ζ₀ * (ω x₀ (C, 0) c b - ω x₀ b c (C, 0)) -
        (ω x₀ (C, 1) c b - ω x₀ b c (C, 1))) * G_Ef c q₀) =
      ζ₀ * (∑ c : Index, (ω x₀ (C, 0) c b - ω x₀ b c (C, 0)) * gB (β x₀ c) ζ₀) -
      (∑ c : Index, (ω x₀ (C, 1) c b - ω x₀ b c (C, 1)) * gB (β x₀ c) ζ₀) := by
    dsimp only [G_Ef, q₀]
    have h1 : ∀ c : Index,
        (ζ₀ * (ω x₀ (C, 0) c b - ω x₀ b c (C, 0)) -
          (ω x₀ (C, 1) c b - ω x₀ b c (C, 1))) * gB (β x₀ c) ζ₀ =
        ζ₀ * ((ω x₀ (C, 0) c b - ω x₀ b c (C, 0)) * gB (β x₀ c) ζ₀) -
        ((ω x₀ (C, 1) c b - ω x₀ b c (C, 1)) * gB (β x₀ c) ζ₀) := fun c => by ring
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum_split] at hzero_step4
  have hc0 := hcurv_eq (C, 0)
  have hc1 := hcurv_eq (C, 1)
  have hfinal : ζ₀ * gB (SpinConnectionAlgebra.beta
      (fun e c => ∑ d : Index, metricInverse e d * framedCurvature g₀ E₀ x₀ (C, 0) b c d)) ζ₀ -
    gB (SpinConnectionAlgebra.beta
      (fun e c => ∑ d : Index, metricInverse e d * framedCurvature g₀ E₀ x₀ (C, 1) b c d)) ζ₀ = 0 := by
    linear_combination hzero_step4 - hcomm_comb - ζ₀ * hc0 + hc1
  dsimp only [gB] at hfinal ⊢
  linear_combination hfinal

/-! ### Part 4: Normal-coordinate pullback, negative record vanishing, and physical scale transfer -/

private def transform4 (P : Matrix Index Index ℂ) (C : OrderZeroCurvature.Tensor) :
    OrderZeroCurvature.Tensor := fun a b c d =>
  ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
    C a' b' c' d' * P a' a * P b' b * P c' c * P d' d

private lemma transform4_one (C : OrderZeroCurvature.Tensor) (a b c d : Index) :
    transform4 1 C a b c d = C a b c d := by
  unfold transform4
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single c]
      · rw [Finset.sum_eq_single d]
        · simp
        · intro d' _ hd'; simp [Matrix.one_apply_ne hd']
        · intro h; exact absurd (Finset.mem_univ d) h
      · intro c' _ hc'; apply Finset.sum_eq_zero; intro d' _; simp [Matrix.one_apply_ne hc']
      · intro h; exact absurd (Finset.mem_univ c) h
    · intro b' _ hb'
      apply Finset.sum_eq_zero; intro c' _; apply Finset.sum_eq_zero; intro d' _
      simp [Matrix.one_apply_ne hb']
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro a' _ ha'
    apply Finset.sum_eq_zero; intro b' _; apply Finset.sum_eq_zero; intro c' _
    apply Finset.sum_eq_zero; intro d' _; simp [Matrix.one_apply_ne ha']
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma transform4_mul (C : OrderZeroCurvature.Tensor)
    (A B : Matrix Index Index ℂ) (a b c d : Index) :
    transform4 (A * B) C a b c d = transform4 B (transform4 A C) a b c d := by
  unfold transform4
  have hterm : ∀ q r s t : Index,
      C q r s t * (A * B) q a * (A * B) r b * (A * B) s c * (A * B) t d =
      ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
        (C q r s t * A q a' * A r b' * A s c' * A t d') *
          B a' a * B b' b * B c' c * B d' d := by
    intro q r s t
    calc
      C q r s t * (A * B) q a * (A * B) r b * (A * B) s c * (A * B) t d
        = (∑ a', C q r s t * (A q a' * B a' a)) * (A * B) r b * (A * B) s c * (A * B) t d := by
            rw [Matrix.mul_apply, Finset.mul_sum]
      _ = ∑ a', (C q r s t * (A q a' * B a' a)) * (A * B) r b * (A * B) s c * (A * B) t d := by
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      _ = ∑ a', ∑ b', (C q r s t * (A q a' * B a' a)) * (A r b' * B b' b) * (A * B) s c * (A * B) t d := by
            apply Finset.sum_congr rfl; intro a' _
            rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      _ = ∑ a', ∑ b', ∑ c', (C q r s t * (A q a' * B a' a)) * (A r b' * B b' b) * (A s c' * B c' c) * (A * B) t d := by
            apply Finset.sum_congr rfl; intro a' _; apply Finset.sum_congr rfl; intro b' _
            rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      _ = ∑ a', ∑ b', ∑ c', ∑ d',
            (C q r s t * A q a' * A r b' * A s c' * A t d') * B a' a * B b' b * B c' c * B d' d := by
            apply Finset.sum_congr rfl; intro a' _; apply Finset.sum_congr rfl; intro b' _
            apply Finset.sum_congr rfl; intro c' _
            rw [Matrix.mul_apply, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro d' _; ring
  simp_rw [hterm]
  have hpull : ∀ (F : Index → Index → Index → Index → Index → Index → Index → Index → ℂ),
      (∑ q, ∑ r, ∑ s, ∑ t, ∑ a', ∑ b', ∑ c', ∑ d', F q r s t a' b' c' d') =
      ∑ a', ∑ b', ∑ c', ∑ d', ∑ q, ∑ r, ∑ s, ∑ t, F q r s t a' b' c' d' := by
    intro F
    have h1 : ∀ (H : Index → Index → Index → Index → Index → ℂ),
        (∑ q, ∑ r, ∑ s, ∑ t, ∑ x, H q r s t x) =
        ∑ x, ∑ q, ∑ r, ∑ s, ∑ t, H q r s t x := by
      intro H
      trans (∑ q, ∑ r, ∑ s, ∑ x, ∑ t, H q r s t x)
      · exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      trans (∑ q, ∑ r, ∑ x, ∑ s, ∑ t, H q r s t x)
      · exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm
      trans (∑ q, ∑ x, ∑ r, ∑ s, ∑ t, H q r s t x)
      · exact Finset.sum_congr rfl fun q _ => Finset.sum_comm
      exact Finset.sum_comm
    rw [h1 (fun q r s t a' => ∑ b', ∑ c', ∑ d', F q r s t a' b' c' d')]
    apply Finset.sum_congr rfl; intro a' _
    rw [h1 (fun q r s t b' => ∑ c', ∑ d', F q r s t a' b' c' d')]
    apply Finset.sum_congr rfl; intro b' _
    rw [h1 (fun q r s t c' => ∑ d', F q r s t a' b' c' d')]
    apply Finset.sum_congr rfl; intro c' _
    exact h1 (fun q r s t d' => F q r s t a' b' c' d')
  rw [hpull]
  apply Finset.sum_congr rfl; intro a' _
  apply Finset.sum_congr rfl; intro b' _
  apply Finset.sum_congr rfl; intro c' _
  apply Finset.sum_congr rfl; intro d' _
  simp only [Finset.sum_mul]

private lemma coordPartial_congr_nhds_bg {f₁ f₂ : Point → ℂ} {x : Point} {i : Index}
    (h : f₁ =ᶠ[𝓝 x] f₂) : coordPartial i f₁ x = coordPartial i f₂ x := by
  have ht : Tendsto (shift x i) (𝓝 (0 : ℂ)) (𝓝 x) := by
    simpa only [shift_zero] using ((continuous_shift x i).continuousAt (x := (0 : ℂ))).tendsto
  exact Filter.EventuallyEq.deriv_eq (ht.eventually h)

private lemma curvature_congr_nhds {g₁ g₂ : MetricField} {x : Point}
    (h : g₁ =ᶠ[𝓝 x] g₂) (a b c d : Index) :
    curvature g₁ (ordinaryMetricInverse g₁) x a b c d =
      curvature g₂ (ordinaryMetricInverse g₂) x a b c d := by
  have hinv : ordinaryMetricInverse g₁ =ᶠ[𝓝 x] ordinaryMetricInverse g₂ :=
    h.mono fun y hy => by change (g₁ y)⁻¹ = (g₂ y)⁻¹; rw [hy]
  have hfirst : ∀ i b' c', (fun y => metricFirst g₁ y i b' c') =ᶠ[𝓝 x]
      (fun y => metricFirst g₂ y i b' c') := fun i b' c' =>
    h.eventually_nhds.mono fun y hy =>
      coordPartial_congr_nhds_bg (hy.mono fun z hz => congrFun (congrFun hz b') c')
  have hconn : ∀ b' c' m,
      (fun y => connection g₁ (ordinaryMetricInverse g₁) y b' c' m) =ᶠ[𝓝 x]
      (fun y => connection g₂ (ordinaryMetricInverse g₂) y b' c' m) := by
    intro b' c' m
    have hlow : ∀ n, (fun y => CoordinateCurvature.lowerConnection (metricFirst g₁ y) b' c' n) =ᶠ[𝓝 x]
        (fun y => CoordinateCurvature.lowerConnection (metricFirst g₂ y) b' c' n) := fun n => by
      filter_upwards [hfirst b' c' n, hfirst c' b' n, hfirst n b' c'] with y h1 h2 h3
      simp only [CoordinateCurvature.lowerConnection, h1, h2, h3]
    filter_upwards [hinv, eventually_all.mpr hlow] with y hyinv hylow
    simp only [connection, Matrix.mulVec, dotProduct, hyinv, hylow]
  have hrc : ∀ m, raisedCurvature g₁ (ordinaryMetricInverse g₁) x a b c m =
      raisedCurvature g₂ (ordinaryMetricInverse g₂) x a b c m := by
    intro m
    have h1 := coordPartial_congr_nhds_bg (i := a) (hconn b c m)
    have h2 := coordPartial_congr_nhds_bg (i := b) (hconn a c m)
    have h3 : ∀ a' b' m', connection g₁ (ordinaryMetricInverse g₁) x a' b' m' =
        connection g₂ (ordinaryMetricInverse g₂) x a' b' m' :=
      fun a' b' m' => (hconn a' b' m').self_of_nhds
    simp only [raisedCurvature, h1, h2, h3]
  simp only [curvature, h.self_of_nhds, hrc]

private lemma ricci_congr_nhds {g₁ g₂ : MetricField} {x : Point}
    (h : g₁ =ᶠ[𝓝 x] g₂) (b c : Index) :
    WaveMetricGeometry.ricci g₁ (ordinaryMetricInverse g₁) x b c =
      WaveMetricGeometry.ricci g₂ (ordinaryMetricInverse g₂) x b c := by
  have hinvx : ordinaryMetricInverse g₁ x = ordinaryMetricInverse g₂ x := by
    change (g₁ x)⁻¹ = (g₂ x)⁻¹; rw [h.self_of_nhds]
  simp only [WaveMetricGeometry.ricci, hinvx]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro d _
  rw [curvature_congr_nhds h a b c d]

private lemma det_eq_one_on_ball {r : ℝ} (hr : 0 < r) {f : Point → ℂ}
    (hcont : ContinuousOn f (Metric.ball (0 : Point) r))
    (hf0 : f 0 = 1) (hpm : ∀ y ∈ Metric.ball (0 : Point) r, f y = 1 ∨ f y = -1) :
    ∀ y ∈ Metric.ball (0 : Point) r, f y = 1 := by
  intro y hy
  rcases hpm y hy with h1 | hm1
  · exact h1
  · exfalso
    have hconn : IsPreconnected (f '' Metric.ball (0 : Point) r) :=
      (convex_ball (0 : Point) r).isPreconnected.image f hcont
    let V₁ : Set ℂ := Metric.ball (1 : ℂ) 1
    let V₂ : Set ℂ := Metric.ball (-1 : ℂ) 1
    have hsub : f '' Metric.ball (0 : Point) r ⊆ V₁ ∪ V₂ := by
      rintro z ⟨w, hw, rfl⟩
      rcases hpm w hw with h | h
      · left; rw [h]; exact Metric.mem_ball_self one_pos
      · right; rw [h]; exact Metric.mem_ball_self one_pos
    have hne1 : ((f '' Metric.ball (0 : Point) r) ∩ V₁).Nonempty :=
      ⟨1, ⟨0, Metric.mem_ball_self hr, hf0⟩, Metric.mem_ball_self one_pos⟩
    have hne2 : ((f '' Metric.ball (0 : Point) r) ∩ V₂).Nonempty :=
      ⟨-1, ⟨y, hy, hm1⟩, Metric.mem_ball_self one_pos⟩
    obtain ⟨z, _, hz1, hz2⟩ := hconn V₁ V₂ Metric.isOpen_ball Metric.isOpen_ball hsub hne1 hne2
    have hd1 : dist z (1 : ℂ) < 1 := Metric.mem_ball.mp hz1
    have hd2 : dist z (-1 : ℂ) < 1 := Metric.mem_ball.mp hz2
    have htri : dist (1 : ℂ) (-1 : ℂ) ≤ dist (1 : ℂ) z + dist z (-1 : ℂ) := dist_triangle 1 z (-1)
    have hd12 : dist (1 : ℂ) (-1 : ℂ) = 2 := by
      rw [Complex.dist_eq]
      norm_num
    rw [dist_comm (1 : ℂ) z] at htri
    linarith

private lemma physicalScale_of_scale_frame
    {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {r₀ : ℝ} {g₀ : MetricField} {E₀ : Point → Matrix Index Index ℂ}
    {u : MPt → SpinIndex → Bool → ℂ → ι → (Fin 3 → ℂ)}
    {k : MPt → Bool → ℂ → ι → ℂ}
    (hAtlas : IsHoloAtlas 3 U O φ) (hr₀ : 0 < r₀)
    (hℓ_hol : ∀ a, IsAtlasHolOn O φ (Metric.ball (0 : MPt) r₀ ×ˢ Set.univ)
      (fun p : MPt × ℂ => ℓ p.1 a p.2))
    (hg₀_an : ∀ i j, AnalyticOnNhd ℂ (fun x => g₀ x i j) (Metric.ball (0 : MPt) r₀))
    (hE₀_orth : ∀ x ∈ Metric.ball (0 : MPt) r₀, (E₀ x)ᵀ * g₀ x * E₀ x = metric)
    (hCal : ∀ x ∈ Metric.ball (0 : MPt) r₀,
      IsLineEmbedding O φ (ℓ x) ∧
      IsOrdinaryMarking O φ (fun y => ℓ (x + (E₀ x).mulVec y)) (u x) ∧
      IsLineCentralCalibration O φ lam τ (ℓ x) (k x) ∧
      IsOrdinaryRootCalibration O φ (fun y => ℓ (x + (E₀ x).mulVec y)) aK (k x) (u x)) :
    IsOrdinaryPhysicalScale O φ ℓ lam aK τ g₀ := by
  refine ⟨fun i j => hg₀_an i j 0 (Metric.mem_ball_self hr₀), ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : MPt) hr₀] with x hx
  let EL : MPt →L[ℂ] MPt := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (E₀ x))
  let m : MPt → Bool → ℂ → ι × (Fin 3 → ℂ) := fun y => ℓ (x + EL y)
  have hm0 : m 0 = ℓ x := by funext a ζ; simp only [m, map_zero, add_zero]
  have haff_cont : Continuous (fun y : MPt => x + EL y) := continuous_const.add EL.continuous
  have hW_mem : (fun y : MPt => x + EL y) ⁻¹' Metric.ball (0 : MPt) r₀ ∈ 𝓝 (0 : MPt) :=
    haff_cont.continuousAt.preimage_mem_nhds
      (by simpa only [map_zero, add_zero] using Metric.isOpen_ball.mem_nhds hx)
  obtain ⟨W, hW_sub, hW_open, h0W⟩ := mem_nhds_iff.mp hW_mem
  have hm_hol : ∀ a, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun p : MPt × ℂ => m p.1 a p.2) := by
    intro a p hp
    let ψ : MPt × ℂ → MPt × ℂ := fun q => (x + EL q.1, q.2)
    have hψ_diff : Differentiable ℂ ψ :=
      ((differentiable_const x).add (EL.differentiable.comp differentiable_fst)).prodMk
        differentiable_snd
    obtain ⟨j, hj_in, hj_diff⟩ := hℓ_hol a (ψ p) ⟨hW_sub hp.1, Set.mem_univ _⟩
    exact ⟨j, hψ_diff.continuous.continuousAt.preimage_mem_nhds hj_in, hj_diff.comp p (hψ_diff p)⟩
  have hCal_x := hCal x hx
  refine ⟨EL, m, k x, u x, ?_, ⟨W, hW_open.mem_nhds h0W, hm_hol⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro v v'
    have hsum : ∀ c d : Index, EL v c * g₀ x c d * EL v' d =
        ∑ a, ∑ b, v a * (E₀ x c a * g₀ x c d * E₀ x d b) * v' b := by
      intro c d
      simp only [EL, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hbil : ∀ M : Matrix Index Index ℂ,
        ∑ a, ∑ b, v a * (((E₀ x)ᵀ * M * E₀ x) a b) * v' b =
          ∑ c, ∑ d, ∑ a, ∑ b, v a * (E₀ x c a * M c d * E₀ x d b) * v' b := by
      intro M
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      calc ∑ a, ∑ b, ∑ d, ∑ c, v a * (E₀ x c a * M c d * E₀ x d b) * v' b
          = ∑ a, ∑ d, ∑ b, ∑ c, v a * (E₀ x c a * M c d * E₀ x d b) * v' b :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ d, ∑ a, ∑ b, ∑ c, v a * (E₀ x c a * M c d * E₀ x d b) * v' b := Finset.sum_comm
        _ = ∑ d, ∑ a, ∑ c, ∑ b, v a * (E₀ x c a * M c d * E₀ x d b) * v' b :=
              Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ d, ∑ c, ∑ a, ∑ b, v a * (E₀ x c a * M c d * E₀ x d b) * v' b :=
              Finset.sum_congr rfl fun d _ => Finset.sum_comm
        _ = ∑ c, ∑ d, ∑ a, ∑ b, v a * (E₀ x c a * M c d * E₀ x d b) * v' b := Finset.sum_comm
    calc ∑ c, ∑ d, EL v c * g₀ x c d * EL v' d
        = ∑ c, ∑ d, ∑ a, ∑ b, v a * (E₀ x c a * g₀ x c d * E₀ x d b) * v' b :=
            Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => hsum c d
      _ = ∑ a, ∑ b, v a * (((E₀ x)ᵀ * g₀ x * E₀ x) a b) * v' b := (hbil (g₀ x)).symm
      _ = ∑ a, ∑ b, v a * metric a b * v' b := by rw [hE₀_orth x hx]
  · filter_upwards [hW_open.mem_nhds h0W] with y hy a ζ
    refine ⟨a, ζ, ?_⟩
    obtain ⟨j, hj_in, _⟩ := hℓ_hol a (x + EL y, ζ) ⟨hW_sub hy, Set.mem_univ _⟩
    have h_in_U : (ℓ (x + EL y) a ζ).2 ∈ U (ℓ (x + EL y) a ζ).1 :=
      (hAtlas.2.1 (ℓ (x + EL y) a ζ).1 j).2 hj_in.self_of_nhds
    exact ⟨by rwa [(hAtlas.2.2.1 _).1], (hAtlas.2.2.1 _).2 _ h_in_U⟩
  · simpa only [hm0] using hCal_x.1
  · exact hCal_x.2.1
  · simpa only [hm0] using hCal_x.2.2.1
  · exact hCal_x.2.2.2

private lemma normal_coord_negative_record_zero
    (hAlg : T_7_1_spin_curvature_algebra)
    (hNorm : T_4_1_exists_normal_isometric)
    (hRad : T_4_1_radial_frame_exists)
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    {Λ₀ : ℂ} {r₀ : ℝ} {g₀ : MetricField} {E₀ : Point → Matrix Index Index ℂ}
    (hr₀ : 0 < r₀)
    (hg₀_an : ∀ i j, AnalyticOnNhd ℂ (fun x => g₀ x i j) (Metric.ball (0 : Point) r₀))
    (hg₀_sym : ∀ x ∈ Metric.ball (0 : Point) r₀, ∀ i j, g₀ x i j = g₀ x j i)
    (hE₀_an : ∀ i j, AnalyticOnNhd ℂ (fun x => E₀ x i j) (Metric.ball (0 : Point) r₀))
    (hE₀_0 : E₀ 0 = 1)
    (hE₀_orth : ∀ x ∈ Metric.ball (0 : Point) r₀,
      IsUnit (E₀ x).det ∧ (E₀ x)ᵀ * g₀ x * E₀ x = metric)
    (hEin_g₀ : IsMarkedEinsteinGerm Λ₀ g₀)
    (hSO4_van : ∀ x ∈ Metric.ball (0 : Point) r₀, ∀ P : Matrix Index Index ℂ,
      Pᵀ * metric * P = metric → P.det = 1 →
      ∀ A B C' D : SpinIndex,
        OrderZeroCurvature.readMinus
          (OrderZeroCurvature.weylPart Λ₀ (transform4 P (framedCurvature g₀ E₀ x))) A B C' D = 0) :
    ∀ r : ℕ, germMinusRecord Λ₀ g₀ r = 0 := by
  obtain ⟨h, ρ, hEin_h, hNorm_h, hIso_g₀h, hIso_hg₀⟩ := hNorm Λ₀ g₀ hEin_g₀
  obtain ⟨s, hs, hsρ, E_h, hRad_h⟩ := hRad Λ₀ h ρ hNorm_h
  obtain ⟨χ, hχ_an0, hχ0, hDχ0, hpb⟩ := hIso_hg₀
  have hχ_ball : ∀ᶠ y in 𝓝 (0 : Point), χ y ∈ Metric.ball (0 : Point) r₀ :=
    hχ_an0.continuousAt.tendsto.eventually_mem
      (by simpa only [hχ0] using Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
  have hnear : ∀ᶠ y in 𝓝 (0 : Point),
      AnalyticAt ℂ χ y ∧ χ y ∈ Metric.ball (0 : Point) r₀ ∧
        ActualNonlinearMetricPullback.pullback χ g₀ y = h y := by
    filter_upwards [hχ_an0.eventually_analyticAt, hχ_ball, hpb] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hnear
  let s' : ℝ := min s δ
  have hs' : 0 < s' := lt_min hs hδ
  have hs's : s' ≤ s := min_le_left s δ
  have hs'ρ : s' ≤ ρ := hs's.trans hsρ
  have hs'δ : s' ≤ δ := min_le_right s δ
  have hRad_s' : IsRadialFrameOn h s' E_h :=
    ⟨hRad_h.1, fun y hy => hRad_h.2 y (Metric.ball_subset_ball hs's hy)⟩
  let Pmat : Point → Matrix Index Index ℂ := fun y =>
    (E₀ (χ y))⁻¹ * ActualNonlinearMetricPullback.jacobian χ y * E_h y
  have hP0 : Pmat 0 = 1 := by
    have h1inv : (1 : Matrix Index Index ℂ)⁻¹ = 1 := by
      rw [Matrix.inv_def, Matrix.det_one, Matrix.adjugate_one]
      simp
    have hJ0 : ActualNonlinearMetricPullback.jacobian χ 0 = 1 := by
      ext a i
      rw [ActualNonlinearMetricPullback.jacobian_apply, hDχ0.fderiv]
      simp [Matrix.one_apply, Pi.single_apply]
    simp only [Pmat, hχ0, hE₀_0, h1inv, hJ0, hRad_h.1, Matrix.mul_one]
  have hP_orth : ∀ y ∈ Metric.ball (0 : Point) s', (Pmat y)ᵀ * metric * Pmat y = metric := by
    intro y hy
    have hy' := hδ_sub (Metric.ball_subset_ball hs'δ hy)
    have hE_u : IsUnit (E₀ (χ y)).det := (hE₀_orth (χ y) hy'.2.1).1
    have hE_gr : (E₀ (χ y))ᵀ * g₀ (χ y) * E₀ (χ y) = metric := (hE₀_orth (χ y) hy'.2.1).2
    have hE_invR : E₀ (χ y) * (E₀ (χ y))⁻¹ = 1 := Matrix.mul_nonsing_inv _ hE_u
    have hE_invT : ((E₀ (χ y))⁻¹)ᵀ * (E₀ (χ y))ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hE_invR, Matrix.transpose_one]
    have hg_eq : ((E₀ (χ y))⁻¹)ᵀ * metric * (E₀ (χ y))⁻¹ = g₀ (χ y) := by
      calc
        ((E₀ (χ y))⁻¹)ᵀ * metric * (E₀ (χ y))⁻¹
          = ((E₀ (χ y))⁻¹)ᵀ * ((E₀ (χ y))ᵀ * g₀ (χ y) * E₀ (χ y)) * (E₀ (χ y))⁻¹ := by rw [hE_gr]
        _ = (((E₀ (χ y))⁻¹)ᵀ * (E₀ (χ y))ᵀ) * g₀ (χ y) * (E₀ (χ y) * (E₀ (χ y))⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = 1 * g₀ (χ y) * 1 := by rw [hE_invT, hE_invR]
        _ = g₀ (χ y) := by rw [Matrix.one_mul, Matrix.mul_one]
    have hEh_gr : (E_h y)ᵀ * h y * E_h y = metric := (hRad_s'.2 y hy).2.1
    calc
      (Pmat y)ᵀ * metric * Pmat y
        = (E_h y)ᵀ * ((ActualNonlinearMetricPullback.jacobian χ y)ᵀ *
            (((E₀ (χ y))⁻¹)ᵀ * metric * (E₀ (χ y))⁻¹) *
            ActualNonlinearMetricPullback.jacobian χ y) * E_h y := by
            simp only [Pmat, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (E_h y)ᵀ * ActualNonlinearMetricPullback.pullback χ g₀ y * E_h y := by
            rw [hg_eq]; rfl
      _ = (E_h y)ᵀ * h y * E_h y := by rw [hy'.2.2]
      _ = metric := hEh_gr
  have hP_det : ∀ y ∈ Metric.ball (0 : Point) s', (Pmat y).det = 1 := by
    have hcont : ContinuousOn (fun y => (Pmat y).det) (Metric.ball (0 : Point) s') := by
      have hentry : ∀ a b : Index, ContinuousOn (fun y => Pmat y a b) (Metric.ball (0 : Point) s') := by
        intro a b y hy
        have hy' := hδ_sub (Metric.ball_subset_ball hs'δ hy)
        have hEinv_an : ∀ p q : Index, AnalyticAt ℂ (fun z => (E₀ (χ z))⁻¹ p q) y := fun p q =>
          (AnalyticMatrixInverse.analyticAt_inverse_component E₀
            (fun i j => hE₀_an i j (χ y) hy'.2.1)
            (isUnit_iff_ne_zero.mp (hE₀_orth (χ y) hy'.2.1).1) p q).comp hy'.1
        have hJ_an : ∀ p q : Index, AnalyticAt ℂ (fun z => ActualNonlinearMetricPullback.jacobian χ z p q) y := by
          intro p q
          obtain ⟨ps, r_ps, hps⟩ := hy'.1
          exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p).comp
            (ContinuousLinearMap.apply ℂ Point (Pi.single q (1 : ℂ)))).comp_hasFPowerSeriesOnBall
              hps.fderiv).analyticAt
        have hEh_an : ∀ p q : Index, AnalyticAt ℂ (fun z => E_h z p q) y := (hRad_s'.2 y hy).1
        have hP_an : AnalyticAt ℂ (fun z => Pmat z a b) y := by
          change AnalyticAt ℂ (fun z => ∑ q : Index,
            (∑ p : Index, (E₀ (χ z))⁻¹ a p * ActualNonlinearMetricPullback.jacobian χ z p q) *
              E_h z q b) y
          exact Finset.analyticAt_fun_sum Finset.univ fun q _ =>
            (Finset.analyticAt_fun_sum Finset.univ fun p _ =>
              (hEinv_an a p).fun_mul (hJ_an p q)).fun_mul (hEh_an q b)
        exact hP_an.continuousAt.continuousWithinAt
      have hdet_eq : (fun y => (Pmat y).det) =
          fun y => ∑ σ : Equiv.Perm Index, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j : Index, Pmat y (σ j) j := by
        funext y
        rw [Matrix.det_apply]
        apply Finset.sum_congr rfl; intro σ _
        rw [Units.smul_def, zsmul_eq_mul]
      rw [hdet_eq]
      exact continuousOn_finsetSum Finset.univ fun σ _ =>
        continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun j _ => hentry (σ j) j)
    have hpm : ∀ y ∈ Metric.ball (0 : Point) s', (Pmat y).det = 1 ∨ (Pmat y).det = -1 := by
      intro y hy
      have hdet_eq := congrArg Matrix.det (hP_orth y hy)
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet_eq
      have hmdet : (metric : Matrix Index Index ℂ).det ≠ 0 := by
        intro h0
        have h1 : (metric * metric).det = 1 := by rw [metric_mul_self, Matrix.det_one]
        rw [Matrix.det_mul, h0, zero_mul] at h1
        exact zero_ne_one h1
      have hsq : ((Pmat y).det ^ 2 - 1) * (metric : Matrix Index Index ℂ).det = 0 := by
        linear_combination hdet_eq
      have hsq0 : (Pmat y).det ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hmdet)
      exact sq_eq_one_iff.mp hsq0
    exact det_eq_one_on_ball hs' hcont (by rw [hP0, Matrix.det_one]) hpm
  -- Show `negativeWeylSpinor Λ₀ h E_h y = 0` on `Metric.ball 0 s'`
  have hNeg_h : ∀ y ∈ Metric.ball (0 : Point) s', ∀ A B C' D : SpinIndex,
      negativeWeylSpinor Λ₀ h E_h y A B C' D = 0 := by
    intro y hy A B C' D
    have hy' := hδ_sub (Metric.ball_subset_ball hs'δ hy)
    have hpb_nhds : h =ᶠ[𝓝 y] ActualNonlinearMetricPullback.pullback χ g₀ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz =>
        (hδ_sub (Metric.ball_subset_ball hs'δ hz)).2.2.symm
    have hdet_pb : (ActualNonlinearMetricPullback.pullback χ g₀ y).det ≠ 0 := by
      rw [hy'.2.2]
      exact (hNorm_h.2.2 y (Metric.ball_subset_ball hs'ρ hy)).2.1
    have hsym_χy : ∀ᶠ z in 𝓝 (χ y), ∀ p q, g₀ z p q = g₀ z q p :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy'.2.1) (fun z hz => hg₀_sym z hz)
    have hfc_eq : framedCurvature h E_h y =
        transform4 (Pmat y) (framedCurvature g₀ E₀ (χ y)) := by
      funext a b c d
      have hR_pb : ∀ a' b' c' d' : Index,
          ActualFullRiemannJets.riemannJet h 0 y (Sum.elim Fin.elim0 ![a', b', c', d']) =
            transform4 (ActualNonlinearMetricPullback.jacobian χ y)
              (curvature g₀ (ordinaryMetricInverse g₀) (χ y)) a' b' c' d' := by
        intro a' b' c' d'
        change curvature h (ordinaryMetricInverse h) y a' b' c' d' = _
        rw [curvature_congr_nhds hpb_nhds a' b' c' d',
          ActualDoubleCovariantNaturality.full_curvature_formula χ g₀ y hy'.1
            (fun p q => hg₀_an p q (χ y) hy'.2.1) hsym_χy hdet_pb a' b' c' d']
        unfold transform4
        apply Finset.sum_congr rfl; intro q _
        apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro s _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro t _
        ring
      have hJE : ActualNonlinearMetricPullback.jacobian χ y * E_h y = E₀ (χ y) * Pmat y := by
        have hE_u : IsUnit (E₀ (χ y)).det := (hE₀_orth (χ y) hy'.2.1).1
        calc
          ActualNonlinearMetricPullback.jacobian χ y * E_h y
            = 1 * (ActualNonlinearMetricPullback.jacobian χ y * E_h y) := (Matrix.one_mul _).symm
          _ = (E₀ (χ y) * (E₀ (χ y))⁻¹) * (ActualNonlinearMetricPullback.jacobian χ y * E_h y) := by
              rw [Matrix.mul_nonsing_inv _ hE_u]
          _ = E₀ (χ y) * Pmat y := by simp only [Pmat, Matrix.mul_assoc]
      calc
        framedCurvature h E_h y a b c d
          = transform4 (E_h y) (transform4 (ActualNonlinearMetricPullback.jacobian χ y)
              (curvature g₀ (ordinaryMetricInverse g₀) (χ y))) a b c d := by
            change ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
                ActualFullRiemannJets.riemannJet h 0 y (Sum.elim Fin.elim0 ![a', b', c', d']) *
                  E_h y a' a * E_h y b' b * E_h y c' c * E_h y d' d =
              ∑ a' : Index, ∑ b' : Index, ∑ c' : Index, ∑ d' : Index,
                transform4 (ActualNonlinearMetricPullback.jacobian χ y)
                  (curvature g₀ (ordinaryMetricInverse g₀) (χ y)) a' b' c' d' *
                  E_h y a' a * E_h y b' b * E_h y c' c * E_h y d' d
            apply Finset.sum_congr rfl; intro a' _
            apply Finset.sum_congr rfl; intro b' _
            apply Finset.sum_congr rfl; intro c' _
            apply Finset.sum_congr rfl; intro d' _
            rw [hR_pb a' b' c' d']
        _ = transform4 (ActualNonlinearMetricPullback.jacobian χ y * E_h y)
              (curvature g₀ (ordinaryMetricInverse g₀) (χ y)) a b c d :=
            (transform4_mul _ _ _ a b c d).symm
        _ = transform4 (E₀ (χ y) * Pmat y)
              (curvature g₀ (ordinaryMetricInverse g₀) (χ y)) a b c d := by rw [hJE]
        _ = transform4 (Pmat y) (framedCurvature g₀ E₀ (χ y)) a b c d :=
            transform4_mul _ _ _ a b c d
    unfold negativeWeylSpinor
    rw [hfc_eq]
    exact hSO4_van (χ y) hy'.2.1 (Pmat y) (hP_orth y hy) (hP_det y hy) A B C' D
  have hrec_h : ∀ r : ℕ, germMinusRecord Λ₀ h r = 0 :=
    hAlg.2.2 Λ₀ h ρ s' E_h hNorm_h hs' hs'ρ hRad_s' hNeg_h
  have hrec_eq := (hRecInv Λ₀ g₀ h hEin_g₀ hEin_h hIso_g₀h).2
  intro r
  rw [hrec_eq]
  exact hrec_h r

/-- Proof of `T_7_1_background_einstein_weyl`. -/
theorem S_7_1_background_einstein_weyl_v1
    (hScale : T_7_1_holomorphic_scale_frame)
    (hUniq : T_7_1_physical_scale_unique)
    (hConn : T_7_1_framed_connection_curvature)
    (hAlg : T_7_1_spin_curvature_algebra)
    (hNorm : T_4_1_exists_normal_isometric)
    (hRad : T_4_1_radial_frame_exists)
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    (hOsgood : T_holo_osgood) :
    T_7_1_background_einstein_weyl := by
  intro ι U O φ ℓ lam aK τ β_coc κ g hU hg
  obtain ⟨r₀, g₀, E₀, u, k, hr₀, hℓ_hol, hg₀_an, hg₀_sym, hg₀_0, hE₀_an, hE₀_0, hE₀_orth,
    hCal, _hk0, hk_diff, hu_diff⟩ := hScale hU
  let B₀ : Set Point := Metric.ball (0 : Point) r₀
  have hConn_res := hConn g₀ E₀ r₀ hr₀ hg₀_an hg₀_sym hE₀_an (fun x hx => (hE₀_orth x hx).2)
  rcases hConn_res with ⟨hdet_g₀, hω_an, hDecomp, hBr, hBetaCurv, hAlgCurv, hRicBridge⟩
  let ω : Point → Index → Matrix Index Index ℂ := fun x a =>
    (E₀ x)⁻¹ * Matrix.of (fun m b =>
      (∑ p : Index, E₀ x p a * coordPartial p (fun y => E₀ y m b) x) +
        ∑ p : Index, ∑ q : Index,
          E₀ x p a * connection g₀ (ordinaryMetricInverse g₀) x p q m * E₀ x q b)
  let α : Point → Index → SpinConnectionAlgebra.SpinMatrix :=
    fun x a => SpinConnectionAlgebra.alpha (ω x a)
  let β : Point → Index → SpinConnectionAlgebra.SpinMatrix :=
    fun x a => SpinConnectionAlgebra.beta (ω x a)
  have hβ_an : ∀ a p' q', AnalyticOnNhd ℂ (fun x => β x a p' q') B₀ := by
    intro a p' q' x hx
    unfold β SpinConnectionAlgebra.beta
    have hw : ∀ c d : Index, AnalyticAt ℂ (fun y => ω y a c d) x := fun c d => hω_an a c d x hx
    exact analyticAt_const.fun_mul (Finset.analyticAt_fun_sum Finset.univ fun s _ =>
      hw (s, p') (s, q'))
  have hCubic : ∀ x ∈ B₀, ∀ (A : SpinIndex) (b : Index) (ζ : ℂ),
      let Fminus : Index → Index → SpinConnectionAlgebra.SpinMatrix :=
        fun a b' => SpinConnectionAlgebra.beta
          (fun e c => ∑ d : Index, metricInverse e d * framedCurvature g₀ E₀ x a b' c d)
      (ζ * Fminus (A, 0) b 0 1 - Fminus (A, 1) b 0 1) -
        2 * ζ * (ζ * Fminus (A, 0) b 0 0 - Fminus (A, 1) b 0 0) -
        ζ ^ 2 * (ζ * Fminus (A, 0) b 1 0 - Fminus (A, 1) b 1 0) = 0 := by
    intro x hx A b ζ
    exact incidence_cubic_vanishing hOsgood hU (hℓ_hol false) hE₀_an
      (fun y hy => ⟨(hCal y hy).2.1, (hCal y hy).2.2.1, (hCal y hy).2.2.2⟩)
      (hk_diff false) (fun D => hu_diff D false) hβ_an
      (fun y hy a => ⟨(hDecomp y hy a).2.1, (hDecomp y hy a).2.2.1, (hDecomp y hy a).2.2.2⟩)
      hBr hBetaCurv hx A b ζ
  have hPointwise : ∀ x ∈ B₀,
      (∀ b c : Index, WaveMetricGeometry.ricci g₀ (ordinaryMetricInverse g₀) x b c =
        (WaveMetricGeometry.scalarCurvature g₀ (ordinaryMetricInverse g₀) x / 4) * g₀ x b c) ∧
      (∀ P : Matrix Index Index ℂ, Pᵀ * metric * P = metric → P.det = 1 →
        ∀ A B C' D : SpinIndex,
          OrderZeroCurvature.readMinus
            (OrderZeroCurvature.weylPart
              (WaveMetricGeometry.scalarCurvature g₀ (ordinaryMetricInverse g₀) x / 4)
              (transform4 P (framedCurvature g₀ E₀ x))) A B C' D = 0) := by
    intro x hx
    obtain ⟨hRic_fr, hSO4_fr⟩ := hAlg.1 (framedCurvature g₀ E₀ x) (hAlgCurv x hx) (hCubic x hx)
    obtain ⟨hScal_eq, hRic_coord⟩ := hRicBridge x hx
    refine ⟨hRic_coord hRic_fr, ?_⟩
    rw [hScal_eq]
    exact hSO4_fr
  have hSchur : ∀ x ∈ B₀,
      WaveMetricGeometry.scalarCurvature g₀ (ordinaryMetricInverse g₀) x = markScalarCurvature g₀ :=
    hAlg.2.1 g₀ r₀ hr₀ hg₀_an (fun x hx => (hdet_g₀ x hx).1) hg₀_sym (fun x hx => (hPointwise x hx).1)
  let Λ₀ : ℂ := markScalarCurvature g₀ / 4
  have hEin_g₀ : IsMarkedEinsteinGerm Λ₀ g₀ := by
    refine ⟨fun i j => hg₀_an i j 0 (Metric.mem_ball_self hr₀),
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)) hg₀_sym,
      hg₀_0, ?_⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀)] with x hx b c
    rw [(hPointwise x hx).1 b c, hSchur x hx]
  have hSO4_g₀ : ∀ x ∈ B₀, ∀ P : Matrix Index Index ℂ,
      Pᵀ * metric * P = metric → P.det = 1 →
      ∀ A B C' D : SpinIndex,
        OrderZeroCurvature.readMinus
          (OrderZeroCurvature.weylPart Λ₀ (transform4 P (framedCurvature g₀ E₀ x))) A B C' D = 0 := by
    intro x hx P hP hdet A B C' D
    have h := (hPointwise x hx).2 P hP hdet A B C' D
    rwa [hSchur x hx] at h
  have hRec_g₀ : ∀ r : ℕ, germMinusRecord Λ₀ g₀ r = 0 :=
    normal_coord_negative_record_zero hAlg hNorm hRad hRecInv hr₀ hg₀_an hg₀_sym hE₀_an hE₀_0
      hE₀_orth hEin_g₀ hSO4_g₀
  -- Transfer all results from `g₀` to the arbitrary physical scale `g`
  have hg₀_phys : IsOrdinaryPhysicalScale O φ ℓ lam aK τ g₀ :=
    physicalScale_of_scale_frame hU.1.1 hr₀ hℓ_hol hg₀_an (fun x hx => (hE₀_orth x hx).2) hCal
  obtain ⟨hgeq, hg0_eq, hgsym, _hgdet, hscal_eq⟩ := hUniq.1 hU hg hg₀_phys
  have hΛ_eq : markScalarCurvature g / 4 = Λ₀ := by
    dsimp only [Λ₀]; rw [hscal_eq]
  dsimp only
  rw [hΛ_eq]
  have hEin_g : IsMarkedEinsteinGerm Λ₀ g := by
    refine ⟨hg.1, hgsym, hg0_eq, ?_⟩
    filter_upwards [hgeq.eventually_nhds, hEin_g₀.2.2.2] with x hx_eq hx_ein b c
    rw [ricci_congr_nhds hx_eq b c, hx_ein b c, hx_eq.self_of_nhds]
  refine ⟨hEin_g, ⟨g, hg, hΛ_eq.symm⟩, ?_, ?_⟩
  · obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hgeq
    let r₁ : ℝ := min r₀ δ
    have hr₁ : 0 < r₁ := lt_min hr₀ hδ
    have hr₁_le0 : r₁ ≤ r₀ := min_le_left r₀ δ
    have hr₁_leδ : r₁ ≤ δ := min_le_right r₀ δ
    refine ⟨r₁, E₀, hr₁, hE₀_0,
      fun i j x hx => hE₀_an i j x (Metric.ball_subset_ball hr₁_le0 hx), ?_⟩
    intro x hx
    have hx₀ : x ∈ B₀ := Metric.ball_subset_ball hr₁_le0 hx
    have hgx_eq : g x = g₀ x := hδ_sub (Metric.ball_subset_ball hr₁_leδ hx)
    have hgeq_x : g =ᶠ[𝓝 x] g₀ :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun z hz =>
        hδ_sub (Metric.ball_subset_ball hr₁_leδ hz)
    refine ⟨by rw [hgx_eq]; exact (hE₀_orth x hx₀).2, ?_⟩
    intro A B C' D
    have hfc : framedCurvature g E₀ x = framedCurvature g₀ E₀ x := by
      funext a b c d
      unfold framedCurvature
      apply Finset.sum_congr rfl; intro a' _
      apply Finset.sum_congr rfl; intro b' _
      apply Finset.sum_congr rfl; intro c' _
      apply Finset.sum_congr rfl; intro d' _
      change curvature g (ordinaryMetricInverse g) x a' b' c' d' * _ * _ * _ * _ =
        curvature g₀ (ordinaryMetricInverse g₀) x a' b' c' d' * _ * _ * _ * _
      rw [curvature_congr_nhds hgeq_x a' b' c' d']
    unfold negativeWeylSpinor
    rw [hfc]
    have h1 := hSO4_g₀ x hx₀ 1 (by simp) Matrix.det_one A B C' D
    have htr1 : transform4 1 (framedCurvature g₀ E₀ x) = framedCurvature g₀ E₀ x :=
      funext fun a => funext fun b => funext fun c => funext fun d => transform4_one _ a b c d
    rwa [htr1] at h1
  · have hIso_gg₀ : FixedMarkIsometric g g₀ := by
      refine ⟨id, (ContinuousLinearMap.id ℂ Point).analyticAt 0, rfl, hasFDerivAt_id (0 : Point), ?_⟩
      filter_upwards [hgeq] with x hx
      have hJid : ActualNonlinearMetricPullback.jacobian id x = 1 := by
        ext a i
        rw [ActualNonlinearMetricPullback.jacobian_apply, (hasFDerivAt_id x).fderiv]
        simp [Matrix.one_apply, Pi.single_apply]
      change (ActualNonlinearMetricPullback.jacobian id x)ᵀ * g₀ x *
        ActualNonlinearMetricPullback.jacobian id x = g x
      rw [hJid, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hx]
    have hrec := (hRecInv Λ₀ g g₀ hEin_g hEin_g₀ hIso_gg₀).2
    intro r
    rw [hrec]
    exact hRec_g₀ r

end ProjectiveTwistorEinsteinGerms.Cards
