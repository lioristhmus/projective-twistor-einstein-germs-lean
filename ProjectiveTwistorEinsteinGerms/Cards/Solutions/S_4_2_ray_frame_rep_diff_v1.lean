module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_rep_diff
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transition_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_frame_matrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

theorem S_4_2_ray_frame_rep_diff_v1.trVec_diff {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {σ ρ : E → ℂ} {μ : E → Point} {x : E} (hσ : DifferentiableAt ℂ σ x)
    (hμ : ∀ m, DifferentiableAt ℂ (fun y => μ y m) x) (hρ : DifferentiableAt ℂ ρ x)
    (l : Fin 6) : DifferentiableAt ℂ (fun y => trVec (σ y) (μ y) (ρ y) l) x := by
  by_cases h0 : l = 0
  · have h : (fun y => trVec (σ y) (μ y) (ρ y) l) = σ := by
      funext y
      simp [trVec, h0]
    rw [h]
    exact hσ
  · by_cases h5 : l = 5
    · have h : (fun y => trVec (σ y) (μ y) (ρ y) l) = ρ := by
        funext y
        simp [trVec, h5]
      rw [h]
      exact hρ
    · have h : (fun y => trVec (σ y) (μ y) (ρ y) l) = fun y => μ y (trUnIdx l) := by
        funext y
        simp [trVec, h0, h5]
      rw [h]
      exact hμ _

theorem S_4_2_ray_frame_rep_diff_v1.matmul_diff {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A B : E → Matrix (Fin 6) (Fin 6) ℂ} {x : E}
    (hA : ∀ a b, DifferentiableAt ℂ (fun y => A y a b) x)
    (hB : ∀ a b, DifferentiableAt ℂ (fun y => B y a b) x) :
    ∀ a b, DifferentiableAt ℂ (fun y => (A y * B y) a b) x := by
  intro a b
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun c _ => (hA a c).mul (hB c b)

theorem S_4_2_ray_frame_rep_diff_v1.hitBase_diff (c : Bool × Bool) :
    Differentiable ℂ (hitBase c) := by
  rw [differentiable_pi]
  intro p
  by_cases h1 : p = (p1Hat c.1, p1Hat c.2)
  · subst h1
    have e : (fun w : Fin 5 → ℂ => hitBase c w (p1Hat c.1, p1Hat c.2)) = fun _ => 0 := by
      funext w
      simp [hitBase]
    rw [e]
    exact differentiable_const _
  · by_cases h2 : p = (p1Other c.1, p1Hat c.2)
    · subst h2
      have e : (fun w : Fin 5 → ℂ => hitBase c w (p1Other c.1, p1Hat c.2)) = fun w => w 0 := by
        funext w
        simp [hitBase, h1]
      rw [e]
      exact differentiable_apply 0
    · by_cases h3 : p = (p1Hat c.1, p1Other c.2)
      · subst h3
        have e : (fun w : Fin 5 → ℂ => hitBase c w (p1Hat c.1, p1Other c.2)) =
            fun w => w 1 := by
          funext w
          simp [hitBase, h1, h2]
        rw [e]
        exact differentiable_apply 1
      · have e : (fun w : Fin 5 → ℂ => hitBase c w p) = fun w => w 2 := by
          funext w
          simp [hitBase, h1, h2, h3]
        rw [e]
        exact differentiable_apply 2

theorem S_4_2_ray_frame_rep_diff_v1.nd_diff (c : Bool × Bool) (p : Index) :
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

theorem S_4_2_ray_frame_rep_diff_v1.form_diff {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (h : E → Matrix Index Index ℂ) (q : E)
    (u u' : Fin 6 → ℂ) (hg : ∀ p p', DifferentiableAt ℂ (fun y => h y p p') q) :
    DifferentiableAt ℂ (fun y => trFormAt (h y) u u') q := by
  simp only [trFormAt, metricPair, dotProduct, Matrix.mulVec]
  exact (DifferentiableAt.fun_sum fun p _ => (DifferentiableAt.fun_sum fun p' _ =>
    (hg p p').mul_const (trMu u' p')).const_mul (trMu u p)).const_add _

theorem S_4_2_ray_frame_rep_diff_v1.frameMat_diff {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (G : E → Matrix Index Index ℂ) (q : E)
    (hG : ∀ p p', DifferentiableAt ℂ (fun y => G y p p') q) (l l' : Fin 6) :
    DifferentiableAt ℂ (fun y => trFrameMat (G y) l l') q := by
  show DifferentiableAt ℂ (fun y => trVec ((Pi.single l' 1 : Fin 6 → ℂ) 0)
    ((G y).mulVec (trMu (Pi.single l' 1))) ((Pi.single l' 1 : Fin 6 → ℂ) 5) l) q
  refine S_4_2_ray_frame_rep_diff_v1.trVec_diff (differentiableAt_const _) (fun m => ?_)
    (differentiableAt_const _) l
  simp only [Matrix.mulVec, dotProduct]
  exact DifferentiableAt.fun_sum fun p _ => (hG m p).mul_const _

theorem S_4_2_ray_frame_rep_diff_v1.flowDom_open (R K T : ℝ) :
    IsOpen (flowDom R K T) := by
  unfold flowDom
  exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
      continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))

/-- Entrywise: `G(w(q)) · H₀⁻¹ M(F y(q))ᵀ h(y(q)) · P(q.1, F(q.1) n(q.2), τ(q))`, column `k`, with
`M⁻¹ = H₀⁻¹ Mᵀ h` near the point (frame orthonormality); each factor is a composition of
holomorphic maps with the holomorphic branch `(w, s, τ)(q)`. -/
theorem S_4_2_ray_frame_rep_diff_v1 (hBr : T_4_2_sky_branch) (hEs : T_4_2_sky_branch_estimates)
    (hHA : T_4_2_hit_atlas_core) (hTH : T_4_2_tractor_transition_holo)
    (hC : T_4_2_tractor_const_data) (hFM : T_4_2_tractor_frame_matrix) :
    T_4_2_ray_frame_rep_diff := by
  unfold T_4_2_ray_frame_rep_diff
  intro Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ x c ζ i hx hz1 hz2 hi k
  obtain ⟨i0, rfl⟩ : ∃ i0, c = e i0 := ⟨e.symm c, (e.apply_symm_apply c).symm⟩
  simp only [Equiv.symm_apply_apply] at hi
  simp only [skyFrameRep, tractorFrameVec, Equiv.symm_apply_apply]
  have hD' := hD
  obtain ⟨-, -, hRρ, -, hball, hframe, -, -, -, -⟩ := hD'
  obtain ⟨hspec, hBH⟩ := hBr g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm
  obtain ⟨-, -, -, -, hdetH, -⟩ := hC
  obtain ⟨-, hOpen, -⟩ := hHA g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ
  set S := {q : Point × (ℂ × ℂ) | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4} with hSdef
  have hSo : IsOpen S :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
        continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hmem : ((x, ζ) : Point × (ℂ × ℂ)) ∈ S := ⟨hx, hz1, hz2⟩
  have hSn : S ∈ 𝓝 ((x, ζ) : Point × (ℂ × ℂ)) := hSo.mem_nhds hmem
  have hBd : DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) => skyBranch F γ Tm r q.1 (e i0) q.2)
      (x, ζ) := ((hBH (e i0)) _ hmem).differentiableAt hSn
  have hwd : DifferentiableAt ℂ (fun q => (skyBranch F γ Tm r q.1 (e i0) q.2).1) (x, ζ) := hBd.fst
  have hτd : DifferentiableAt ℂ (fun q => (skyBranch F γ Tm r q.1 (e i0) q.2).2.2) (x, ζ) :=
      hBd.snd.snd
  have hxR : ‖x‖ < R := by linarith [norm_nonneg x]
  obtain ⟨hwC, -, hhit⟩ := (hspec x (e i0) ζ hx hz1 hz2).1
  have hyR : ‖hitBase (e i0) (skyBranch F γ Tm r x (e i0) ζ).1‖ < R := lt_of_lt_of_le hwC.1 hrR
  -- the hit point `y(q)` and the frame there
  have hyd : DifferentiableAt ℂ (fun q => hitBase (e i0) (skyBranch F γ Tm r q.1 (e i0) q.2).1) (x,
      ζ) :=
    (S_4_2_ray_frame_rep_diff_v1.hitBase_diff (e i0) _).comp (x, ζ) hwd
  have hFy : ∀ p p', DifferentiableAt ℂ (fun q => F (hitBase (e i0) (skyBranch F γ Tm r q.1 (e i0)
      q.2).1) p p') (x, ζ) :=
    fun p p' => DifferentiableAt.comp (g := fun y => F y p p') (x, ζ)
      ((hframe.2 _ (mem_ball_zero_iff.mpr hyR)).1 p p').differentiableAt hyd
  have hgy : ∀ p p', DifferentiableAt ℂ (fun q => g (hitBase (e i0) (skyBranch F γ Tm r q.1 (e i0)
      q.2).1) p p') (x, ζ) :=
    fun p p' => DifferentiableAt.comp (g := fun y => g y p p') (x, ζ)
      ((hball _ (lt_trans hyR hRρ)).1 p p').differentiableAt hyd
  have hMT : ∀ l l', DifferentiableAt ℂ
      (fun q => (trFrameMat (F (hitBase (e i0) (skyBranch F γ Tm r q.1 (e i0) q.2).1))).transpose l
          l') (x, ζ) :=
    fun l l' => S_4_2_ray_frame_rep_diff_v1.frameMat_diff _ _ hFy l' l
  have hh : ∀ l l', DifferentiableAt ℂ
      (fun q => trFormMatAt (g (hitBase (e i0) (skyBranch F γ Tm r q.1 (e i0) q.2).1)) l l') 
      (x, ζ) := fun l l' =>
    S_4_2_ray_frame_rep_diff_v1.form_diff _ _ (Pi.single l 1) (Pi.single l' 1) hgy
  -- the transition at `w(q)`
  have hG : ∀ l l', DifferentiableAt ℂ
      (fun q => tractorTransition F γ P Tm e φ i0 i (skyBranch F γ Tm r q.1 (e i0) q.2).1 l l') (x,
          ζ) := by
    intro l l'
    have h1 := hTH Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ i0 i l l'
    have h2 : DifferentiableAt ℂ (fun w => tractorTransition F γ P Tm e φ i0 i w l l')
        (skyBranch F γ Tm r x (e i0) ζ).1 := (h1 _ hi).differentiableAt ((hOpen i0 i).1.mem_nhds hi)
    exact h2.comp (x, ζ) hwd
  -- the transport
  have hFx : ∀ p p', DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) => F q.1 p p') (x, ζ) :=
    fun p p' => DifferentiableAt.comp (g := fun y => F y p p') (x, ζ)
      ((hframe.2 _ (mem_ball_zero_iff.mpr hxR)).1 p p').differentiableAt differentiableAt_fst
  have hkd : DifferentiableAt ℂ
      (fun q : Point × (ℂ × ℂ) => (F q.1).mulVec (nullDir (e i0) q.2)) (x, ζ) := by
    rw [differentiableAt_pi]
    intro m
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun p _ => (hFx m p).mul
      (DifferentiableAt.comp (g := fun z : ℂ × ℂ => nullDir (e i0) z p)
        (f := fun q : Point × (ℂ × ℂ) => q.2) (x, ζ)
        ((S_4_2_ray_frame_rep_diff_v1.nd_diff (e i0) p) ζ) differentiableAt_snd)
  obtain ⟨-, hKk, -, -⟩ := hEs g F γ ρ₀ R K T r Tm hD hr hrR h3r hTm x (e i0) ζ hx hz1 hz2
  have hPe : ∀ a b, DifferentiableAt ℂ (fun q : Point × (ℂ × ℂ) =>
      P q.1 ((F q.1).mulVec (nullDir (e i0) q.2)) (skyBranch F γ Tm r q.1 (e i0) q.2).2.2 a b) (x,
          ζ) := by
    intro a b
    have hpt : ((x, (F x).mulVec (nullDir (e i0) ζ), (skyBranch F γ Tm r x (e i0) ζ).2.2) : Point ×
        Point × ℂ) ∈
        flowDom R K T := ⟨hxR, hKk, lt_of_lt_of_le hhit.1 hTm⟩
    have hPd := (hP.1 a b _ hpt).differentiableAt
      ((S_4_2_ray_frame_rep_diff_v1.flowDom_open R K T).mem_nhds hpt)
    exact DifferentiableAt.comp (g := fun q : Point × Point × ℂ => P q.1 q.2.1 q.2.2 a b)
      (f := fun q : Point × (ℂ × ℂ) =>
        ((q.1, (F q.1).mulVec (nullDir (e i0) q.2), (skyBranch F γ Tm r q.1 (e i0) q.2).2.2) :
            Point × Point × ℂ)) (x, ζ) hPd
      (differentiableAt_fst.prodMk (hkd.prodMk hτd))
  -- `M⁻¹ = H₀⁻¹ Mᵀ h` near the point
  have hmetD : (metric : Matrix Index Index ℂ).det ≠ 0 :=
    Matrix.det_ne_zero_of_right_inverse metric_mul_self
  have hH0u : IsUnit (trFormMatAt metric).det := isUnit_iff_ne_zero.mpr (hdetH _ hmetD)
  have hEq : (fun q : Point × (ℂ × ℂ) => (tractorTransition F γ P Tm e φ i0 i (skyBranch F γ Tm r
      q.1 (e i0) q.2).1).mulVec
      ((trFrameMat (F (hitBase (e i0) (skyBranch F γ Tm r q.1 (e i0) q.2).1)))⁻¹.mulVec
        ((P q.1 ((F q.1).mulVec (nullDir (e i0) q.2)) (skyBranch F γ Tm r q.1 (e i0)
            q.2).2.2).mulVec (Pi.single k 1)))) =ᶠ[𝓝 (x, ζ)]
      fun q l => (tractorTransition F γ P Tm e φ i0 i (skyBranch F γ Tm r q.1 (e i0) q.2).1 *
        ((trFormMatAt metric)⁻¹ * (trFrameMat (F (hitBase (e i0) (skyBranch F γ Tm r q.1 (e i0)
            q.2).1))).transpose *
          trFormMatAt (g (hitBase (e i0) (skyBranch F γ Tm r q.1 (e i0) q.2).1))) *
        P q.1 ((F q.1).mulVec (nullDir (e i0) q.2))
          (skyBranch F γ Tm r q.1 (e i0) q.2).2.2) l k := by
    filter_upwards [hSn] with q hq
    obtain ⟨hwq, -, -⟩ := (hspec q.1 (e i0) q.2 hq.1 hq.2.1 hq.2.2).1
    have hyq : ‖hitBase (e i0) (skyBranch F γ Tm r q.1 (e i0) q.2).1‖ < R := lt_of_lt_of_le hwq.1
        hrR
    obtain ⟨hMH, -⟩ := hFM _ _ (hframe.2 _ (mem_ball_zero_iff.mpr hyq)).2.1
    have hinv : (trFrameMat (F (hitBase (e i0) (skyBranch F γ Tm r q.1 (e i0) q.2).1)))⁻¹ =
        (trFormMatAt metric)⁻¹ * (trFrameMat (F (hitBase (e i0) (skyBranch F γ Tm r q.1 (e i0)
            q.2).1))).transpose *
          trFormMatAt (g (hitBase (e i0) (skyBranch F γ Tm r q.1 (e i0) q.2).1)) := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (trFrameMat (F (hitBase (e i0) (skyBranch F γ Tm r q.1 (e i0)
            q.2).1))).transpose, hMH,
        Matrix.nonsing_inv_mul _ hH0u]
    funext l
    rw [hinv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    exact congrFun (Matrix.mulVec_single_one _ k) l
  have h1 := S_4_2_ray_frame_rep_diff_v1.matmul_diff
    (A := fun _ : Point × (ℂ × ℂ) => (trFormMatAt metric)⁻¹)
    (fun _ _ => differentiableAt_const _) hMT
  have h2 := S_4_2_ray_frame_rep_diff_v1.matmul_diff h1 hh
  have h3 := S_4_2_ray_frame_rep_diff_v1.matmul_diff hG h2
  have h4 := S_4_2_ray_frame_rep_diff_v1.matmul_diff h3 hPe
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hEq
  rw [differentiableAt_pi]
  exact fun l => h4 l k

end ProjectiveTwistorEinsteinGerms.Cards
