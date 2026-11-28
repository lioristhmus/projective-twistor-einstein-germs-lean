module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transition_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_frame_matrix
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_local_time
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_open_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

theorem S_4_2_tractor_transition_holo_v1.trVec_diff {E : Type} [NormedAddCommGroup E]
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

theorem S_4_2_tractor_transition_holo_v1.matmul_diff {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {A B : E → Matrix (Fin 6) (Fin 6) ℂ} {x : E}
    (hA : ∀ a b, DifferentiableAt ℂ (fun y => A y a b) x)
    (hB : ∀ a b, DifferentiableAt ℂ (fun y => B y a b) x) :
    ∀ a b, DifferentiableAt ℂ (fun y => (A y * B y) a b) x := by
  intro a b
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun c _ => (hA a c).mul (hB c b)

theorem S_4_2_tractor_transition_holo_v1.hitBase_diff (c : Bool × Bool) :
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

theorem S_4_2_tractor_transition_holo_v1.sp_diff (a : Bool) (n : Fin 5) (q : SpinIndex) :
    Differentiable ℂ (fun w : Fin 5 → ℂ => p1Spinor a (w n) q) := by
  by_cases h : q = p1Hat a
  · have e : (fun w : Fin 5 → ℂ => p1Spinor a (w n) q) = fun _ => 1 := by
      funext w
      simp [p1Spinor, h]
    rw [e]
    exact differentiable_const _
  · have e : (fun w : Fin 5 → ℂ => p1Spinor a (w n) q) = fun w => w n := by
      funext w
      simp [p1Spinor, h]
    rw [e]
    exact differentiable_apply n

theorem S_4_2_tractor_transition_holo_v1.form_diff (g : MetricField) (x : Point)
    (u u' : Fin 6 → ℂ) (hg : ∀ p q, DifferentiableAt ℂ (fun y => g y p q) x) :
    DifferentiableAt ℂ (fun y => trFormAt (g y) u u') x := by
  simp only [trFormAt, metricPair, dotProduct, Matrix.mulVec]
  exact (DifferentiableAt.fun_sum fun p _ => (DifferentiableAt.fun_sum fun q _ =>
    (hg p q).mul_const (trMu u' q)).const_mul (trMu u p)).const_add _

theorem S_4_2_tractor_transition_holo_v1.flowDom_open (R K T : ℝ) :
    IsOpen (flowDom R K T) := by
  unfold flowDom
  exact (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd))
      continuous_const).inter
      (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))

theorem S_4_2_tractor_transition_holo_v1 (hC : T_4_2_tractor_const_data)
    (hFM : T_4_2_tractor_frame_matrix) (hLT : T_4_2_hit_local_time)
    (hOH : T_4_2_hit_open_holo) (hU : T_4_2_hit_unique) : T_4_2_tractor_transition_holo := by
  unfold T_4_2_tractor_transition_holo
  intro Λ g F γ P ρ₀ R K T r Tm ι e φ hD hP hr hrR h3r hTm hφ i j a b
  have hD' := hD
  obtain ⟨-, -, hRρ, -, hball, hframe, -, hdir, -⟩ := hD'
  obtain ⟨-, -, -, -, hdetH, -⟩ := hC
  have hOH' := hOH
  unfold T_4_2_hit_open_holo at hOH'
  obtain ⟨hOo, hφd⟩ := hOH' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i j
  have hLT' := hLT
  unfold T_4_2_hit_local_time at hLT'
  have hU' := hU
  unfold T_4_2_hit_unique at hU'
  intro w₀ hw₀
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨τl, _sl, hτd, -, hev⟩ := hLT' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ i j w₀ hw₀
  have hmetD : (metric : Matrix Index Index ℂ).det ≠ 0 :=
    Matrix.det_ne_zero_of_right_inverse metric_mul_self
  have hH0u : IsUnit (trFormMatAt metric).det := isUnit_iff_ne_zero.mpr (hdetH _ hmetD)
  have hEq : (fun w => tractorTransition F γ P Tm e φ i j w a b) =ᶠ[𝓝 w₀] fun w =>
      ((trFormMatAt metric)⁻¹ * (trFrameMat (F (hitBase (e j) (φ i j w)))).transpose *
        trFormMatAt (g (hitBase (e j) (φ i j w))) *
        P (hitBase (e i) w) (canonDir F (e i) w) (τl w) * trFrameMat (F (hitBase (e i) w))) a b := by
    filter_upwards [hev] with w hw
    obtain ⟨hwO, hhit⟩ := hw
    obtain ⟨hφU, s0, τ0, h0, -⟩ := hφ i j w hwO
    obtain ⟨s', ht'⟩ := Classical.epsilon_spec (p := fun τ : ℂ => ∃ s : ℂ,
      canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) (φ i j w) s τ)
      ⟨τ0, s0, h0⟩
    have hτ := (hU' g F γ ρ₀ R K T r Tm hD hrR hTm (e i) (e j) w (φ i j w) (φ i j w) _ _ _ _
      hwO.1 hφU hφU hhit ht').2.2
    have hyj : ‖hitBase (e j) (φ i j w)‖ < R := lt_of_lt_of_le hφU.1 hrR
    obtain ⟨hMH, -⟩ := hFM _ _ (hframe.2 _ (mem_ball_zero_iff.mpr hyj)).2.1
    have hinv : (trFrameMat (F (hitBase (e j) (φ i j w))))⁻¹ =
        (trFormMatAt metric)⁻¹ * (trFrameMat (F (hitBase (e j) (φ i j w)))).transpose *
          trFormMatAt (g (hitBase (e j) (φ i j w))) := by
      apply Matrix.inv_eq_left_inv
      rw [Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (trFrameMat (F (hitBase (e j) (φ i j w)))).transpose, hMH,
        Matrix.nonsing_inv_mul _ hH0u]
    show ((trFrameMat (F (hitBase (e j) (φ i j w))))⁻¹ *
        P (hitBase (e i) w) (canonDir F (e i) w) (hitTime F γ Tm e φ i j w) *
        trFrameMat (F (hitBase (e i) w))) a b = _
    rw [hinv, show hitTime F γ Tm e φ i j w = τl w from hτ.symm]
  obtain ⟨-, hhit0⟩ := hev.self_of_nhds
  have hyi0 : ‖hitBase (e i) w₀‖ < R := lt_of_lt_of_le hw₀.1.1 hrR
  have hφU0 := (hφ i j w₀ hw₀).1
  have hyj0 : ‖hitBase (e j) (φ i j w₀)‖ < R := lt_of_lt_of_le hφU0.1 hrR
  have hφw : DifferentiableAt ℂ (φ i j) w₀ := hφd.differentiableAt (hOo.mem_nhds hw₀)
  have hyiD : DifferentiableAt ℂ (fun w => hitBase (e i) w) w₀ :=
    S_4_2_tractor_transition_holo_v1.hitBase_diff (e i) w₀
  have hyjD : DifferentiableAt ℂ (fun w => hitBase (e j) (φ i j w)) w₀ :=
    (S_4_2_tractor_transition_holo_v1.hitBase_diff (e j) _).comp w₀ hφw
  have hFi : ∀ p q, DifferentiableAt ℂ (fun w => F (hitBase (e i) w) p q) w₀ := fun p q =>
    ((hframe.2 _ (mem_ball_zero_iff.mpr hyi0)).1 p q).differentiableAt.comp w₀ hyiD
  have hFj : ∀ p q, DifferentiableAt ℂ (fun w => F (hitBase (e j) (φ i j w)) p q) w₀ :=
    fun p q => DifferentiableAt.comp (g := fun y => F y p q) w₀
      ((hframe.2 _ (mem_ball_zero_iff.mpr hyj0)).1 p q).differentiableAt hyjD
  have hMi : ∀ l l', DifferentiableAt ℂ (fun w => trFrameMat (F (hitBase (e i) w)) l l') w₀ := by
    intro l l'
    show DifferentiableAt ℂ (fun w => trVec ((Pi.single l' 1 : Fin 6 → ℂ) 0)
      ((F (hitBase (e i) w)).mulVec (trMu (Pi.single l' 1))) ((Pi.single l' 1 : Fin 6 → ℂ) 5) l) w₀
    refine S_4_2_tractor_transition_holo_v1.trVec_diff (differentiableAt_const _) (fun m => ?_)
      (differentiableAt_const _) l
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun q _ => (hFi m q).mul_const _
  have hMj : ∀ l l', DifferentiableAt ℂ
      (fun w => trFrameMat (F (hitBase (e j) (φ i j w))) l l') w₀ := by
    intro l l'
    show DifferentiableAt ℂ (fun w => trVec ((Pi.single l' 1 : Fin 6 → ℂ) 0)
      ((F (hitBase (e j) (φ i j w))).mulVec (trMu (Pi.single l' 1)))
      ((Pi.single l' 1 : Fin 6 → ℂ) 5) l) w₀
    refine S_4_2_tractor_transition_holo_v1.trVec_diff (differentiableAt_const _) (fun m => ?_)
      (differentiableAt_const _) l
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun q _ => (hFj m q).mul_const _
  have hMjT : ∀ l l', DifferentiableAt ℂ
      (fun w => (trFrameMat (F (hitBase (e j) (φ i j w)))).transpose l l') w₀ :=
    fun l l' => hMj l' l
  have hh : ∀ l l', DifferentiableAt ℂ
      (fun w => trFormMatAt (g (hitBase (e j) (φ i j w))) l l') w₀ := fun l l' =>
    DifferentiableAt.comp (g := fun y => trFormAt (g y) (Pi.single l 1) (Pi.single l' 1)) w₀
      (S_4_2_tractor_transition_holo_v1.form_diff g _ (Pi.single l 1) (Pi.single l' 1)
        (fun p q => ((hball _ (lt_trans hyj0 hRρ)).1 p q).differentiableAt)) hyjD
  have hkD : DifferentiableAt ℂ (fun w => canonDir F (e i) w) w₀ := by
    rw [differentiableAt_pi]
    intro m
    show DifferentiableAt ℂ
      (fun w => (F (hitBase (e i) w)).mulVec (nullDir (e i) (hitDir w)) m) w₀
    simp only [Matrix.mulVec, dotProduct]
    exact DifferentiableAt.fun_sum fun q _ => (hFi m q).mul
      (((S_4_2_tractor_transition_holo_v1.sp_diff (e i).1 3 q.1).mul
        (S_4_2_tractor_transition_holo_v1.sp_diff (e i).2 4 q.2)) w₀)
  have hkK0 : ‖canonDir F (e i) w₀‖ < K :=
    hdir (e i) _ (hitDir w₀) hyi0 hw₀.1.2.1 hw₀.1.2.2
  have hPe : ∀ c d, DifferentiableAt ℂ
      (fun w => P (hitBase (e i) w) (canonDir F (e i) w) (τl w) c d) w₀ := by
    intro c d
    have hpt : ((hitBase (e i) w₀, canonDir F (e i) w₀, τl w₀) : Point × Point × ℂ) ∈
        flowDom R K T := ⟨hyi0, hkK0, lt_of_lt_of_le hhit0.1 hTm⟩
    have hPd := (hP.1 c d _ hpt).differentiableAt
      ((S_4_2_tractor_transition_holo_v1.flowDom_open R K T).mem_nhds hpt)
    exact DifferentiableAt.comp (g := fun q : Point × Point × ℂ => P q.1 q.2.1 q.2.2 c d)
      (f := fun w => ((hitBase (e i) w, canonDir F (e i) w, τl w) : Point × Point × ℂ)) w₀ hPd
      (hyiD.prodMk (hkD.prodMk hτd))
  have h1 := S_4_2_tractor_transition_holo_v1.matmul_diff
    (A := fun _ : Fin 5 → ℂ => (trFormMatAt metric)⁻¹) (fun _ _ => differentiableAt_const _) hMjT
  have h2 := S_4_2_tractor_transition_holo_v1.matmul_diff h1 hh
  have h3 := S_4_2_tractor_transition_holo_v1.matmul_diff h2 hPe
  have h4 := S_4_2_tractor_transition_holo_v1.matmul_diff h3 hMi
  exact DifferentiableAt.congr_of_eventuallyEq (h4 a b) hEq

end ProjectiveTwistorEinsteinGerms.Cards
