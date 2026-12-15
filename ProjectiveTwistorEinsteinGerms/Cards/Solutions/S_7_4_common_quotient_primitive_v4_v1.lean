module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_common_quotient_primitive_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_quotient_contour_rigidity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_penrose_inverse
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The common primitive in Theorem 7.4

Use the forward half of quotient rigidity for the two germs and the contour.
The local comparison argument of §7.2 is repeated here up to equality of the
actual pullbacks on the disc, before integrating. Apply E.1 to the difference
on this common quotient and read the same cochain at both incidence points.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

private theorem qp4_bool_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> first | rfl | exact (h rfl).elim

private theorem qp4_e1AlphaFree_norm_le (a : Bool) (x : Point) :
    ‖e1AlphaFree a x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  cases a <;> dsimp only [e1AlphaFree, e1AlphaU, e1AlphaV] <;> exact norm_le_pi_norm x _

private theorem qp4_e1AlphaSection_cont (a : Bool) : Continuous (e1AlphaSection a) := by
  have hproj : ∀ k : Fin 3, Continuous (fun w : Fin 3 → ℂ => w k) := fun k => continuous_apply k
  cases a
  · refine (continuous_pi fun ⟨i₁, i₂⟩ => ?_).prodMk (hproj 2)
    fin_cases i₁ <;> fin_cases i₂
    · exact hproj 0
    · exact continuous_const
    · exact hproj 1
    · exact continuous_const
  · refine (continuous_pi fun ⟨i₁, i₂⟩ => ?_).prodMk (hproj 2)
    fin_cases i₁ <;> fin_cases i₂
    · exact continuous_const
    · exact hproj 0
    · exact continuous_const
    · exact hproj 1

private theorem qp4_e1AlphaSection_zero_fst (a : Bool) (ζ : ℂ) :
    (e1AlphaSection a ![0, 0, ζ]).1 = 0 := by
  cases a <;> ext ⟨i₁, i₂⟩ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    simp [e1AlphaSection, e1AlphaMkPoint]

private theorem qp4_e1QuotientBox_open (δ ρ : ℝ) : IsOpen (e1QuotientBox δ ρ) := by
  have heq : e1QuotientBox δ ρ =
      ((fun z : Fin 3 → ℂ => ‖z 0‖) ⁻¹' Set.Iio δ) ∩
      (((fun z : Fin 3 → ℂ => ‖z 1‖) ⁻¹' Set.Iio δ) ∩
        ((fun z : Fin 3 → ℂ => ‖z 2‖) ⁻¹' Set.Iio ρ)) := by
    ext z; simp [e1QuotientBox]
  rw [heq]
  exact (isOpen_Iio.preimage (continuous_apply 0).norm).inter
    ((isOpen_Iio.preimage (continuous_apply 1).norm).inter
      (isOpen_Iio.preimage (continuous_apply 2).norm))

private theorem qp4_e1QuotientBox_central {δ ρ : ℝ} (hδ : 0 < δ) {ζ : ℂ} (hζ : ‖ζ‖ < ρ) :
    ![0, 0, ζ] ∈ e1QuotientBox δ ρ := by
  simp [e1QuotientBox, hδ, hζ]

private theorem qp4_local_fields_eq {h₁ h₂ : MetricField}
    {E₁ E₂ : Point → Matrix Index Index ℂ} {ρ₀ : ℝ}
    (hh : ∀ x ∈ ball (0 : Point) ρ₀, h₁ x = h₂ x)
    (hE : ∀ x ∈ ball (0 : Point) ρ₀, E₁ x = E₂ x) :
    ∀ x ∈ ball (0 : Point) ρ₀,
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₁ x =
        ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₂ x ∧
      connection h₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₁) x =
        connection h₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₂) x ∧
      e1FrameConnMatrix h₁ E₁ x = e1FrameConnMatrix h₂ E₂ x ∧
      (∀ a A ζ, e1AlphaFieldNorm h₁ E₁ a A (x, ζ) = e1AlphaFieldNorm h₂ E₂ a A (x, ζ)) ∧
      (∀ a A ζ, e1AlphaRelConn h₁ E₁ a A (x, ζ) = e1AlphaRelConn h₂ E₂ a A (x, ζ)) ∧
      (∀ a ζ W, alphaThetaForm h₁ E₁ a (x, ζ) W = alphaThetaForm h₂ E₂ a (x, ζ) W) := by
  intro x hx
  have hnbhd : ball (0 : Point) ρ₀ ∈ 𝓝 x := isOpen_ball.mem_nhds hx
  have hinv : ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₁ x =
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₂ x := by
    unfold ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
    rw [hh x hx]
  have hfirst : metricFirst h₁ x = metricFirst h₂ x := by
    funext i b c
    unfold metricFirst coordPartial
    have hcont : ContinuousAt (shift x i) 0 := (continuous_shift x i).continuousAt
    have h0 : shift x i 0 = x := shift_zero x i
    have hev : (fun t : ℂ => h₁ (shift x i t) b c) =ᶠ[𝓝 0] fun t : ℂ => h₂ (shift x i t) b c := by
      have hmem : ∀ᶠ t in 𝓝 (0 : ℂ), shift x i t ∈ ball (0 : Point) ρ₀ :=
        hcont.eventually (by rwa [h0])
      exact hmem.mono fun t ht => congrFun (congrFun (hh _ ht) b) c
    exact hev.deriv_eq
  have hconn : connection h₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₁) x =
      connection h₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₂) x := by
    funext b c m
    unfold connection
    rw [hinv, hfirst]
  have hmatPart : ∀ m, ActualMatrixGaugeCurvature.matrixPartial m E₁ x =
      ActualMatrixGaugeCurvature.matrixPartial m E₂ x := by
    intro m; ext i j
    unfold ActualMatrixGaugeCurvature.matrixPartial coordPartial
    have hcont : ContinuousAt (shift x m) 0 := (continuous_shift x m).continuousAt
    have h0 : shift x m 0 = x := shift_zero x m
    have hev : (fun t : ℂ => E₁ (shift x m t) i j) =ᶠ[𝓝 0] fun t : ℂ => E₂ (shift x m t) i j := by
      have hmem : ∀ᶠ t in 𝓝 (0 : ℂ), shift x m t ∈ ball (0 : Point) ρ₀ :=
        hcont.eventually (by rwa [h0])
      exact hmem.mono fun t ht => congrFun (congrFun (hE _ ht) i) j
    exact hev.deriv_eq
  have hfc : e1FrameConnMatrix h₁ E₁ x = e1FrameConnMatrix h₂ E₂ x := by
    funext m
    unfold e1FrameConnMatrix e1CoordConnMatrix
    rw [hE x hx, hmatPart m, hconn]
  have hprim : ∀ v, e1PrimedSpinConnDir h₁ E₁ x v = e1PrimedSpinConnDir h₂ E₂ x v := by
    intro v; unfold e1PrimedSpinConnDir e1PrimedSpinConn
    simp_rw [congrFun hfc]
  have hsp : ∀ a C ζ, e1AlphaSpaceVec E₁ a C (x, ζ) = e1AlphaSpaceVec E₂ a C (x, ζ) := by
    intro a C ζ; unfold e1AlphaSpaceVec; rw [hE x hx]
  have hfm : ∀ a ζ, e1AlphaFreeMinor E₁ a (x, ζ) = e1AlphaFreeMinor E₂ a (x, ζ) := by
    intro a ζ; ext B C; unfold e1AlphaFreeMinor; rw [hsp]
  have hfld : ∀ a C ζ, e1AlphaField h₁ E₁ a C (x, ζ) = e1AlphaField h₂ E₂ a C (x, ζ) := by
    intro a C ζ; unfold e1AlphaField e1AlphaHorizLift; rw [hsp, hprim]
  have hnorm : ∀ a A ζ, e1AlphaFieldNorm h₁ E₁ a A (x, ζ) = e1AlphaFieldNorm h₂ E₂ a A (x, ζ) := by
    intro a A ζ; unfold e1AlphaFieldNorm; rw [hfm]; simp_rw [hfld]
  have hrel : ∀ a A ζ, e1AlphaRelConn h₁ E₁ a A (x, ζ) = e1AlphaRelConn h₂ E₂ a A (x, ζ) := by
    intro a A ζ; unfold e1AlphaRelConn; rw [hnorm, hprim]
  have hθ : ∀ a ζ W, alphaThetaForm h₁ E₁ a (x, ζ) W = alphaThetaForm h₂ E₂ a (x, ζ) W := by
    intro a ζ W
    unfold alphaThetaForm
    have hpr : primedSpinConnDir h₁ E₁ x W.1 = primedSpinConnDir h₂ E₂ x W.1 := hprim W.1
    rw [hpr]
  exact ⟨hinv, hconn, hfc, hnorm, hrel, hθ⟩

/-- Agreement in the initial chart propagates across the whole common polydisc. -/
private theorem qp4_bg_metric_and_H_coincide
    {h₁ : MetricField} {R₀₁ r₁ ε₁ : ℝ} {E₁ : Point → Matrix Index Index ℂ}
    {U₁ : Bool → Set (Fin 3 → ℂ)} {O₁ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₁ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₁ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₁ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    {h₂ : MetricField} {R₀₂ r₂ ε₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ}
    {U₂ : Bool → Set (Fin 3 → ℂ)} {O₂ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₂ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₂ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₂ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hE2₁ : IsE2ShortLeafData h₁ E₁ R₀₁ r₁ ε₁ U₁ O₁ φ₁ H₁ Γ₁)
    (hE2₂ : IsE2ShortLeafData h₂ E₂ R₀₂ r₂ ε₂ U₂ O₂ φ₂ H₂ Γ₂)
    (hh_ev : h₁ =ᶠ[𝓝 (0 : Point)] h₂) (hE_ev : E₁ =ᶠ[𝓝 (0 : Point)] E₂) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ min R₀₁ R₀₂ ∧
      (∀ x ∈ ball (0 : Point) ρ₀, h₁ x = h₂ x) ∧
      (∀ x ∈ ball (0 : Point) ρ₀, E₁ x = E₂ x) ∧
      (∀ a, ∀ p ∈ ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2, H₁ a p = H₂ a p) := by
  classical
  obtain ⟨δ, hδ, hboth⟩ := Metric.eventually_nhds_iff_ball.mp (hh_ev.and hE_ev)
  let ρ₀ : ℝ := min δ (min R₀₁ R₀₂)
  have hρ₀_pos : 0 < ρ₀ := lt_min hδ (lt_min hE2₁.1.1 hE2₂.1.1)
  have hρ₀_le : ρ₀ ≤ min R₀₁ R₀₂ := min_le_right _ _
  have hh_eq : ∀ x ∈ ball (0 : Point) ρ₀, h₁ x = h₂ x :=
    fun x hx => (hboth x (ball_subset_ball (min_le_left _ _) hx)).1
  have hE_eq : ∀ x ∈ ball (0 : Point) ρ₀, E₁ x = E₂ x :=
    fun x hx => (hboth x (ball_subset_ball (min_le_left _ _) hx)).2
  have hloc_all := qp4_local_fields_eq hh_eq hE_eq
  have hr₁_pos : 0 < r₁ := lt_trans hE2₁.2.1 hE2₁.2.2.1
  have hr₂_pos : 0 < r₂ := lt_trans hE2₂.2.1 hE2₂.2.2.1
  have hH_eq : ∀ a, ∀ p ∈ ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2, H₁ a p = H₂ a p := by
    intro a
    have hD_preconn : IsPreconnected (ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2) :=
      ((convex_ball (0 : Point) (min r₁ r₂)).prod (convex_ball (0 : ℂ) 2)).isPreconnected
    have h0_mem : ((0 : Point), (0 : ℂ)) ∈ ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2 :=
      ⟨mem_ball_self (lt_min hr₁_pos hr₂_pos), mem_ball_self (by norm_num)⟩
    have hH₁_an : AnalyticOnNhd ℂ (H₁ a) (ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2) :=
      (hE2₁.2.2.2.2.2.1 a).2.1.mono (Set.prod_mono (ball_subset_ball (min_le_left _ _)) Subset.rfl)
    have hH₂_an : AnalyticOnNhd ℂ (H₂ a) (ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2) :=
      (hE2₂.2.2.2.2.2.1 a).2.1.mono (Set.prod_mono (ball_subset_ball (min_le_right _ _)) Subset.rfl)
    have hev_H : H₁ a =ᶠ[𝓝 ((0 : Point), (0 : ℂ))] H₂ a := by
      have hH₂_0 : H₂ a (0, 0) = ![0, 0, 0] :=
        (hE2₂.2.2.2.2.2.2.2.2.2.1 a 0 (mem_ball_self (by norm_num))).1
      have h0U₁ : ![0, 0, 0] ∈ U₁ a :=
        (hE2₁.2.2.2.2.2.2.2.2.2.1 a 0 (mem_ball_self (by norm_num))).2
      have h0U₂ : ![0, 0, 0] ∈ U₂ a :=
        (hE2₂.2.2.2.2.2.2.2.2.2.1 a 0 (mem_ball_self (by norm_num))).2
      have hH₂_cont : ContinuousAt (H₂ a) (0, 0) :=
        ((hE2₂.2.2.2.2.2.1 a).2.1 (0, 0) ⟨mem_ball_self hr₂_pos, mem_ball_self (by norm_num)⟩).continuousAt
      have hmem_U : ∀ᶠ p : Point × ℂ in 𝓝 (0, 0),
          p.1 ∈ ball (0 : Point) (min r₁ (min r₂ ρ₀)) ∧ p.2 ∈ ball (0 : ℂ) 2 ∧
          H₂ a p ∈ U₁ a ∧ H₂ a p ∈ U₂ a := by
        refine (continuous_fst.continuousAt.eventually
          (isOpen_ball.mem_nhds (mem_ball_self (lt_min hr₁_pos (lt_min hr₂_pos hρ₀_pos))))).and
          ((continuous_snd.continuousAt.eventually
            (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 2)))).and
          ((hH₂_cont.eventually ((hE2₁.2.2.2.2.1.1 a).mem_nhds (by rw [hH₂_0]; exact h0U₁))).and
            (hH₂_cont.eventually ((hE2₂.2.2.2.2.1.1 a).mem_nhds (by rw [hH₂_0]; exact h0U₂)))))
      let seg : ℝ × (Point × ℂ) → Point × ℂ :=
        fun q => Γ₂ a ((q.1 : ℂ) • e1AlphaFree a q.2.1) (H₂ a q.2)
      let S_seg : Set (ℝ × (Point × ℂ)) :=
        {q | q.2.1 ∈ ball (0 : Point) r₂ ∧ q.2.2 ∈ ball (0 : ℂ) 2 ∧ H₂ a q.2 ∈ U₂ a ∧
          (q.1 : ℂ) • e1AlphaFree a q.2.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r₂) ∧
          (seg q).1 ∈ ball (0 : Point) (min r₁ ρ₀) ∧ (seg q).2 ∈ ball (0 : ℂ) 2}
      have hS_seg_nbhd : ∃ δ_s > 0, ∀ p ∈ ball ((0 : Point), (0 : ℂ)) δ_s, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          (s, p) ∈ S_seg := by
        have hopen_in : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ U_s V_s,
            IsOpen U_s ∧ IsOpen V_s ∧ s ∈ U_s ∧ ((0 : Point), (0 : ℂ)) ∈ V_s ∧
            U_s ×ˢ V_s ⊆ S_seg := by
          intro s _
          have hΓ_at : ContinuousAt (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ₂ a q.1 q.2)
              (0, ![0, 0, 0]) :=
            ((hE2₂.2.2.2.2.2.1 a).1 (0, ![0, 0, 0])
              ⟨mem_ball_self (by linarith), h0U₂⟩).continuousAt
          have hfree_cont : Continuous (fun q : ℝ × (Point × ℂ) =>
              ((q.1 : ℂ) • e1AlphaFree a q.2.1)) :=
            (Complex.continuous_ofReal.comp continuous_fst).smul
              (continuous_pi fun A => by
                cases a
                · change Continuous (fun q : ℝ × (Point × ℂ) => q.2.1 (A, 1))
                  exact (continuous_apply (A, (1 : SpinIndex))).comp (continuous_fst.comp continuous_snd)
                · change Continuous (fun q : ℝ × (Point × ℂ) => q.2.1 (A, 0))
                  exact (continuous_apply (A, (0 : SpinIndex))).comp (continuous_fst.comp continuous_snd))
          have hH₂_snd_cont : ContinuousAt (fun q : ℝ × (Point × ℂ) => H₂ a q.2) (s, (0, 0)) :=
            ContinuousAt.comp (g := H₂ a) (f := Prod.snd) hH₂_cont continuous_snd.continuousAt
          have hpair_cont : ContinuousAt
              (fun q : ℝ × (Point × ℂ) => (((q.1 : ℂ) • e1AlphaFree a q.2.1), H₂ a q.2))
              (s, (0, 0)) :=
            hfree_cont.continuousAt.prodMk hH₂_snd_cont
          have hpair_val : (((s : ℂ) • e1AlphaFree a (0 : Point)), H₂ a (0, 0)) = (0, ![0, 0, 0]) := by
            refine Prod.ext ?_ hH₂_0
            have h0f : e1AlphaFree a (0 : Point) = 0 := by cases a <;> ext A <;> rfl
            rw [h0f, smul_zero]
          have hseg_cont : ContinuousAt seg (s, (0, 0)) :=
            hΓ_at.comp_of_eq hpair_cont hpair_val
          have hseg_val : seg (s, (0, 0)) = (0, 0) := by
            change Γ₂ a ((s : ℂ) • e1AlphaFree a 0) (H₂ a (0, 0)) = (0, 0)
            have h0f : e1AlphaFree a (0 : Point) = 0 := by cases a <;> ext A <;> rfl
            rw [h0f, smul_zero, hH₂_0, ((hE2₂.2.2.2.2.2.1 a).2.2.1 _ h0U₂).1]
            exact Prod.ext (qp4_e1AlphaSection_zero_fst a 0) (by cases a <;> rfl)
          have hS_mem : S_seg ∈ 𝓝 (s, ((0 : Point), (0 : ℂ))) := by
            have h0f : e1AlphaFree a (0 : Point) = 0 := by cases a <;> ext A <;> rfl
            have h1 : ∀ᶠ q : ℝ × (Point × ℂ) in 𝓝 (s, (0, 0)), q.2.1 ∈ ball (0 : Point) r₂ :=
              (continuous_fst.comp continuous_snd).continuousAt.eventually
                (isOpen_ball.mem_nhds (mem_ball_self hr₂_pos))
            have h2 : ∀ᶠ q : ℝ × (Point × ℂ) in 𝓝 (s, (0, 0)), q.2.2 ∈ ball (0 : ℂ) 2 :=
              (continuous_snd.comp continuous_snd).continuousAt.eventually
                (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 2)))
            have h3 : ∀ᶠ q : ℝ × (Point × ℂ) in 𝓝 (s, (0, 0)), H₂ a q.2 ∈ U₂ a :=
              hH₂_snd_cont.eventually ((hE2₂.2.2.2.2.1.1 a).mem_nhds (by change H₂ a (0, 0) ∈ U₂ a; rw [hH₂_0]; exact h0U₂))
            have h4 : ∀ᶠ q : ℝ × (Point × ℂ) in 𝓝 (s, (0, 0)),
                (q.1 : ℂ) • e1AlphaFree a q.2.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r₂) :=
              hfree_cont.continuousAt.eventually
                (isOpen_ball.mem_nhds (by change (s : ℂ) • e1AlphaFree a 0 ∈ _; rw [h0f, smul_zero]; exact mem_ball_self (by linarith)))
            have h5 : ∀ᶠ q : ℝ × (Point × ℂ) in 𝓝 (s, (0, 0)), (seg q).1 ∈ ball (0 : Point) (min r₁ ρ₀) :=
              (ContinuousAt.comp (g := Prod.fst) (f := seg) continuous_fst.continuousAt hseg_cont).eventually
                (isOpen_ball.mem_nhds (by change (seg (s, (0, 0))).1 ∈ _; rw [hseg_val]; exact mem_ball_self (lt_min hr₁_pos hρ₀_pos)))
            have h6 : ∀ᶠ q : ℝ × (Point × ℂ) in 𝓝 (s, (0, 0)), (seg q).2 ∈ ball (0 : ℂ) 2 :=
              (ContinuousAt.comp (g := Prod.snd) (f := seg) continuous_snd.continuousAt hseg_cont).eventually
                (isOpen_ball.mem_nhds (by change (seg (s, (0, 0))).2 ∈ _; rw [hseg_val]; exact mem_ball_self (by norm_num)))
            exact h1.and (h2.and (h3.and (h4.and (h5.and h6))))
          rw [nhds_prod_eq, Filter.mem_prod_iff] at hS_mem
          obtain ⟨A, hA, B, hB, hAB⟩ := hS_mem
          obtain ⟨U_s, hU_sub, hU_open, hsU⟩ := _root_.mem_nhds_iff.mp hA
          obtain ⟨V_s, hV_sub, hV_open, h0V⟩ := _root_.mem_nhds_iff.mp hB
          exact ⟨U_s, V_s, hU_open, hV_open, hsU, h0V,
            (Set.prod_mono hU_sub hV_sub).trans hAB⟩
        choose U_s V_s hU_open hV_open hsU h0V hUV using hopen_in
        let U_ext : ℝ → Set ℝ := fun s => if h : s ∈ Set.Icc (0 : ℝ) 1 then U_s s h else Set.univ
        let V_ext : ℝ → Set (Point × ℂ) := fun s => if h : s ∈ Set.Icc (0 : ℝ) 1 then V_s s h else Set.univ
        obtain ⟨t_fin, ht_sub, ht_cov⟩ :=
          (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).elim_nhds_subcover U_ext (fun s hs => by
            change (if h : s ∈ Set.Icc (0 : ℝ) 1 then U_s s h else Set.univ) ∈ 𝓝 s
            simp only [hs, ↓reduceDIte]
            exact (hU_open s hs).mem_nhds (hsU s hs))
        have hV_nhds : (⋂ s ∈ t_fin, V_ext s) ∈ 𝓝 ((0 : Point), (0 : ℂ)) :=
          (Filter.biInter_mem t_fin.finite_toSet).mpr fun s hs => by
            change (if h : s ∈ Set.Icc (0 : ℝ) 1 then V_s s h else Set.univ) ∈ 𝓝 ((0 : Point), (0 : ℂ))
            simp only [ht_sub s hs, ↓reduceDIte]
            exact (hV_open s (ht_sub s hs)).mem_nhds (h0V s (ht_sub s hs))
        obtain ⟨δ_s, hδs_pos, hball_s⟩ := Metric.mem_nhds_iff.mp hV_nhds
        refine ⟨δ_s, hδs_pos, fun p hp s hs => ?_⟩
        obtain ⟨s₀, hs₀_fin, hs_in⟩ := Set.mem_iUnion₂.mp (ht_cov hs)
        have hs₀_icc : s₀ ∈ Set.Icc (0 : ℝ) 1 := ht_sub s₀ hs₀_fin
        have hs_in' : s ∈ U_s s₀ hs₀_icc := by simp only [U_ext, hs₀_icc, ↓reduceDIte] at hs_in; exact hs_in
        have hp_V : p ∈ V_s s₀ hs₀_icc := by
          have := Set.mem_iInter₂.mp (hball_s hp) s₀ hs₀_fin
          simp only [V_ext, hs₀_icc, ↓reduceDIte] at this; exact this
        exact hUV s₀ hs₀_icc ⟨hs_in', hp_V⟩
      obtain ⟨δ_s, hδs_pos, hS_seg⟩ := hS_seg_nbhd
      filter_upwards [hmem_U, isOpen_ball.mem_nhds (mem_ball_self hδs_pos)] with p ⟨hp1, hp2, hU₁p, hU₂p⟩ hpδ
      set z₂ := H₂ a p
      set v := e1AlphaFree a p.1
      let g : ℝ → Fin 3 → ℂ := fun t => H₁ a (Γ₂ a ((t : ℂ) • v) z₂)
      have hg_deriv0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
        intro t ht
        have hqt := hS_seg p hpδ t ht
        set q := Γ₂ a ((t : ℂ) • v) z₂
        have hΓ_fd := ((hE2₂.2.2.2.2.2.1 a).2.2.2.1 z₂ hU₂p ((t : ℂ) • v) hqt.2.2.2.1).2.2.2
        have hline : HasDerivAt (fun τ : ℝ => (τ : ℂ) • v) v t := by
          have heq : (fun τ : ℝ => (τ : ℂ) • v) = fun τ : ℝ => τ • v := by
            funext τ; ext A; simp [Complex.real_smul]
          rw [heq]; simpa using (hasDerivAt_id t).smul_const v
        have hq_deriv : HasDerivAt (fun τ : ℝ => Γ₂ a ((τ : ℂ) • v) z₂)
            (v 0 • e1AlphaFieldNorm h₂ E₂ a 0 q + v 1 • e1AlphaFieldNorm h₂ E₂ a 1 q) t := by
          have h1 := (hΓ_fd.restrictScalars ℝ).comp_hasDerivAt t hline
          exact h1.congr_deriv (by simp [q])
        have hq1_r₁ : q.1 ∈ ball (0 : Point) r₁ := ball_subset_ball (min_le_left _ _) hqt.2.2.2.2.1
        have hq1_ρ₀ : q.1 ∈ ball (0 : Point) ρ₀ := ball_subset_ball (min_le_right _ _) hqt.2.2.2.2.1
        have hH₁_fd : HasFDerivAt (H₁ a) (fderiv ℂ (H₁ a) q) q :=
          ((hE2₁.2.2.2.2.2.1 a).2.1 q ⟨hq1_r₁, hqt.2.2.2.2.2⟩).differentiableAt.hasFDerivAt
        have hcomp := (hH₁_fd.restrictScalars ℝ).comp_hasDerivAt t hq_deriv
        refine hcomp.congr_deriv ?_
        change fderiv ℂ (H₁ a) q (v 0 • e1AlphaFieldNorm h₂ E₂ a 0 q +
          v 1 • e1AlphaFieldNorm h₂ E₂ a 1 q) = 0
        rw [map_add, map_smul, map_smul,
          ← (hloc_all q.1 hq1_ρ₀).2.2.2.1 a 0 q.2, ← (hloc_all q.1 hq1_ρ₀).2.2.2.1 a 1 q.2,
          (hE2₁.2.2.2.2.2.1 a).2.2.2.2.1 q ⟨hq1_r₁, hqt.2.2.2.2.2⟩ 0,
          (hE2₁.2.2.2.2.2.1 a).2.2.2.2.1 q ⟨hq1_r₁, hqt.2.2.2.2.2⟩ 1]
        simp
      have hg_eq : g 1 = g 0 :=
        (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
          (fun t ht => (hg_deriv0 t ht).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have h1 := (hg_deriv0 t ht).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
            rw [h1.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]; ext; simp)
          ⟨zero_le_one, le_refl 1⟩ ⟨le_refl 0, zero_le_one⟩
      have hg1 : g 1 = H₁ a p := by
        dsimp only [g]; rw [Complex.ofReal_one, one_smul]
        rw [((hE2₂.2.2.2.2.2.1 a).2.2.2.2.2 p
          ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hp1, hp2⟩ hU₂p).2]
      have hg0 : g 0 = z₂ := by
        dsimp only [g]; rw [Complex.ofReal_zero, zero_smul,
          ((hE2₂.2.2.2.2.2.1 a).2.2.1 z₂ hU₂p).1,
          ((hE2₁.2.2.2.2.2.1 a).2.2.1 z₂ hU₁p).2.2.2]
      rw [← hg1, hg_eq, hg0]
    exact fun p hp => hH₁_an.eqOn_of_preconnected_of_eventuallyEq hH₂_an hD_preconn h0_mem hev_H hp
  exact ⟨ρ₀, hρ₀_pos, hρ₀_le, hh_eq, hE_eq, hH_eq⟩

/-- Common short leaves with identical transport on both incidence discs. -/
private theorem qp4_bg_and_quotient_coincide
    {h₁ : MetricField} {R₀₁ r₁ ε₁ : ℝ} {E₁ : Point → Matrix Index Index ℂ}
    {U₁ : Bool → Set (Fin 3 → ℂ)} {O₁ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₁ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₁ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₁ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    {h₂ : MetricField} {R₀₂ r₂ ε₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ}
    {U₂ : Bool → Set (Fin 3 → ℂ)} {O₂ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₂ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₂ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₂ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    {lam₁ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {lam₂ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    (hE2₁ : IsE2ShortLeafData h₁ E₁ R₀₁ r₁ ε₁ U₁ O₁ φ₁ H₁ Γ₁)
    (hE2₂ : IsE2ShortLeafData h₂ E₂ R₀₂ r₂ ε₂ U₂ O₂ φ₂ H₂ Γ₂)
    (hLam₁ : ∀ a b, ∀ z ∈ O₁ a b, lam₁ a b z = e1TwoChartBundleTrans h₁ E₁ φ₁ Γ₁ a b z)
    (hLam₂ : ∀ a b, ∀ z ∈ O₂ a b, lam₂ a b z = e1TwoChartBundleTrans h₂ E₂ φ₂ Γ₂ a b z)
    (hh_ev : h₁ =ᶠ[𝓝 (0 : Point)] h₂) (hE_ev : E₁ =ᶠ[𝓝 (0 : Point)] E₂) :
    ∃ (R₀₀ r₀ ε₀ : ℝ) (U₀ : Bool → Set (Fin 3 → ℂ)) (O₀ : Bool → Bool → Set (Fin 3 → ℂ)),
      R₀₀ ≤ min R₀₁ R₀₂ ∧ r₀ ≤ min r₁ r₂ ∧
      (∀ a, ∀ p ∈ ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2, H₁ a p = H₂ a p) ∧
      (∀ a, U₀ a ⊆ U₁ a ∧ U₀ a ⊆ U₂ a) ∧
      (∀ a b, O₀ a b ⊆ O₁ a b ∧ O₀ a b ⊆ O₂ a b) ∧
      (∀ a b, O₀ a b = {z ∈ O₁ a b ∩ O₂ a b | z ∈ U₀ a ∧ φ₁ a b z ∈ U₀ b}) ∧
      IsE2ShortLeafData h₁ E₁ R₀₀ r₀ ε₀ U₀ O₀ φ₁ H₁ Γ₁ ∧
      (∀ a b, ∀ z ∈ O₀ a b, φ₁ a b z = φ₂ a b z ∧ lam₁ a b z = lam₂ a b z) ∧
      (∀ a, ∀ x ∈ ball (0 : Point) ε₀, ∀ ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ),
        e1ParallelFactor6 h₁ E₁ Γ₁ a (e1AlphaFree a x) (H₁ a (x, ζ)) =
          e1ParallelFactor6 h₂ E₂ Γ₂ a (e1AlphaFree a x) (H₂ a (x, ζ))) := by
  classical
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_le, hh_eq, hE_eq, hH_eq⟩ :=
    qp4_bg_metric_and_H_coincide hE2₁ hE2₂ hh_ev hE_ev
  have hloc_all := qp4_local_fields_eq hh_eq hE_eq
  have hr₁_pos : 0 < r₁ := lt_trans hE2₁.2.1 hE2₁.2.2.1
  have hr₂_pos : 0 < r₂ := lt_trans hE2₂.2.1 hE2₂.2.2.1
  let R₀₀ : ℝ := ρ₀
  have hR₀₀_pos : 0 < R₀₀ := hρ₀_pos
  have hFlat₀ : HasFlatCommutingAlpha h₁ E₁ R₀₀ :=
    ⟨hR₀₀_pos, fun a p hp1 hp2 => hE2₁.1.2 a p
      (ball_subset_ball (hρ₀_le.trans (min_le_left _ _)) hp1) hp2⟩
  have hMα_exists : ∃ Mα : ℝ, 0 ≤ Mα ∧
      ∀ (a : Bool) (A : SpinIndex) (p : Point × ℂ),
        p ∈ closedBall (0 : Point) (R₀₀ / 2) ×ˢ closedBall (0 : ℂ) 2 →
          ‖(e1AlphaFieldNorm h₁ E₁ a A p).1‖ ≤ Mα := by
    let Kp : Set (Point × ℂ) := closedBall (0 : Point) (R₀₀ / 2) ×ˢ closedBall (0 : ℂ) 2
    have hKp_comp : IsCompact Kp := (isCompact_closedBall 0 _).prod (isCompact_closedBall 0 2)
    have hKp_sub : Kp ⊆ ball (0 : Point) R₀₀ ×ˢ ball (0 : ℂ) 4 := by
      rintro ⟨x, ζ⟩ ⟨hx, hζ⟩
      rw [mem_closedBall_zero_iff] at hx hζ
      exact ⟨by rw [mem_ball_zero_iff]; linarith, by rw [mem_ball_zero_iff]; linarith⟩
    have hfor : ∀ a A, ∃ C : ℝ, ∀ p ∈ Kp, ‖(e1AlphaFieldNorm h₁ E₁ a A p).1‖ ≤ C := by
      intro a A
      have hcont : ContinuousOn (fun p : Point × ℂ => (e1AlphaFieldNorm h₁ E₁ a A p).1) Kp :=
        fun p hp => (continuous_fst.continuousAt.comp
          ((hFlat₀.2 a p (hKp_sub hp).1 (hKp_sub hp).2).2.1 A).1.continuousAt).continuousWithinAt
      exact hKp_comp.exists_bound_of_continuousOn hcont
    obtain ⟨C00, hC00⟩ := hfor false 0
    obtain ⟨C01, hC01⟩ := hfor false 1
    obtain ⟨C10, hC10⟩ := hfor true 0
    obtain ⟨C11, hC11⟩ := hfor true 1
    let Mα := max 0 (max (max C00 C01) (max C10 C11))
    refine ⟨Mα, le_max_left _ _, fun a A p hp => ?_⟩
    cases a <;> fin_cases A
    · exact (hC00 p hp).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hC01 p hp).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hC10 p hp).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hC11 p hp).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨Mα, hMα_nonneg, hMα_bound⟩ := hMα_exists
  let r_cap : ℝ := min (min r₁ r₂) (R₀₀ / 2)
  have hrcap_pos : 0 < r_cap := lt_min (lt_min hr₁_pos hr₂_pos) (half_pos hR₀₀_pos)
  let r₀ : ℝ := min (r_cap / 4) (r_cap / (16 * Mα + 16))
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (div_pos hrcap_pos (by linarith))
  have hr₀_le_rcap4 : r₀ ≤ r_cap / 4 := min_le_left _ _
  have hr₀_mvt : 4 * Mα * r₀ < r_cap / 4 := by
    have hle : r₀ ≤ r_cap / (16 * Mα + 16) := min_le_right _ _
    have h1 : (16 * Mα + 16) * r₀ ≤ r_cap := by
      have h2 := mul_le_mul_of_nonneg_left hle (show 0 ≤ 16 * Mα + 16 by linarith)
      have hpos : (16 * Mα + 16) ≠ 0 := by linarith
      rwa [mul_div_cancel₀ _ hpos] at h2
    linarith
  have hr₀_le_rmin : r₀ ≤ min r₁ r₂ :=
    le_trans hr₀_le_rcap4 (by linarith [min_le_left (min r₁ r₂) (R₀₀ / 2)])
  have h2r₀_lt_R₀₀ : 2 * r₀ < R₀₀ := by
    have h1 : r_cap ≤ R₀₀ / 2 := min_le_right _ _
    linarith
  let ε₀ : ℝ := min (min ε₁ ε₂) (min (r₀ / 4) (r₀ / (8 * Mα + 8)))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min hE2₁.2.1 hE2₂.2.1) (lt_min (by positivity) (div_pos hr₀_pos (by linarith)))
  have hε₀_le_emin : ε₀ ≤ min ε₁ ε₂ := min_le_left _ _
  have hε₀_lt_r₀ : ε₀ < r₀ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hε₀_mvt : 2 * Mα * ε₀ < r₀ / 4 := by
    have hle : ε₀ ≤ r₀ / (8 * Mα + 8) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : (8 * Mα + 8) * ε₀ ≤ r₀ := by
      have h2 := mul_le_mul_of_nonneg_left hle (show 0 ≤ 8 * Mα + 8 by linarith)
      have hpos : (8 * Mα + 8) ≠ 0 := by linarith
      rwa [mul_div_cancel₀ _ hpos] at h2
    linarith
  let U₀ : Bool → Set (Fin 3 → ℂ) := fun a =>
    {z | z ∈ U₁ a ∧ z ∈ U₂ a ∧ ‖(e1AlphaSection a z).1‖ < r₀}
  have hU₀_open : ∀ a, IsOpen (U₀ a) := by
    intro a
    have hcont : Continuous (fun z : Fin 3 → ℂ => ‖(e1AlphaSection a z).1‖) :=
      (continuous_fst.comp (qp4_e1AlphaSection_cont a)).norm
    exact (hE2₁.2.2.2.2.1.1 a).inter ((hE2₂.2.2.2.2.1.1 a).inter (isOpen_Iio.preimage hcont))
  have hboot_fwd : ∀ (a : Bool) (z : Fin 3 → ℂ) (lam : Fin 2 → ℂ),
      z ∈ U₀ a → lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₀) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (Γ₁ a ((s : ℂ) • lam) z).1 ∈ ball (0 : Point) r_cap ∧
        (Γ₂ a ((s : ℂ) • lam) z).1 ∈ ball (0 : Point) r_cap := by
    have hboot_one : ∀ (h : MetricField) (E : Point → Matrix Index Index ℂ)
        (R₀ r ε : ℝ) (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
        (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
        (H : Bool → Point × ℂ → Fin 3 → ℂ)
        (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
        IsE2ShortLeafData h E R₀ r ε U O φ H Γ →
        r₀ ≤ r →
        (∀ a A p, p ∈ closedBall (0 : Point) (R₀₀ / 2) ×ˢ closedBall (0 : ℂ) 2 →
          ‖(e1AlphaFieldNorm h E a A p).1‖ ≤ Mα) →
        ∀ (a : Bool) (z : Fin 3 → ℂ) (lam : Fin 2 → ℂ),
          z ∈ U a → ‖(e1AlphaSection a z).1‖ < r₀ → lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₀) →
          ∀ s ∈ Set.Icc (0 : ℝ) 1, (Γ a ((s : ℂ) • lam) z).1 ∈ ball (0 : Point) r_cap := by
      intro h E R₀ r ε U O φ H Γ hE2 hr₀_r hM a z lam hzU hz0 hlam
      let γ : ℝ → Point := fun t => (Γ a ((t : ℂ) • lam) z).1
      have hlam_norm : ‖lam‖ < 2 * r₀ := mem_ball_zero_iff.mp hlam
      have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
        intro t ht
        have htl : (t : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
          rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          have : t * ‖lam‖ ≤ 1 * ‖lam‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          linarith
        have hΓ_c : ContinuousAt (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2) (((t : ℂ) • lam), z) :=
          ((hE2.2.2.2.2.2.1 a).1 (((t : ℂ) • lam), z) ⟨htl, hzU⟩).continuousAt
        have hline : ContinuousAt (fun τ : ℝ => (((τ : ℂ) • lam), z)) t :=
          ((Complex.continuous_ofReal.continuousAt.smul continuousAt_const).prodMk continuousAt_const)
        exact (ContinuousAt.comp (g := Prod.fst) continuous_fst.continuousAt
          (ContinuousAt.comp (g := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2)
            (f := fun τ : ℝ => (((τ : ℂ) • lam), z)) hΓ_c hline)).continuousWithinAt
      have hγ0 : ‖γ 0‖ < r₀ := by
        change ‖(Γ a ((0 : ℂ) • lam) z).1‖ < r₀
        rw [zero_smul, ((hE2.2.2.2.2.2.1 a).2.2.1 z hzU).1]; exact hz0
      by_contra hbad
      push Not at hbad
      obtain ⟨s₁, hs₁_icc, hs₁_ge⟩ := hbad
      rw [mem_ball_zero_iff, not_lt] at hs₁_ge
      let Sbad : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | r_cap / 2 ≤ ‖γ t‖}
      have hS_ne : Sbad.Nonempty := ⟨s₁, hs₁_icc, by linarith⟩
      have hS_bdd : BddBelow Sbad := ⟨0, fun t ht => ht.1.1⟩
      have hS_closed : IsClosed Sbad := by
        have heq : Sbad = Set.Icc (0 : ℝ) 1 ∩ (fun t => ‖γ t‖) ⁻¹' Set.Ici (r_cap / 2) := rfl
        rw [heq]
        exact hγ_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      let sstar : ℝ := sInf Sbad
      have hsstar_mem : sstar ∈ Sbad := hS_closed.csInf_mem hS_ne hS_bdd
      have hle_on : ∀ t ∈ Set.Icc (0 : ℝ) sstar, ‖γ t‖ ≤ r_cap / 2 := by
        intro t ht
        by_cases hlt : t < sstar
        · by_contra hgt
          push Not at hgt
          have ht_bad : t ∈ Sbad := ⟨⟨ht.1, (le_of_lt hlt).trans hsstar_mem.1.2⟩, le_of_lt hgt⟩
          exact not_lt.mpr (csInf_le hS_bdd ht_bad) hlt
        · have heq : t = sstar := le_antisymm ht.2 (not_lt.mp hlt)
          subst heq
          by_contra hgt
          push Not at hgt
          have hs_pos : 0 < sstar := by
            by_contra h0
            have h0eq : sstar = 0 := le_antisymm (not_lt.mp h0) hsstar_mem.1.1
            rw [h0eq] at hgt; linarith [hr₀_le_rcap4]
          have hmem_gt : {u | r_cap / 2 < ‖γ u‖} ∈ 𝓝[Set.Icc (0 : ℝ) 1] sstar :=
            (hγ_cont.norm sstar hsstar_mem.1).eventually (isOpen_Ioi.mem_nhds hgt)
          obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hmem_gt
          let u := max 0 (sstar - δ' / 2)
          have hu_lt : u < sstar := max_lt hs_pos (by linarith)
          have hu_icc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, (le_of_lt hu_lt).trans hsstar_mem.1.2⟩
          have hu_dist : dist u sstar < δ' := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt), neg_sub]
            have : sstar - δ' / 2 ≤ u := le_max_right _ _
            linarith
          have hu_gt : r_cap / 2 < ‖γ u‖ := hδ' ⟨mem_ball.mpr hu_dist, hu_icc⟩
          exact not_lt.mpr (csInf_le hS_bdd ⟨hu_icc, le_of_lt hu_gt⟩) hu_lt
      have hderiv_le : ∀ t ∈ Set.Icc (0 : ℝ) sstar, DifferentiableAt ℝ γ t ∧ ‖deriv γ t‖ ≤ 2 * Mα * ‖lam‖ := by
        intro t ht
        have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hsstar_mem.1.2⟩
        have htl : (t : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
          rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_icc.1]
          have : t * ‖lam‖ ≤ 1 * ‖lam‖ := mul_le_mul_of_nonneg_right ht_icc.2 (norm_nonneg _)
          linarith
        set pt := Γ a ((t : ℂ) • lam) z
        have hpt_Kp : pt ∈ closedBall (0 : Point) (R₀₀ / 2) ×ˢ closedBall (0 : ℂ) 2 := by
          refine ⟨mem_closedBall_zero_iff.mpr ?_, ball_subset_closedBall
            ((hE2.2.2.2.2.2.1 a).2.2.2.1 z hzU ((t : ℂ) • lam) htl).2.1⟩
          have h1 := hle_on t ht
          have h2 : r_cap ≤ R₀₀ / 2 := min_le_right _ _
          linarith
        have hΓ_fd := ((hE2.2.2.2.2.2.1 a).2.2.2.1 z hzU ((t : ℂ) • lam) htl).2.2.2
        have hline : HasDerivAt (fun τ : ℝ => (τ : ℂ) • lam) lam t := by
          have heq : (fun τ : ℝ => (τ : ℂ) • lam) = fun τ : ℝ => τ • lam := by
            funext τ; ext A; simp [Complex.real_smul]
          rw [heq]; simpa using (hasDerivAt_id t).smul_const lam
        have hcomp := ((hasFDerivAt_fst.comp ((t : ℂ) • lam) hΓ_fd).restrictScalars ℝ).comp_hasDerivAt t hline
        have hγ_eq : γ = (Prod.fst ∘ fun mu => Γ a mu z) ∘ fun τ : ℝ => (τ : ℂ) • lam := rfl
        refine ⟨by rw [hγ_eq]; exact hcomp.differentiableAt, ?_⟩
        rw [hγ_eq, hcomp.deriv]
        change ‖lam 0 • (e1AlphaFieldNorm h E a 0 pt).1 + lam 1 • (e1AlphaFieldNorm h E a 1 pt).1‖ ≤
          2 * Mα * ‖lam‖
        calc
          ‖lam 0 • (e1AlphaFieldNorm h E a 0 pt).1 + lam 1 • (e1AlphaFieldNorm h E a 1 pt).1‖
              ≤ ‖lam 0 • (e1AlphaFieldNorm h E a 0 pt).1‖ + ‖lam 1 • (e1AlphaFieldNorm h E a 1 pt).1‖ :=
                norm_add_le _ _
          _ = ‖lam 0‖ * ‖(e1AlphaFieldNorm h E a 0 pt).1‖ + ‖lam 1‖ * ‖(e1AlphaFieldNorm h E a 1 pt).1‖ := by
                rw [norm_smul, norm_smul]
          _ ≤ ‖lam‖ * Mα + ‖lam‖ * Mα := by
                have h0 := mul_le_mul (norm_le_pi_norm lam 0) (hM a 0 pt hpt_Kp) (norm_nonneg _) (norm_nonneg _)
                have h1 := mul_le_mul (norm_le_pi_norm lam 1) (hM a 1 pt hpt_Kp) (norm_nonneg _) (norm_nonneg _)
                linarith
          _ = 2 * Mα * ‖lam‖ := by ring
      have hmvt : ‖γ sstar - γ 0‖ ≤ (2 * Mα * ‖lam‖) * ‖sstar - 0‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => (hderiv_le t ht).1)
          (fun t ht => (hderiv_le t ht).2) (convex_Icc 0 sstar)
          ⟨le_refl 0, hsstar_mem.1.1⟩ ⟨hsstar_mem.1.1, le_refl sstar⟩
      have hss_norm : ‖sstar - 0‖ ≤ 1 := by
        rw [sub_zero, Real.norm_of_nonneg hsstar_mem.1.1]; exact hsstar_mem.1.2
      have hstep : ‖γ sstar - γ 0‖ ≤ 4 * Mα * r₀ := by
        have h1 : (2 * Mα * ‖lam‖) * ‖sstar - 0‖ ≤ (2 * Mα * ‖lam‖) * 1 :=
          mul_le_mul_of_nonneg_left hss_norm (by positivity)
        have h2 : 2 * Mα * ‖lam‖ ≤ 2 * Mα * (2 * r₀) :=
          mul_le_mul_of_nonneg_left (le_of_lt hlam_norm) (by linarith)
        linarith
      have htri : ‖γ sstar‖ ≤ ‖γ 0‖ + ‖γ sstar - γ 0‖ := by
        calc ‖γ sstar‖ = ‖γ 0 + (γ sstar - γ 0)‖ := by rw [add_sub_cancel]
          _ ≤ ‖γ 0‖ + ‖γ sstar - γ 0‖ := norm_add_le _ _
      have hss_ge : r_cap / 2 ≤ ‖γ sstar‖ := hsstar_mem.2
      linarith [hss_ge, hγ0, hr₀_le_rcap4, hr₀_mvt, hstep, htri]
    intro a z lam hzU₀ hlam s hs
    have hM₂ : ∀ a A p, p ∈ closedBall (0 : Point) (R₀₀ / 2) ×ˢ closedBall (0 : ℂ) 2 →
        ‖(e1AlphaFieldNorm h₂ E₂ a A p).1‖ ≤ Mα := by
      intro a' A p hp
      have hp1 : p.1 ∈ ball (0 : Point) ρ₀ := by
        rw [mem_ball_zero_iff]; have := mem_closedBall_zero_iff.mp hp.1; linarith
      rw [← (hloc_all p.1 hp1).2.2.2.1 a' A p.2]
      exact hMα_bound a' A p hp
    exact ⟨hboot_one h₁ E₁ R₀₁ r₁ ε₁ U₁ O₁ φ₁ H₁ Γ₁ hE2₁ (hr₀_le_rmin.trans (min_le_left _ _))
        hMα_bound a z lam hzU₀.1 hzU₀.2.2 hlam s hs,
      hboot_one h₂ E₂ R₀₂ r₂ ε₂ U₂ O₂ φ₂ H₂ Γ₂ hE2₂ (hr₀_le_rmin.trans (min_le_right _ _))
        hM₂ a z lam hzU₀.2.1 hzU₀.2.2 hlam s hs⟩
  have hΓ_eq : ∀ a, ∀ z ∈ U₀ a, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₀), Γ₁ a lam z = Γ₂ a lam z := by
    intro a z hzU₀ lam hlam
    let g : ℝ → Fin 3 → ℂ := fun t => H₁ a (Γ₂ a ((t : ℂ) • lam) z)
    have hlam_r₂ : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₂) :=
      ball_subset_ball (by linarith [hr₀_le_rmin.trans (min_le_right _ _)]) hlam
    have hg_deriv0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
      intro t ht
      have htl : (t : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₂) := by
        rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        have hln := mem_ball_zero_iff.mp hlam_r₂
        have : t * ‖lam‖ ≤ 1 * ‖lam‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        linarith
      set q := Γ₂ a ((t : ℂ) • lam) z
      have hq1_cap : q.1 ∈ ball (0 : Point) r_cap := (hboot_fwd a z lam hzU₀ hlam t ht).2
      have hq1_r₁ : q.1 ∈ ball (0 : Point) r₁ :=
        ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hq1_cap
      have hq1_ρ₀ : q.1 ∈ ball (0 : Point) ρ₀ :=
        ball_subset_ball (le_trans (min_le_right _ _) (by linarith)) hq1_cap
      have hq2_2 : q.2 ∈ ball (0 : ℂ) 2 := ((hE2₂.2.2.2.2.2.1 a).2.2.2.1 z hzU₀.2.1 _ htl).2.1
      have hΓ_fd := ((hE2₂.2.2.2.2.2.1 a).2.2.2.1 z hzU₀.2.1 _ htl).2.2.2
      have hline : HasDerivAt (fun τ : ℝ => (τ : ℂ) • lam) lam t := by
        have heq : (fun τ : ℝ => (τ : ℂ) • lam) = fun τ : ℝ => τ • lam := by
          funext τ; ext A; simp [Complex.real_smul]
        rw [heq]; simpa using (hasDerivAt_id t).smul_const lam
      have hq_deriv : HasDerivAt (fun τ : ℝ => Γ₂ a ((τ : ℂ) • lam) z)
          (lam 0 • e1AlphaFieldNorm h₂ E₂ a 0 q + lam 1 • e1AlphaFieldNorm h₂ E₂ a 1 q) t := by
        have h1 := (hΓ_fd.restrictScalars ℝ).comp_hasDerivAt t hline
        exact h1.congr_deriv (by simp [q])
      have hH₁_fd : HasFDerivAt (H₁ a) (fderiv ℂ (H₁ a) q) q :=
        ((hE2₁.2.2.2.2.2.1 a).2.1 q ⟨hq1_r₁, hq2_2⟩).differentiableAt.hasFDerivAt
      have hcomp := (hH₁_fd.restrictScalars ℝ).comp_hasDerivAt t hq_deriv
      refine hcomp.congr_deriv ?_
      change fderiv ℂ (H₁ a) q (lam 0 • e1AlphaFieldNorm h₂ E₂ a 0 q +
        lam 1 • e1AlphaFieldNorm h₂ E₂ a 1 q) = 0
      rw [map_add, map_smul, map_smul,
        ← (hloc_all q.1 hq1_ρ₀).2.2.2.1 a 0 q.2, ← (hloc_all q.1 hq1_ρ₀).2.2.2.1 a 1 q.2,
        (hE2₁.2.2.2.2.2.1 a).2.2.2.2.1 q ⟨hq1_r₁, hq2_2⟩ 0,
        (hE2₁.2.2.2.2.2.1 a).2.2.2.2.1 q ⟨hq1_r₁, hq2_2⟩ 1]
      simp
    have hg_eq : g 1 = g 0 :=
      (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hg_deriv0 t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have h1 := (hg_deriv0 t ht).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
          rw [h1.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]; ext; simp)
        ⟨zero_le_one, le_refl 1⟩ ⟨le_refl 0, zero_le_one⟩
    have hH₁_p : H₁ a (Γ₂ a lam z) = z := by
      have hg1 : g 1 = H₁ a (Γ₂ a lam z) := by dsimp only [g]; rw [Complex.ofReal_one, one_smul]
      have hg0 : g 0 = z := by
        dsimp only [g]; rw [Complex.ofReal_zero, zero_smul,
          ((hE2₂.2.2.2.2.2.1 a).2.2.1 z hzU₀.2.1).1, ((hE2₁.2.2.2.2.2.1 a).2.2.1 z hzU₀.1).2.2.2]
      rw [← hg1, hg_eq, hg0]
    have hp1_r₁ : (Γ₂ a lam z).1 ∈ ball (0 : Point) r₁ := by
      have h1 := (hboot_fwd a z lam hzU₀ hlam 1 ⟨zero_le_one, le_refl 1⟩).2
      rw [Complex.ofReal_one, one_smul] at h1
      exact ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) h1
    have hp2_2 : (Γ₂ a lam z).2 ∈ ball (0 : ℂ) 2 := ((hE2₂.2.2.2.2.2.1 a).2.2.2.1 z hzU₀.2.1 lam hlam_r₂).2.1
    have hfree : e1AlphaFree a (Γ₂ a lam z).1 = lam :=
      ((hE2₂.2.2.2.2.2.1 a).2.2.2.1 z hzU₀.2.1 lam hlam_r₂).2.2.1
    have hinv := ((hE2₁.2.2.2.2.2.1 a).2.2.2.2.2 (Γ₂ a lam z) ⟨hp1_r₁, hp2_2⟩
      (by rw [hH₁_p]; exact hzU₀.1)).2
    rwa [hfree, hH₁_p] at hinv
  have hboot_bwd : ∀ (a : Bool) (x : Point) (ζ : ℂ),
      x ∈ ball (0 : Point) ε₀ → ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) →
      H₁ a (x, ζ) ∈ U₀ a ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (Γ₁ a ((s : ℂ) • e1AlphaFree a x) (H₁ a (x, ζ))).1 ∈ ball (0 : Point) r₀ ∧
        (Γ₁ a ((s : ℂ) • e1AlphaFree a x) (H₁ a (x, ζ))).2 ∈ ball (0 : ℂ) 2 := by
    intro a x ζ hx hζ
    have hx₁ : x ∈ ball (0 : Point) ε₁ := ball_subset_ball (hε₀_le_emin.trans (min_le_left _ _)) hx
    have hx₂ : x ∈ ball (0 : Point) ε₂ := ball_subset_ball (hε₀_le_emin.trans (min_le_right _ _)) hx
    have hH₁_U₁ : H₁ a (x, ζ) ∈ U₁ a := (hE2₁.2.2.2.2.2.2.2.2.1 a x hx₁ ζ hζ).1
    have hH₁_U₂ : H₁ a (x, ζ) ∈ U₂ a := by
      have hx_rmin : x ∈ ball (0 : Point) (min r₁ r₂) :=
        ball_subset_ball (le_min (hε₀_le_emin.trans ((min_le_left _ _).trans (le_of_lt hE2₁.2.2.1)))
          (hε₀_le_emin.trans ((min_le_right _ _).trans (le_of_lt hE2₂.2.2.1)))) hx
      rw [hH_eq a (x, ζ) ⟨hx_rmin, ball_subset_ball (by norm_num) hζ⟩]
      exact (hE2₂.2.2.2.2.2.2.2.2.1 a x hx₂ ζ hζ).1
    set z := H₁ a (x, ζ)
    set v := e1AlphaFree a x
    have hv_norm : ‖v‖ < ε₀ := lt_of_le_of_lt (qp4_e1AlphaFree_norm_le a x) (mem_ball_zero_iff.mp hx)
    have hseg₁ := (hE2₁.2.2.2.2.2.2.2.2.1 a x hx₁ ζ hζ).2
    let γ : ℝ → Point := fun t => (Γ₁ a ((t : ℂ) • v) z).1
    have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      have htl : (t : ℂ) • v ∈ ball (0 : Fin 2 → ℂ) (2 * r₁) := by
        rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        have : t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        linarith [hε₀_lt_r₀, hr₀_le_rmin.trans (min_le_left _ _)]
      have hΓ_c : ContinuousAt (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ₁ a q.1 q.2) (((t : ℂ) • v), z) :=
        ((hE2₁.2.2.2.2.2.1 a).1 (((t : ℂ) • v), z) ⟨htl, hH₁_U₁⟩).continuousAt
      have hline : ContinuousAt (fun τ : ℝ => (((τ : ℂ) • v), z)) t :=
        ((Complex.continuous_ofReal.continuousAt.smul continuousAt_const).prodMk continuousAt_const)
      exact (ContinuousAt.comp (g := Prod.fst) continuous_fst.continuousAt
        (ContinuousAt.comp (g := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ₁ a q.1 q.2)
          (f := fun τ : ℝ => (((τ : ℂ) • v), z)) hΓ_c hline)).continuousWithinAt
    have hγ1 : γ 1 = x := by
      change (Γ₁ a ((1 : ℂ) • v) z).1 = x
      rw [one_smul]
      have hx_r₁ : x ∈ ball (0 : Point) r₁ := ball_subset_ball (le_of_lt hE2₁.2.2.1) hx₁
      have h := ((hE2₁.2.2.2.2.2.1 a).2.2.2.2.2 (x, ζ) ⟨hx_r₁, ball_subset_ball (by norm_num) hζ⟩ hH₁_U₁).2
      exact congrArg Prod.fst h
    have hstay : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s‖ < r₀ := by
      by_contra hbad
      push Not at hbad
      obtain ⟨s₁, hs₁_icc, hs₁_ge⟩ := hbad
      let Sbad : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | r₀ / 2 ≤ ‖γ t‖}
      have hS_ne : Sbad.Nonempty := ⟨s₁, hs₁_icc, by linarith⟩
      have hS_bdd : BddAbove Sbad := ⟨1, fun t ht => ht.1.2⟩
      have hS_closed : IsClosed Sbad := by
        have heq : Sbad = Set.Icc (0 : ℝ) 1 ∩ (fun t => ‖γ t‖) ⁻¹' Set.Ici (r₀ / 2) := rfl
        rw [heq]
        exact hγ_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      let sstar : ℝ := sSup Sbad
      have hsstar_mem : sstar ∈ Sbad := hS_closed.csSup_mem hS_ne hS_bdd
      have hle_on : ∀ t ∈ Set.Icc sstar 1, ‖γ t‖ ≤ r₀ / 2 := by
        intro t ht
        by_cases hgt : sstar < t
        · by_contra hbadt
          push Not at hbadt
          have ht_bad : t ∈ Sbad := ⟨⟨hsstar_mem.1.1.trans (le_of_lt hgt), ht.2⟩, le_of_lt hbadt⟩
          exact not_lt.mpr (le_csSup hS_bdd ht_bad) hgt
        · have heq : t = sstar := le_antisymm (not_lt.mp hgt) ht.1
          subst heq
          by_contra hbadt
          push Not at hbadt
          have hs_lt1 : sstar < 1 := by
            by_contra hge1
            have h1eq : sstar = 1 := le_antisymm hsstar_mem.1.2 (not_lt.mp hge1)
            rw [h1eq, hγ1] at hbadt
            have hx_lt : ‖x‖ < ε₀ := mem_ball_zero_iff.mp hx
            have hε_le : ε₀ ≤ r₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
            linarith
          have hmem_gt : {u | r₀ / 2 < ‖γ u‖} ∈ 𝓝[Set.Icc (0 : ℝ) 1] sstar :=
            (hγ_cont.norm sstar hsstar_mem.1).eventually (isOpen_Ioi.mem_nhds hbadt)
          obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hmem_gt
          let u := min 1 (sstar + δ' / 2)
          have hu_gt : sstar < u := lt_min hs_lt1 (by linarith)
          have hu_icc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hsstar_mem.1.1.trans (le_of_lt hu_gt), min_le_left _ _⟩
          have hu_dist : dist u sstar < δ' := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
            have : u ≤ sstar + δ' / 2 := min_le_right _ _
            linarith
          have hu_gt_val : r₀ / 2 < ‖γ u‖ := hδ' ⟨mem_ball.mpr hu_dist, hu_icc⟩
          exact not_lt.mpr (le_csSup hS_bdd ⟨hu_icc, le_of_lt hu_gt_val⟩) hu_gt
      have hderiv_le : ∀ t ∈ Set.Icc sstar 1, DifferentiableAt ℝ γ t ∧ ‖deriv γ t‖ ≤ 2 * Mα * ‖v‖ := by
        intro t ht
        have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hsstar_mem.1.1.trans ht.1, ht.2⟩
        have htl : (t : ℂ) • v ∈ ball (0 : Fin 2 → ℂ) (2 * r₁) := by
          rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_icc.1]
          have : t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht_icc.2 (norm_nonneg _)
          linarith [hε₀_lt_r₀, hr₀_le_rmin.trans (min_le_left _ _)]
        set pt := Γ₁ a ((t : ℂ) • v) z
        have hpt_Kp : pt ∈ closedBall (0 : Point) (R₀₀ / 2) ×ˢ closedBall (0 : ℂ) 2 := by
          refine ⟨mem_closedBall_zero_iff.mpr ?_, ball_subset_closedBall (hseg₁ t ht_icc).2⟩
          have h1 := hle_on t ht
          have h2 : r_cap ≤ R₀₀ / 2 := min_le_right _ _
          linarith [hr₀_le_rcap4]
        have hΓ_fd := ((hE2₁.2.2.2.2.2.1 a).2.2.2.1 z hH₁_U₁ ((t : ℂ) • v) htl).2.2.2
        have hline : HasDerivAt (fun τ : ℝ => (τ : ℂ) • v) v t := by
          have heq : (fun τ : ℝ => (τ : ℂ) • v) = fun τ : ℝ => τ • v := by
            funext τ; ext A; simp [Complex.real_smul]
          rw [heq]; simpa using (hasDerivAt_id t).smul_const v
        have hcomp := ((hasFDerivAt_fst.comp ((t : ℂ) • v) hΓ_fd).restrictScalars ℝ).comp_hasDerivAt t hline
        have hγ_eq : γ = (Prod.fst ∘ fun mu => Γ₁ a mu z) ∘ fun τ : ℝ => (τ : ℂ) • v := rfl
        refine ⟨by rw [hγ_eq]; exact hcomp.differentiableAt, ?_⟩
        rw [hγ_eq, hcomp.deriv]
        change ‖v 0 • (e1AlphaFieldNorm h₁ E₁ a 0 pt).1 + v 1 • (e1AlphaFieldNorm h₁ E₁ a 1 pt).1‖ ≤
          2 * Mα * ‖v‖
        calc
          ‖v 0 • (e1AlphaFieldNorm h₁ E₁ a 0 pt).1 + v 1 • (e1AlphaFieldNorm h₁ E₁ a 1 pt).1‖
              ≤ ‖v 0 • (e1AlphaFieldNorm h₁ E₁ a 0 pt).1‖ + ‖v 1 • (e1AlphaFieldNorm h₁ E₁ a 1 pt).1‖ :=
                norm_add_le _ _
          _ = ‖v 0‖ * ‖(e1AlphaFieldNorm h₁ E₁ a 0 pt).1‖ + ‖v 1‖ * ‖(e1AlphaFieldNorm h₁ E₁ a 1 pt).1‖ := by
                rw [norm_smul, norm_smul]
          _ ≤ ‖v‖ * Mα + ‖v‖ * Mα := by
                have h0 := mul_le_mul (norm_le_pi_norm v 0) (hMα_bound a 0 pt hpt_Kp) (norm_nonneg _) (norm_nonneg _)
                have h1 := mul_le_mul (norm_le_pi_norm v 1) (hMα_bound a 1 pt hpt_Kp) (norm_nonneg _) (norm_nonneg _)
                linarith
          _ = 2 * Mα * ‖v‖ := by ring
      have hmvt : ‖γ 1 - γ sstar‖ ≤ (2 * Mα * ‖v‖) * ‖1 - sstar‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => (hderiv_le t ht).1)
          (fun t ht => (hderiv_le t ht).2) (convex_Icc sstar 1)
          ⟨le_refl sstar, hsstar_mem.1.2⟩ ⟨hsstar_mem.1.2, le_refl 1⟩
      have hss_norm : ‖1 - sstar‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr hsstar_mem.1.2)]; linarith [hsstar_mem.1.1]
      have hstep : ‖γ 1 - γ sstar‖ ≤ 2 * Mα * ε₀ := by
        have h1 : (2 * Mα * ‖v‖) * ‖1 - sstar‖ ≤ (2 * Mα * ‖v‖) * 1 :=
          mul_le_mul_of_nonneg_left hss_norm (by positivity)
        have h2 : 2 * Mα * ‖v‖ ≤ 2 * Mα * ε₀ :=
          mul_le_mul_of_nonneg_left (le_of_lt hv_norm) (by linarith)
        linarith
      have htri : ‖γ sstar‖ ≤ ‖γ 1‖ + ‖γ 1 - γ sstar‖ := by
        calc ‖γ sstar‖ = ‖γ 1 - (γ 1 - γ sstar)‖ := by abel_nf
          _ ≤ ‖γ 1‖ + ‖γ 1 - γ sstar‖ := norm_sub_le _ _
      rw [hγ1] at htri hstep
      have hx_lt : ‖x‖ < ε₀ := mem_ball_zero_iff.mp hx
      have hε_le : ε₀ ≤ r₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hss_ge : r₀ / 2 ≤ ‖γ sstar‖ := hsstar_mem.2
      linarith [hss_ge, hε₀_mvt, htri, hstep, hx_lt, hε_le]
    refine ⟨⟨hH₁_U₁, hH₁_U₂, ?_⟩, fun s hs => ⟨mem_ball_zero_iff.mpr (hstay s hs), (hseg₁ s hs).2⟩⟩
    have h0 := hstay 0 ⟨le_refl 0, zero_le_one⟩
    change ‖(Γ₁ a ((0 : ℂ) • v) z).1‖ < r₀ at h0
    rwa [zero_smul, ((hE2₁.2.2.2.2.2.1 a).2.2.1 z hH₁_U₁).1] at h0
  let O₀ : Bool → Bool → Set (Fin 3 → ℂ) := fun a b =>
    {z | z ∈ O₁ a b ∧ z ∈ O₂ a b ∧ z ∈ U₀ a ∧ φ₁ a b z ∈ U₀ b}
  have hφ_eq : ∀ a b, ∀ z ∈ O₀ a b, φ₁ a b z = φ₂ a b z := by
    intro a b z hz
    by_cases hab : a = b
    · subst hab
      rw [(hE2₁.2.2.2.2.1.2.2.1 a).2 z hz.2.2.1.1, (hE2₂.2.2.2.2.1.2.2.1 a).2 z hz.2.2.1.2.1]
    · have hb : b = !a := qp4_bool_ne hab
      subst hb
      have h1 := hE2₁.2.2.2.2.2.2.1 a z hz.1
      have h2 := hE2₂.2.2.2.2.2.2.1 a z hz.2.1
      rw [← h1.2.2, ← h2.2.2]
      exact hH_eq (!a) ((e1AlphaSection a z).1, (e1AlphaSection a z).2⁻¹)
        ⟨mem_ball_zero_iff.mpr (lt_of_lt_of_le hz.2.2.1.2.2 hr₀_le_rmin), h1.2.1⟩
  have hAtlas₀ : IsHoloAtlas 3 U₀ O₀ φ₁ := by
    have hA₁ := hE2₁.2.2.2.2.1
    have hA₂ := hE2₂.2.2.2.2.1
    refine ⟨hU₀_open, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      refine ⟨?_, fun _ hz => hz.2.2.1⟩
      have h1 : IsOpen {z ∈ O₁ a b | φ₁ a b z ∈ U₀ b} :=
        (hA₁.2.2.2.1 a b).continuousOn.isOpen_inter_preimage (hA₁.2.1 a b).1 (hU₀_open b)
      have heq : O₀ a b = ({z ∈ O₁ a b | φ₁ a b z ∈ U₀ b} ∩ O₂ a b) ∩ U₀ a := by
        ext z; simp only [O₀, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [heq]; exact (h1.inter (hA₂.2.1 a b).1).inter (hU₀_open a)
    · intro a
      refine ⟨?_, fun x hx => (hA₁.2.2.1 a).2 x hx.1⟩
      ext z; simp only [O₀, Set.mem_ofPred_eq]
      constructor
      · exact fun hz => hz.2.2.1
      · intro hz
        exact ⟨by rw [(hA₁.2.2.1 a).1]; exact hz.1, by rw [(hA₂.2.2.1 a).1]; exact hz.2.1,
          hz, by rw [(hA₁.2.2.1 a).2 z hz.1]; exact hz⟩
    · intro a b; exact (hA₁.2.2.2.1 a b).mono fun _ hz => hz.1
    · intro a b z hz
      refine ⟨hA₁.2.2.2.2.1 a b hz.1, by rw [hφ_eq a b z hz]; exact hA₂.2.2.2.2.1 a b hz.2.1,
        hz.2.2.2, by rw [hA₁.2.2.2.2.2.1 a b z hz.1]; exact hz.2.2.1⟩
    · intro a b z hz; exact hA₁.2.2.2.2.2.1 a b z hz.1
    · intro a b c z hab hbc
      have htr₁ := hA₁.2.2.2.2.2.2.1 a b c z hab.1 hbc.1
      have htr₂ := hA₂.2.2.2.2.2.2.1 a b c z hab.2.1 (by rw [← hφ_eq a b z hab]; exact hbc.2.1)
      exact ⟨⟨htr₁.1, htr₂.1, hab.2.2.1, by rw [← htr₁.2]; exact hbc.2.2.2⟩, htr₁.2⟩
    · intro a b x hx y hy ⟨s, hs, hsx, hsy⟩
      have hH₁ := hA₁.2.2.2.2.2.2.2 a b x hx.1 y hy.1 ⟨s, fun m => (hs m).1, hsx, hsy⟩
      have hH₂ := hA₂.2.2.2.2.2.2.2 a b x hx.2.1 y hy.2.1
        ⟨s, fun m => (hs m).2.1, hsx, by
          have heq : (fun m => φ₂ a b (s m)) = fun m => φ₁ a b (s m) :=
            funext fun m => (hφ_eq a b (s m) (hs m)).symm
          rw [heq]; exact hsy⟩
      exact ⟨⟨hH₁.1, hH₂.1, hx, by rw [hH₁.2]; exact hy⟩, hH₁.2⟩
  have hE2₀ : IsE2ShortLeafData h₁ E₁ R₀₀ r₀ ε₀ U₀ O₀ φ₁ H₁ Γ₁ := by
    refine ⟨hFlat₀, hε₀_pos, hε₀_lt_r₀, h2r₀_lt_R₀₀, hAtlas₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hE2₁.2.2.2.2.2.1 a).1.mono
          (Set.prod_mono (ball_subset_ball (by linarith [hr₀_le_rmin.trans (min_le_left _ _)]))
            fun _ hz => hz.1)
      · exact (hE2₁.2.2.2.2.2.1 a).2.1.mono
          (Set.prod_mono (ball_subset_ball (hr₀_le_rmin.trans (min_le_left _ _))) Subset.rfl)
      · intro z hz
        have h1 := (hE2₁.2.2.2.2.2.1 a).2.2.1 z hz.1
        exact ⟨h1.1, mem_ball_zero_iff.mpr hz.2.2, h1.2.2.1, h1.2.2.2⟩
      · intro z hz lam hlam
        have h1 := (hE2₁.2.2.2.2.2.1 a).2.2.2.1 z hz.1 lam
          (ball_subset_ball (by linarith [hr₀_le_rmin.trans (min_le_left _ _)]) hlam)
        have hcap := (hboot_fwd a z lam hz hlam 1 ⟨zero_le_one, le_refl 1⟩).1
        rw [Complex.ofReal_one, one_smul] at hcap
        exact ⟨ball_subset_ball (le_trans (min_le_right _ _) (by linarith)) hcap, h1.2⟩
      · intro p hp A
        exact (hE2₁.2.2.2.2.2.1 a).2.2.2.2.1 p
          ⟨ball_subset_ball (hr₀_le_rmin.trans (min_le_left _ _)) hp.1, hp.2⟩ A
      · intro p hp hHp
        have hp_r₁ : p.1 ∈ ball (0 : Point) r₁ :=
          ball_subset_ball (hr₀_le_rmin.trans (min_le_left _ _)) hp.1
        have h1 := (hE2₁.2.2.2.2.2.1 a).2.2.2.2.2 p ⟨hp_r₁, hp.2⟩ hHp.1
        exact ⟨mem_ball_zero_iff.mpr
          (lt_of_le_of_lt (qp4_e1AlphaFree_norm_le a p.1) (by linarith [mem_ball_zero_iff.mp hp.1])),
          h1.2⟩
    · intro a z hz; exact hE2₁.2.2.2.2.2.2.1 a z hz.1
    · intro x hx ζ hζ_lo hζ_hi
      have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_lo; norm_num at hζ_lo
      have hζinv_hi : ‖ζ⁻¹‖ < 4 / 3 := by
        rw [norm_inv]; have h1 := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) hζ_lo
        rwa [inv_inv] at h1
      have hx₁ : x ∈ ball (0 : Point) ε₁ := ball_subset_ball (hε₀_le_emin.trans (min_le_left _ _)) hx
      have hx₂ : x ∈ ball (0 : Point) ε₂ := ball_subset_ball (hε₀_le_emin.trans (min_le_right _ _)) hx
      have h1 := hE2₁.2.2.2.2.2.2.2.1 x hx₁ ζ hζ_lo hζ_hi
      have h2 := hE2₂.2.2.2.2.2.2.2.1 x hx₂ ζ hζ_lo hζ_hi
      have hF := hboot_bwd false x ζ hx (mem_ball_zero_iff.mpr hζ_hi)
      have hT := hboot_bwd true x ζ⁻¹ hx (mem_ball_zero_iff.mpr hζinv_hi)
      have hx_rmin : x ∈ ball (0 : Point) (min r₁ r₂) :=
        ball_subset_ball (le_min (hε₀_le_emin.trans ((min_le_left _ _).trans (le_of_lt hE2₁.2.2.1)))
          (hε₀_le_emin.trans ((min_le_right _ _).trans (le_of_lt hE2₂.2.2.1)))) hx
      have hH_eq_F : H₁ false (x, ζ) = H₂ false (x, ζ) :=
        hH_eq false (x, ζ) ⟨hx_rmin, by rw [mem_ball_zero_iff]; linarith⟩
      refine ⟨⟨h1.1, by rw [hH_eq_F]; exact h2.1, hF.1, by rw [← h1.2.1]; exact hT.1⟩,
        h1.2.1, fun s hs => ⟨(hF.2 s hs).1, (h1.2.2 s hs).2⟩⟩
    · exact fun a x hx ζ hζ => hboot_bwd a x ζ hx hζ
    · intro a ζ hζ
      have h1 := hE2₁.2.2.2.2.2.2.2.2.2.1 a ζ hζ
      have h2 := hE2₂.2.2.2.2.2.2.2.2.2.1 a ζ hζ
      exact ⟨h1.1, h1.2, h2.2, by rw [qp4_e1AlphaSection_zero_fst]; simpa using hr₀_pos⟩
    · intro ζ hζ_lo hζ_hi
      have h1 := hE2₁.2.2.2.2.2.2.2.2.2.2 ζ hζ_lo hζ_hi
      have h2 := hE2₂.2.2.2.2.2.2.2.2.2.2 ζ hζ_lo hζ_hi
      have hζinv_hi : ‖ζ⁻¹‖ < 4 / 3 := by
        rw [norm_inv]; have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) hζ_lo
        rwa [inv_inv] at h
      refine ⟨⟨h1.1, h2.1,
        ⟨(hE2₁.2.2.2.2.2.2.2.2.2.1 false ζ (mem_ball_zero_iff.mpr hζ_hi)).2,
         (hE2₂.2.2.2.2.2.2.2.2.2.1 false ζ (mem_ball_zero_iff.mpr hζ_hi)).2,
         by rw [qp4_e1AlphaSection_zero_fst]; simpa using hr₀_pos⟩,
        by rw [h1.2]; exact ⟨(hE2₁.2.2.2.2.2.2.2.2.2.1 true ζ⁻¹ (mem_ball_zero_iff.mpr hζinv_hi)).2,
         (hE2₂.2.2.2.2.2.2.2.2.2.1 true ζ⁻¹ (mem_ball_zero_iff.mpr hζinv_hi)).2,
         by rw [qp4_e1AlphaSection_zero_fst]; simpa using hr₀_pos⟩⟩, h1.2⟩
  have hPar1_eq : ∀ a, ∀ z ∈ U₀ a, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₀),
      e1ParallelFactor1 h₁ E₁ Γ₁ a lam z = e1ParallelFactor1 h₂ E₂ Γ₂ a lam z := by
    intro a z hz lam hlam
    unfold e1ParallelFactor1 e1ParallelLog
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hslam : (s : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₀) := by
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      have hln := mem_ball_zero_iff.mp hlam
      have : s * ‖lam‖ ≤ 1 * ‖lam‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      linarith
    have hΓs := hΓ_eq a z hz ((s : ℂ) • lam) hslam
    have hp1 : (Γ₁ a ((s : ℂ) • lam) z).1 ∈ ball (0 : Point) ρ₀ :=
      ball_subset_ball (le_trans (min_le_right _ _) (by linarith)) (hboot_fwd a z lam hz hlam s hs).1
    rw [← hΓs, (hloc_all _ hp1).2.2.2.2.1 a 0 _, (hloc_all _ hp1).2.2.2.2.1 a 1 _]
  have hLam_eq : ∀ a b, ∀ z ∈ O₀ a b, lam₁ a b z = lam₂ a b z := by
    have hFT : ∀ z ∈ O₀ false true,
        e1QuotientLineTrans h₁ E₁ φ₁ Γ₁ z = e1QuotientLineTrans h₂ E₂ φ₂ Γ₂ z := by
      intro z hz
      unfold e1QuotientLineTrans
      rw [← hφ_eq false true z hz]
      have hlam_mem : ![z 0, z 1] ∈ ball (0 : Fin 2 → ℂ) (2 * r₀) := by
        rw [mem_ball_zero_iff]
        have heq : ![z 0, z 1] = e1AlphaFree true (e1AlphaSection false z).1 := by
          ext A; fin_cases A <;> simp [e1AlphaFree, e1AlphaU, e1AlphaSection, e1AlphaMkPoint]
        rw [heq]
        exact lt_of_le_of_lt (qp4_e1AlphaFree_norm_le true _) (by linarith [hz.2.2.1.2.2])
      rw [hPar1_eq true (φ₁ false true z) hz.2.2.2 ![z 0, z 1] hlam_mem]
    intro a b z hz
    rw [hLam₁ a b z hz.1, hLam₂ a b z hz.2.1]
    cases a <;> cases b
    · simp [e1TwoChartBundleTrans]
    · simp only [e1TwoChartBundleTrans, Bool.false_eq_true, ↓reduceIte]; exact hFT z hz
    · simp only [e1TwoChartBundleTrans, Bool.true_eq_false, ↓reduceIte]
      rw [← hφ_eq true false z hz, hFT _ (hAtlas₀.2.2.2.2.1 true false hz)]
    · simp [e1TwoChartBundleTrans]
  refine ⟨R₀₀, r₀, ε₀, U₀, O₀, hρ₀_le, hr₀_le_rmin, hH_eq,
    fun a => ⟨fun _ hz => hz.1, fun _ hz => hz.2.1⟩,
    fun a b => ⟨fun _ hz => hz.1, fun _ hz => hz.2.1⟩,
    fun a b => by ext z; simp [O₀, and_assoc], hE2₀,
    fun a b z hz => ⟨hφ_eq a b z hz, hLam_eq a b z hz⟩, ?_⟩
  intro a x hx ζ hζ_43
  have hx_rmin := ball_subset_ball hr₀_le_rmin (ball_subset_ball hε₀_lt_r₀.le hx)
  have hHeq := hH_eq a (x, ζ) ⟨hx_rmin, ball_subset_ball (by norm_num) hζ_43⟩
  have hzU₀ : H₁ a (x, ζ) ∈ U₀ a := (hboot_bwd a x ζ hx hζ_43).1
  have hfree_mem : e1AlphaFree a x ∈ ball (0 : Fin 2 → ℂ) (2 * r₀) := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt (qp4_e1AlphaFree_norm_le a x)
      (by linarith [mem_ball_zero_iff.mp hx, hε₀_lt_r₀])
  unfold e1ParallelFactor6
  rw [← hHeq, hPar1_eq a (H₁ a (x, ζ)) hzU₀ (e1AlphaFree a x) hfree_mem]

theorem S_7_4_common_quotient_primitive_v4_v1
    (hRig : T_7_2_quotient_contour_rigidity)
    (hPenrose : T_e_1_penrose_inverse) :
    T_7_4_common_quotient_primitive_v4 := by
  classical
  intro Λ h₁ ρ₁ R₀₁ r₁ ε₁ E₁ U₁ O₁ φ₁ H₁ Γ₁ lam₁ aK₁ τ₁ β₁ κ₁
    h₂ ρ₂ R₀₂ r₂ ε₂ E₂ U₂ O₂ φ₂ H₂ Γ₂ lam₂ aK₂ τ₂ β₂ κ₂
    hh₁ hE₁ hR₀₁ hh₂ hE₂ hR₀₂ hE2₁ hE2₂ hLam₁ hLam₂ hτ₁ hτ₂ hObj₁ hObj₂ hPhys₁ hPhys₂ hComp
  obtain ⟨_, hh_ev, hE_ev, ε_eq, hεeq_pos, _, hEqC_on⟩ :=
    (hRig Λ h₁ ρ₁ R₀₁ r₁ ε₁ E₁ U₁ O₁ φ₁ H₁ Γ₁ lam₁ aK₁ τ₁ β₁ κ₁
      h₂ ρ₂ R₀₂ r₂ ε₂ E₂ U₂ O₂ φ₂ H₂ Γ₂ lam₂ aK₂ τ₂ β₂ κ₂
      hh₁ hE₁ hR₀₁ hh₂ hE₂ hR₀₂ hE2₁ hE2₂ hLam₁ hLam₂ hτ₁ hτ₂ hObj₁ hObj₂ hPhys₁ hPhys₂).1 hComp
  obtain ⟨R₀₀, r₀, ε₀, U₀, O₀, hR₀₀_le_min, hr₀_le_min, hH_eq, hU₀_sub, hO₀_sub,
      hO₀_def, hE2₀, hφLam_eq, hPar⟩ :=
    qp4_bg_and_quotient_coincide hE2₁ hE2₂ hLam₁ hLam₂ hh_ev hE_ev
  have hPull : ∀ b : (Fin 3 → ℂ) → ℂ, ∀ x ∈ ball (0 : Point) ε₀, ∀ ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ),
      e1QuotientPullback h₁ E₁ H₁ Γ₁ b (x, ζ) = e1QuotientPullback h₂ E₂ H₂ Γ₂ b (x, ζ) := by
    intro b x hx ζ hζ
    have hx_rmin := ball_subset_ball hr₀_le_min (ball_subset_ball hE2₀.2.2.1.le hx)
    have hHeq := hH_eq false (x, ζ) ⟨hx_rmin, ball_subset_ball (by norm_num) hζ⟩
    exact congrArg₂ (· * ·) (hPar false x hx ζ hζ) (congrArg b hHeq)
  have hContour_eq : ∀ x ∈ ball (0 : Point) ε₀, ∀ B,
      e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₂ false true) x B =
        e1CurvedContour2Chart h₂ E₂ H₂ Γ₂ (β₂ false true) x B := by
    intro x hx B
    unfold e1CurvedContour2Chart e1Spin4Contour
    congr 1
    refine circleIntegral.integral_congr (by norm_num) fun ζ hζ => ?_
    rw [mem_sphere_zero_iff_norm] at hζ
    have hζ_43 : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := by rw [mem_ball_zero_iff, hζ]; norm_num
    rw [hPull (β₂ false true) x hx ζ hζ_43]
  let ε₀' : ℝ := min ε₀ ε_eq
  have hε₀'_pos : 0 < ε₀' := lt_min hE2₀.2.1 hεeq_pos
  have hε₀'_le : ε₀' ≤ ε₀ := min_le_left _ _
  have hE2₀' : IsE2ShortLeafData h₁ E₁ R₀₀ r₀ ε₀' U₀ O₀ φ₁ H₁ Γ₁ :=
    ⟨hE2₀.1, hε₀'_pos, lt_of_le_of_lt hε₀'_le hE2₀.2.2.1, hE2₀.2.2.2.1, hE2₀.2.2.2.2.1,
      hE2₀.2.2.2.2.2.1, hE2₀.2.2.2.2.2.2.1,
      fun x hx => hE2₀.2.2.2.2.2.2.2.1 x (ball_subset_ball hε₀'_le hx),
      fun a x hx => hE2₀.2.2.2.2.2.2.2.2.1 a x (ball_subset_ball hε₀'_le hx),
      hE2₀.2.2.2.2.2.2.2.2.2.1, hE2₀.2.2.2.2.2.2.2.2.2.2⟩
  have hR₀₀_le_ρ₁ : R₀₀ ≤ ρ₁ := (hR₀₀_le_min.trans (min_le_left _ _)).trans hR₀₁
  have hPen_lin := (hPenrose Λ h₁ ρ₁ E₁ R₀₀ r₀ ε₀' U₀ O₀ φ₁ H₁ Γ₁ hh₁ hE₁ hR₀₀_le_ρ₁ hE2₀').2.2.2.1.1
  obtain ⟨δ', C_cob, hδ'_pos, _, _, hbox'_sub, hcob_zero, _⟩ :=
    (hPenrose Λ h₁ ρ₁ E₁ R₀₀ r₀ ε₀' U₀ O₀ φ₁ H₁ Γ₁ hh₁ hE₁ hR₀₀_le_ρ₁ hE2₀').2.2.2.2
  rcases hObj₁.1.1 with ⟨_, _, _, _, _, _, _, _, _, hβ₁_d, _⟩
  rcases hObj₂.1.1 with ⟨_, _, _, _, _, _, _, _, _, hβ₂_d, _⟩
  let d : (Fin 3 → ℂ) → ℂ := fun z => β₁ false true z - β₂ false true z
  have hd_diff : DifferentiableOn ℂ d (O₀ false true) :=
    ((hβ₁_d false true).mono (hO₀_sub false true).1).sub
      ((hβ₂_d false true).mono (hO₀_sub false true).2)
  have hd_zero : ∀ x ∈ ball (0 : Point) ε₀', ∀ B, e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ d x B = 0 := by
    intro x hx B
    have hlin := hPen_lin 1 (-1) (β₁ false true) (β₂ false true)
      ((hβ₁_d false true).mono (hO₀_sub false true).1)
      ((hβ₂_d false true).mono (hO₀_sub false true).2) x hx B
    have hfun : (fun z => (1 : ℂ) * β₁ false true z + (-1 : ℂ) * β₂ false true z) = d := by
      funext z; dsimp only [d]; ring
    rw [← hfun, hlin, hEqC_on x (ball_subset_ball (min_le_right _ _) hx) B,
      ← hContour_eq x (ball_subset_ball hε₀'_le hx) B]
    ring
  obtain ⟨hv_an, hv_eq_FT, _⟩ := hcob_zero d hd_diff hd_zero
  let v : Bool → (Fin 3 → ℂ) → ℂ := e1CoboundaryCochain h₁ E₁ H₁ Γ₁ d
  let R_B : ℝ := 11 / 10
  have hRB_gt : 1 < R_B := by norm_num [R_B]
  have hRB_lt : R_B < 4 / 3 := by norm_num [R_B]
  have hv_diff : ∀ a, DifferentiableOn ℂ (v a) (e1QuotientBox δ' R_B) :=
    fun a => (hv_an a).differentiableOn
  have hv_cob : ∀ z, z ∈ e1QuotientBox δ' R_B → z ∈ O₀ false true →
      φ₁ false true z ∈ e1QuotientBox δ' R_B →
      β₁ false true z - β₂ false true z =
        e1QuotientLineTrans h₁ E₁ φ₁ Γ₁ z ^ 6 * v true (φ₁ false true z) - v false z :=
    fun z hz ho hw => hv_eq_FT z ho hz hw
  -- Shrink `ε_out ≤ ε₀` so `H₁ a (x, ζ) ∈ e1QuotientBox δ' R_B` for `‖ζ‖ ≤ R'` (`1 < R' < R_B`)
  let R' : ℝ := (1 + R_B) / 2
  have hR'_gt1 : 1 < R' := by dsimp only [R']; linarith
  have hR'_ltB : R' < R_B := by dsimp only [R']; linarith
  have hεout_exists : ∃ ε_out : ℝ, 0 < ε_out ∧ ε_out ≤ ε₀ ∧
      ∀ a : Bool, ∀ x ∈ ball (0 : Point) ε_out, ∀ ζ ∈ closedBall (0 : ℂ) R',
        H₁ a (x, ζ) ∈ e1QuotientBox δ' R_B := by
    have hone : ∀ a : Bool, ∃ δ_a > 0, ∀ x ∈ ball (0 : Point) δ_a, ∀ ζ ∈ closedBall (0 : ℂ) R',
        H₁ a (x, ζ) ∈ e1QuotientBox δ' R_B := by
      intro a
      let S_a : Set (Point × ℂ) :=
        (ball (0 : Point) r₀ ×ˢ ball (0 : ℂ) 2) ∩ (H₁ a ⁻¹' e1QuotientBox δ' R_B)
      have hS_open : IsOpen S_a :=
        (hE2₀.2.2.2.2.2.1 a).2.1.continuousOn.isOpen_inter_preimage
          (isOpen_ball.prod isOpen_ball) (qp4_e1QuotientBox_open δ' R_B)
      have hS_sub : ({(0 : Point)} ×ˢ closedBall (0 : ℂ) R') ⊆ S_a := by
        rintro ⟨x, ζ⟩ ⟨hx, hζ⟩
        rw [Set.mem_singleton_iff] at hx; subst hx
        have hζ_le : ‖ζ‖ ≤ R' := mem_closedBall_zero_iff.mp hζ
        have hζ_43 : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) :=
          mem_ball_zero_iff.mpr (lt_of_le_of_lt hζ_le (lt_trans hR'_ltB hRB_lt))
        refine ⟨⟨mem_ball_self (lt_trans hE2₀.2.1 hE2₀.2.2.1),
          ball_subset_ball (by norm_num) hζ_43⟩, ?_⟩
        change H₁ a (0, ζ) ∈ e1QuotientBox δ' R_B
        rw [(hE2₀.2.2.2.2.2.2.2.2.2.1 a ζ hζ_43).1]
        exact qp4_e1QuotientBox_central hδ'_pos (by linarith)
      obtain ⟨U_x, V_z, hUx_open, _, h0Ux, hKVz, hUV⟩ :=
        generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) R') hS_open hS_sub
      obtain ⟨δ_a, hδa_pos, hball_a⟩ := Metric.isOpen_iff.mp hUx_open 0 (h0Ux (Set.mem_singleton 0))
      exact ⟨δ_a, hδa_pos, fun x hx ζ hζ => (hUV (Set.mk_mem_prod (hball_a hx) (hKVz hζ))).2⟩
    obtain ⟨δ_F, hδF_pos, hF⟩ := hone false
    obtain ⟨δ_T, hδT_pos, hT⟩ := hone true
    refine ⟨min ε₀ (min δ_F δ_T), lt_min hE2₀.2.1 (lt_min hδF_pos hδT_pos), min_le_left _ _,
      fun a x hx ζ hζ => ?_⟩
    cases a
    · exact hF x (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx) ζ hζ
    · exact hT x (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx) ζ hζ
  obtain ⟨ε_out, hεout_pos, hεout_le, hH_out_B⟩ := hεout_exists
  have hPen_par_an : ∀ a, AnalyticOnNhd ℂ
      (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1ParallelFactor6 h₁ E₁ Γ₁ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r₀) ×ˢ U₀ a) := fun a =>
    ((hPenrose Λ h₁ ρ₁ E₁ R₀₀ r₀ ε₀ U₀ O₀ φ₁ H₁ Γ₁ hh₁ hE₁ hR₀₀_le_ρ₁ hE2₀).1.1 a).2.1
  have hPen_par_nz : ∀ a, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₀), ∀ z ∈ U₀ a,
      e1ParallelFactor6 h₁ E₁ Γ₁ a lam z ≠ 0 := fun a lam hlam z hz =>
    (((hPenrose Λ h₁ ρ₁ E₁ R₀₀ r₀ ε₀ U₀ O₀ φ₁ H₁ Γ₁ hh₁ hE₁ hR₀₀_le_ρ₁ hE2₀).1.1 a).2.2.2
      lam hlam z hz).2.1
  have hPen_par_tr :=
    (hPenrose Λ h₁ ρ₁ E₁ R₀₀ r₀ ε₀ U₀ O₀ φ₁ H₁ Γ₁ hh₁ hE₁ hR₀₀_le_ρ₁ hE2₀).1.2.2.2
  refine ⟨δ', R_B, R', v, hδ'_pos, hR'_gt1, hR'_ltB, by norm_num [R', R_B], ?_, ?_, ?_⟩
  · exact fun a => ⟨fun _ hy => ⟨(hU₀_sub a).1 (hbox'_sub a hy),
      (hU₀_sub a).2 (hbox'_sub a hy)⟩, hv_diff a⟩
  · intro y hy ho₁ ho₂ hw
    have ho : y ∈ O₀ false true := by
      rw [hO₀_def]
      exact ⟨⟨ho₁, ho₂⟩, hbox'_sub false hy, hbox'_sub true hw⟩
    obtain ⟨hφ, hlam⟩ := hφLam_eq false true y ho
    refine ⟨hφ, hlam, ?_⟩
    rw [hLam₁ false true y ho₁]
    simpa only [e1TwoChartBundleTrans, Bool.false_eq_true, ↓reduceIte] using hv_cob y hy ho hw
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : Point) hεout_pos) fun x hx => ?_
  have hx_ε₀ : x ∈ ball (0 : Point) ε₀ := ball_subset_ball hεout_le hx
  have hx_r₀ : x ∈ ball (0 : Point) r₀ := ball_subset_ball (le_of_lt hE2₀.2.2.1) hx_ε₀
  have hg_diff : ∀ a, DifferentiableOn ℂ
      (fun ζ => e1ParallelFactor6 h₁ E₁ Γ₁ a (e1AlphaFree a x) (H₁ a (x, ζ)) * v a (H₁ a (x, ζ)))
      (ball (0 : ℂ) R') := by
    intro a ζ hζ
    have hζ_lt : ‖ζ‖ < R' := mem_ball_zero_iff.mp hζ
    have hHzB : H₁ a (x, ζ) ∈ e1QuotientBox δ' R_B :=
      hH_out_B a x hx ζ (mem_closedBall_zero_iff.mpr (le_of_lt hζ_lt))
    have hfree_2r : e1AlphaFree a x ∈ ball (0 : Fin 2 → ℂ) (2 * r₀) := by
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_lt (qp4_e1AlphaFree_norm_le a x)
        (by linarith [mem_ball_zero_iff.mp hx_r₀, hE2₀.2.1, hE2₀.2.2.1])
    have hH_d : DifferentiableAt ℂ (fun w : ℂ => H₁ a (x, w)) ζ :=
      ((hE2₀.2.2.2.2.2.1 a).2.1 (x, ζ) ⟨hx_r₀, ball_subset_ball
        (le_of_lt (lt_trans hR'_ltB (lt_trans hRB_lt (by norm_num : (4 / 3 : ℝ) < 2)))) hζ⟩).differentiableAt.comp
        ζ (differentiableAt_const x |>.prodMk differentiableAt_id)
    have ht_d : DifferentiableAt ℂ
        (fun w : ℂ => e1ParallelFactor6 h₁ E₁ Γ₁ a (e1AlphaFree a x) (H₁ a (x, w))) ζ :=
      DifferentiableAt.comp (g := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) =>
          e1ParallelFactor6 h₁ E₁ Γ₁ a q.1 q.2)
        (f := fun w : ℂ => (e1AlphaFree a x, H₁ a (x, w))) ζ
        ((hPen_par_an a) (e1AlphaFree a x, H₁ a (x, ζ))
          ⟨hfree_2r, hbox'_sub a hHzB⟩).differentiableAt
        (differentiableAt_const (e1AlphaFree a x) |>.prodMk hH_d)
    have hv_d : DifferentiableAt ℂ (fun w : ℂ => v a (H₁ a (x, w))) ζ :=
      DifferentiableAt.comp (g := v a) (f := fun w : ℂ => H₁ a (x, w)) ζ
        ((hv_diff a).differentiableAt ((qp4_e1QuotientBox_open δ' R_B).mem_nhds hHzB)) hH_d
    exact (ht_d.mul hv_d).differentiableWithinAt
  have hR43 : R' < 4 / 3 := lt_trans hR'_ltB hRB_lt
  refine ⟨hg_diff, ?_, ?_, ?_⟩
  · intro a ζ hζ
    exact hH_eq a (x, ζ) ⟨ball_subset_ball hr₀_le_min hx_r₀,
      mem_ball_zero_iff.mpr (lt_trans hζ (lt_trans hR43 (by norm_num : (4 / 3 : ℝ) < 2)))⟩
  · intro a ζ hζ
    exact hPar a x hx_ε₀ ζ (mem_ball_zero_iff.mpr (lt_trans hζ hR43))
  intro ζ hlo hhi
  have hζ_lo : (4 / 3 : ℝ)⁻¹ < ‖ζ‖ :=
    lt_trans (inv_strictAnti₀ (lt_trans zero_lt_one hR'_gt1) hR43) hlo
  have hζ_hi : ‖ζ‖ < 4 / 3 := lt_trans hhi hR43
  have hinv : ‖ζ⁻¹‖ < R' := by
    rw [norm_inv]
    have h := inv_strictAnti₀ (by positivity) hlo
    rwa [inv_inv] at h
  have hov := hE2₀.2.2.2.2.2.2.2.1 x hx_ε₀ ζ hζ_lo hζ_hi
  have hHzN_B : H₁ false (x, ζ) ∈ e1QuotientBox δ' R_B :=
    hH_out_B false x hx ζ (mem_closedBall_zero_iff.mpr (by linarith))
  have hHzS_B : H₁ true (x, ζ⁻¹) ∈ e1QuotientBox δ' R_B :=
    hH_out_B true x hx ζ⁻¹ (mem_closedBall_zero_iff.mpr hinv.le)
  have hcob_pt := hv_cob (H₁ false (x, ζ)) hHzN_B hov.1 (by rw [← hov.2.1]; exact hHzS_B)
  have hfree_2r : e1AlphaFree false x ∈ ball (0 : Fin 2 → ℂ) (2 * r₀) := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt (qp4_e1AlphaFree_norm_le false x)
      (by linarith [mem_ball_zero_iff.mp hx_r₀, hE2₀.2.1, hE2₀.2.2.1])
  have htN_nz : e1ParallelFactor6 h₁ E₁ Γ₁ false (e1AlphaFree false x) (H₁ false (x, ζ)) ≠ 0 :=
    hPen_par_nz false (e1AlphaFree false x) hfree_2r (H₁ false (x, ζ)) (hbox'_sub false hHzN_B)
  have hpar := hPen_par_tr x hx_ε₀ ζ hζ_lo hζ_hi
  have htN_lam : e1ParallelFactor6 h₁ E₁ Γ₁ false (e1AlphaFree false x) (H₁ false (x, ζ)) *
      e1QuotientLineTrans h₁ E₁ φ₁ Γ₁ (H₁ false (x, ζ)) ^ 6 =
      ζ ^ (-6 : ℤ) * e1ParallelFactor6 h₁ E₁ Γ₁ true (e1AlphaFree true x) (H₁ true (x, ζ⁻¹)) := by
    rw [← hpar]; field_simp [htN_nz]
  rw [← hPull (β₂ false true) x hx_ε₀ ζ (mem_ball_zero_iff.mpr hζ_hi)]
  unfold e1QuotientPullback
  dsimp only
  rw [← mul_sub, hcob_pt, mul_sub, ← mul_assoc, htN_lam, ← hov.2.1, mul_assoc]

end ProjectiveTwistorEinsteinGerms.Cards
