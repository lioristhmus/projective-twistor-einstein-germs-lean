module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_actual_chart_clock_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_sky_graph_contraction_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_time_sheaf_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_6_tube_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_4_transport_inv_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_actual_time_sheaf_leibniz_v1

import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

section ControlledInverse

open Set

private def T_h_3_controlled_graph_contraction_with_inverse_v2 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (R : ℝ) (D : Set ℂ) (Ω : Set E) (μ₀ : E) (V : Set H3ModQ)
    (f : ℂ × E × H3ModQ → ℂ) (U : Set F1PhasePt) (pt₀ : F1PhasePt),
    let A := Metric.ball (0 : ℂ) R
    let Φ := h4ContractionPhaseV1 f 1
    let Ψ := h4ContractionPhaseV1 f (-1)
    let H := fun a μ pt => h4ContractionSpeedV1 f (a, μ, h3BaseQ pt) * pt.2 0
    let B := fun a μ => h3FlattenGen (fun q => -h4ContractionSpeedV1 f (a, μ, q))
    let Q := fun a μ m P => f4NormalTransportZ (fun s => B s μ) (fun s => Φ s μ) (fun s => Ψ s μ) m P a
    let Qr := fun a μ m P =>
      f4NormalTransportZ (fun s => f1ZSmul (-1) (B (a - s) μ))
        (f4RevPhi (fun t => Φ t μ) (fun t => Ψ t μ) a)
        (f4RevPsi (fun t => Φ t μ) (fun t => Ψ t μ) a) m P a
    0 < R → Metric.closedBall 0 R ⊆ D → IsOpen D →
    IsOpen Ω → μ₀ ∈ Ω → IsOpen V →
    AnalyticOnNhd ℂ f (D ×ˢ Ω ×ˢ V) →
    (∀ a ∈ Metric.closedBall 0 R, ∀ q ∈ V, f (a, μ₀, q) = f (0, μ₀, q)) →
    IsOpen U → f1IsConic U → U ⊆ f1ConicSector → pt₀ ∈ U → h3BaseQ pt₀ ∈ V →
    ∃ (Ω' : Set E) (Big Src Tgt Rev Inv : Set F1PhasePt)
      (L K : ℂ → E → F1ZSym → F1ZSym),
      IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧
      (∀ W ∈ ({Big, Src, Tgt, Rev, Inv} : Set (Set F1PhasePt)),
        IsOpen W ∧ f1IsConic W ∧ pt₀ ∈ W) ∧
      Inv ⊆ Rev ∧ Rev ⊆ Tgt ∧ Tgt ⊆ Src ∧ Src ⊆ Big ∧ Big ⊆ U ∧
      (∀ a ∈ A, ∀ μ ∈ Ω',
        MapsTo (Φ a μ) Tgt Src ∧ MapsTo (Ψ a μ) Rev Tgt ∧ MapsTo (Φ a μ) Inv Rev) ∧
      f4IsClassicalTubeFlow A Ω' Src Inv Big H Φ Ψ ∧
      (∀ a μ pt, Ψ a μ (Φ a μ pt) = pt) ∧
      f4FamilyIsAnalytic 1 (A ×ˢ Ω') Big (fun x : ℂ × E => B x.1 x.2) ∧
      (∀ a ∈ A, ∀ μ ∈ Ω', ∀ pt ∈ Big, f1Principal 1 (B a μ) pt = H a μ pt) ∧
      (∀ a ∈ A, ∀ μ ∈ Ω',
        f1IsSheafLocalOpMap Src Big (L a μ) (Φ a μ) ∧
        f1IsSheafLocalOpMap Inv Tgt (K a μ) (Ψ a μ)) ∧
      (∀ a ∈ A, ∀ μ ∈ Ω', ∀ V' W : Set F1PhasePt, ∀ m P,
        IsOpen V' → f1IsConic V' → V' ⊆ Src → W ⊆ Big →
        MapsTo (Φ a μ) W V' → f1ZIsAnalytic m V' P → f1ZEqOn W (L a μ P) (Q a μ m P)) ∧
      (∀ a ∈ A, ∀ μ ∈ Ω', ∀ V' W : Set F1PhasePt, ∀ m P,
        IsOpen V' → f1IsConic V' → V' ⊆ Inv → W ⊆ Tgt →
        MapsTo (Ψ a μ) W V' → f1ZIsAnalytic m V' P → f1ZEqOn W (K a μ P) (Qr a μ m P)) ∧
      (∀ (A' : Set ℂ) (V' W : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
        IsOpen A' → A' ⊆ A → IsOpen V' → f1IsConic V' → V' ⊆ Src →
        IsOpen W → f1IsConic W → W ⊆ Big →
        (∀ a ∈ A', ∀ μ ∈ Ω', MapsTo (Φ a μ) W V') →
        f4FamilyIsAnalytic m Ω' V' P →
        f4FamilyIsAnalytic m (A' ×ˢ Ω') W (fun x => L x.1 x.2 (P x.2))) ∧
      (∀ a₀ ∈ A, ∃ A' : Set ℂ, IsOpen A' ∧ a₀ ∈ A' ∧ A' ⊆ A ∧
        ∀ (Ω₁ : Set E) (V' W : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
          IsOpen Ω₁ → Ω₁ ⊆ Ω' → IsOpen V' → f1IsConic V' → V' ⊆ Inv →
          IsOpen W → f1IsConic W → W ⊆ Tgt →
          (∀ a ∈ A', ∀ μ ∈ Ω₁, MapsTo (Ψ a μ) W V') →
          f4FamilyIsAnalytic m Ω' V' P →
          f4FamilyIsAnalytic m (A' ×ˢ Ω₁) W (fun x => K x.1 x.2 (P x.2))) ∧
      (∀ a ∈ A, ∀ μ ∈ Ω', ∀ V' : Set F1PhasePt, ∀ m P,
        IsOpen V' → f1IsConic V' → V' ⊆ Src → f1ZIsAnalytic m V' P →
        ∀ q ∈ Big, Φ a μ q ∈ V' → ∀ d : ℤ,
        HasDerivAt (fun τ => L τ μ P d q.1 q.2)
          (f1ZComm 1 m (B a μ) (L a μ P) d q.1 q.2) a) ∧
      (∀ a ∈ A, ∀ μ ∈ Ω', ∀ W_s W_t : Set F1PhasePt,
        IsOpen W_s → f1IsConic W_s → W_s ⊆ Rev →
        IsOpen W_t → f1IsConic W_t → W_t ⊆ Inv →
        MapsTo (Ψ a μ) W_s Inv → MapsTo (Φ a μ) W_t W_s →
        (∀ m P, f1ZIsAnalytic m Src P → f1ZEqOn W_s (K a μ (L a μ P)) P) ∧
        (∀ m P, f1ZIsAnalytic m Tgt P → f1ZEqOn W_t (L a μ (K a μ P)) P)) ∧
      (∀ Y : Set F1PhasePt, IsOpen Y → f1IsConic Y → pt₀ ∈ Y → Y ⊆ Inv →
      ∃ (Ω'' : Set E) (X_mid Y_test X_eval : Set F1PhasePt),
        IsOpen Ω'' ∧ μ₀ ∈ Ω'' ∧ Ω'' ⊆ Ω' ∧
        IsOpen X_mid ∧ f1IsConic X_mid ∧ pt₀ ∈ X_mid ∧ X_mid ⊆ Rev ∧ X_mid ⊆ Y ∧
        IsOpen Y_test ∧ f1IsConic Y_test ∧ pt₀ ∈ Y_test ∧ Y_test ⊆ Y ∧
        IsOpen X_eval ∧ f1IsConic X_eval ∧ pt₀ ∈ X_eval ∧ X_eval ⊆ X_mid ∧
        (∀ a ∈ A, ∀ μ ∈ Ω'', MapsTo (Ψ a μ) X_mid Y ∧
          MapsTo (Φ a μ) Y_test X_mid ∧ MapsTo (Ψ a μ) X_eval Y_test) ∧
        (∀ a ∈ A, ∀ μ ∈ Ω'', ∀ m P, f1ZIsAnalytic m Y P →
          f1ZEqOn X_eval (K a μ (L a μ P)) P ∧ f1ZEqOn Y_test (L a μ (K a μ P)) P) ∧
        ∀ a ∈ A, ∀ μ ∈ Ω'', ∀ m P, f1ZIsAnalytic m Y P →
          ∀ q ∈ X_eval, ∀ d : ℤ,
          HasDerivAt (fun s => K s μ P d q.1 q.2)
            (-(K a μ (f1ZComm 1 m (B a μ) P) d q.1 q.2)) a)

open Set Filter ProjectiveTwistorEinsteinGerms.DirectionalDerivatives
open scoped Topology

private lemma h4s_family_congr {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {F G : E → F1ZSym}
    (hF : f4FamilyIsAnalytic m Ω U F) (hEq : ∀ μ ∈ Ω, f1ZEqOn U (F μ) (G μ)) :
    f4FamilyIsAnalytic m Ω U G :=
  ⟨⟨hF.1.1, hF.1.2.1, hF.1.2.2.1,
    fun μ hμ d hd q hq => (hEq μ hμ d q hq).symm.trans (hF.1.2.2.2.1 μ hμ d hd q hq),
    fun r => ⟨fun p hp => ((hF.1.2.2.2.2 r).1 p hp).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω ×ˢ U, (hF.1.1.prod hF.1.2.1).mem_nhds hp,
          fun z hz => hEq z.1 hz.1 (m - r) z.2 hz.2⟩),
      fun μ hμ q hq c hc => by
        simp only [f1ZPiece]
        rw [← hEq μ hμ (m - r) (q.1, c • q.2) (hF.1.2.2.1 q hq c hc), ← hEq μ hμ (m - r) q hq]
        exact (hF.1.2.2.2.2 r).2 μ hμ q hq c hc⟩⟩,
   fun S K hS hSsub hK hKsub => by
     obtain ⟨M, A, hM, hA, hG⟩ := hF.2 S K hS hSsub hK hKsub
     exact ⟨M, A, hM, hA, fun μ hμ => ⟨(hG μ hμ).1, (hG μ hμ).2.1, fun r q hq => by
       simpa only [f1ToDrop, ← hEq μ (hSsub hμ) (m - r) q (hKsub hq)] using (hG μ hμ).2.2 r q hq⟩⟩⟩

private lemma h4s_family_pointwise {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) {μ : E} (hμ : μ ∈ Ω) : f1ZIsAnalytic m U (P μ) :=
  ⟨hP.1.2.2.2.1 μ hμ, hP.1.2.1, hP.1.2.2.1,
   fun r => ⟨fun q hq => AnalyticAt.comp (f := fun w : F1PhasePt => (μ, w))
       ((hP.1.2.2.2.2 r).1 (μ, q) ⟨hμ, hq⟩) (analyticAt_const.prod analyticAt_id),
     (hP.1.2.2.2.2 r).2 μ hμ⟩,
   fun K hK hKU => by
     obtain ⟨M, A, hM, hA, hG⟩ := hP.2 {μ} K isCompact_singleton (Set.singleton_subset_iff.mpr hμ) hK hKU
     exact ⟨M, A, hM, hA, (hG μ rfl).2.2⟩⟩

private theorem reindex_family {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {Ω : Set E} {D : Set F} {U : Set F1PhasePt}
    {g : F → E} {P : E → F1ZSym} {m : ℤ}
    (hD : IsOpen D) (hMap : MapsTo g D Ω) (hg : AnalyticOnNhd ℂ g D)
    (hP : f4FamilyIsAnalytic m Ω U P) :
    f4FamilyIsAnalytic m D U (fun x => P (g x)) := by
  refine ⟨⟨hD, hP.1.2.1, hP.1.2.2.1, fun x hx => hP.1.2.2.2.1 _ (hMap hx), ?_⟩, ?_⟩
  · intro r
    refine ⟨?_, fun x hx => (hP.1.2.2.2.2 r).2 _ (hMap hx)⟩
    intro x hx
    exact AnalyticAt.comp (f := fun y : F × F1PhasePt => (g y.1, y.2))
      ((hP.1.2.2.2.2 r).1 (g x.1, x.2) ⟨hMap hx.1, hx.2⟩)
      ((AnalyticAt.comp (f := Prod.fst) (g := g) (hg _ hx.1) analyticAt_fst).prod analyticAt_snd)
  · intro S K hS hSD hK hKU
    obtain ⟨M,A,hM,hA,hG⟩ := hP.2 (g '' S) K (hS.image_of_continuousOn (hg.continuousOn.mono hSD))
      (fun _ ⟨x,hx,hxg⟩ => hxg ▸ hMap (hSD hx)) hK hKU
    exact ⟨M,A,hM,hA,fun x hx => hG _ (mem_image_of_mem g hx)⟩

private theorem smul_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {U : Set F1PhasePt} {P : E → F1ZSym} {m : ℤ} (c : ℂ)
    (hP : f4FamilyIsAnalytic m Ω U P) :
    f4FamilyIsAnalytic m Ω U (fun x => f1ZSmul c (P x)) := by
  refine ⟨⟨hP.1.1,hP.1.2.1,hP.1.2.2.1,?_,?_⟩,?_⟩
  · intro x hx d hd q hq
    simp [f1ZSmul,hP.1.2.2.2.1 x hx d hd q hq]
  · intro r
    refine ⟨analyticOnNhd_const.mul (hP.1.2.2.2.2 r).1,?_⟩
    intro x hx q hq d hd
    have he := (hP.1.2.2.2.2 r).2 x hx q hq d hd
    simp only [f1ZPiece,f1ZSmul] at he ⊢
    rw [he]
    ring
  · intro S K hS hSD hK hKU
    obtain ⟨M,A,hM,hA,hG⟩ := hP.2 S K hS hSD hK hKU
    have hMc : 0 ≤ ‖c‖ * M := mul_nonneg (norm_nonneg _) hM
    refine ⟨‖c‖ * M,A,hMc,hA,fun x hx => ⟨hMc,hA,?_⟩⟩
    intro r q hq
    simp only [f1ToDrop,f1ZSmul,norm_mul]
    simpa only [f1ToDrop, mul_assoc] using
      (mul_le_mul_of_nonneg_left ((hG x hx).2.2 r q hq) (norm_nonneg c))

private def s6RevTimeDom (R_a : ℝ) (a0 : ℂ) : Set ℂ :=
  {s : ℂ | ∃ σ ∈ Set.Icc (0 : ℝ) 1, ‖s - (σ : ℂ) * a0‖ < (R_a - ‖a0‖) / 2}

private theorem s6RevTimeDom_props {R_a : ℝ} {a0 : ℂ} (ha0 : a0 ∈ Metric.ball (0 : ℂ) R_a) :
    let δ_a : ℝ := (R_a - ‖a0‖) / 4
    let D_s : Set ℂ := s6RevTimeDom R_a a0
    0 < δ_a ∧ f4IsStarTimeDom D_s ∧ Metric.ball a0 δ_a ⊆ Metric.ball (0 : ℂ) R_a ∧
    Metric.ball a0 δ_a ⊆ D_s ∧
    ∀ a ∈ Metric.ball a0 δ_a, ∀ s ∈ D_s, a - s ∈ Metric.ball (0 : ℂ) R_a := by
  intro δ_a D_s
  have hlt : ‖a0‖ < R_a := by simpa [Metric.mem_ball, dist_zero_right] using ha0
  have hδ : 0 < δ_a := by dsimp only [δ_a]; linarith
  have hEq : D_s = ⋃ σ : {σ : ℝ // σ ∈ Set.Icc (0 : ℝ) 1}, Metric.ball ((σ.1 : ℂ) * a0) ((R_a - ‖a0‖) / 2) := by
    ext s; simp [D_s, s6RevTimeDom, Metric.mem_ball, dist_eq_norm]
  refine ⟨hδ, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hEq]; exact isOpen_iUnion fun _ => Metric.isOpen_ball
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp; linarith⟩
  · rintro s ⟨σ, hσ, hs⟩ lam hlam
    refine ⟨lam * σ, ⟨mul_nonneg hlam.1 hσ.1, by nlinarith [hlam.1, hlam.2, hσ.1, hσ.2]⟩, ?_⟩
    have hEq1 : (lam : ℂ) * s - ((lam * σ : ℝ) : ℂ) * a0 = (lam : ℂ) * (s - (σ : ℂ) * a0) := by push_cast; ring
    rw [hEq1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlam.1]
    calc lam * ‖s - (σ : ℂ) * a0‖ ≤ 1 * ‖s - (σ : ℂ) * a0‖ := mul_le_mul_of_nonneg_right hlam.2 (norm_nonneg _)
      _ = ‖s - (σ : ℂ) * a0‖ := one_mul _
      _ < (R_a - ‖a0‖) / 2 := hs
  · intro a ha
    rw [Metric.mem_ball, dist_eq_norm] at ha ⊢
    rw [sub_zero]
    calc ‖a‖ = ‖a0 + (a - a0)‖ := by ring_nf
      _ ≤ ‖a0‖ + ‖a - a0‖ := norm_add_le _ _
      _ < ‖a0‖ + δ_a := by linarith
      _ < R_a := by dsimp only [δ_a]; linarith
  · intro a ha
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at ha
    simp only [Complex.ofReal_one, one_mul]; dsimp only [δ_a] at ha; linarith
  · rintro a ha s ⟨σ, hσ, hs⟩
    rw [Metric.mem_ball, dist_eq_norm] at ha ⊢
    rw [sub_zero]
    have hEq1 : a - s = (((1 - σ : ℝ) : ℂ) * a0 + (a - a0)) - (s - (σ : ℂ) * a0) := by push_cast; ring
    rw [hEq1]
    have h1 : ‖((1 - σ : ℝ) : ℂ) * a0‖ ≤ ‖a0‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hσ.2])]
      calc (1 - σ) * ‖a0‖ ≤ 1 * ‖a0‖ := mul_le_mul_of_nonneg_right (by linarith [hσ.1]) (norm_nonneg _)
        _ = ‖a0‖ := one_mul _
    calc ‖(((1 - σ : ℝ) : ℂ) * a0 + (a - a0)) - (s - (σ : ℂ) * a0)‖
        ≤ ‖((1 - σ : ℝ) : ℂ) * a0 + (a - a0)‖ + ‖s - (σ : ℂ) * a0‖ := norm_sub_le _ _
      _ ≤ (‖((1 - σ : ℝ) : ℂ) * a0‖ + ‖a - a0‖) + ‖s - (σ : ℂ) * a0‖ := by linarith [norm_add_le (((1 - σ : ℝ) : ℂ) * a0) (a - a0)]
      _ < (‖a0‖ + δ_a) + (R_a - ‖a0‖) / 2 := by linarith
      _ < R_a := by dsimp only [δ_a]; linarith


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem phase_inverse (f : ℂ × E × H3ModQ → ℂ) (s a : ℂ) (μ : E) (pt : F1PhasePt) :
    h4ContractionPhaseV1 f (-s) a μ (h4ContractionPhaseV1 f s a μ pt) = pt := by
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    simp [h4ContractionPhaseV1, h3BaseQ]

private def angleCLM : F1PhasePt →L[ℂ] H3ModQ :=
  ContinuousLinearMap.pi (fun i : Fin 2 =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i.succ).comp
      (ContinuousLinearMap.fst ℂ F1Coord F1Coord))

private theorem angleCLM_eq (pt : F1PhasePt) : angleCLM pt = h3BaseQ pt := by
  ext i
  fin_cases i <;> rfl

private theorem point_angle_analytic {pt : F1PhasePt} :
    AnalyticAt ℂ h3BaseQ pt := by
  have he : (fun q => angleCLM q) = h3BaseQ := funext angleCLM_eq
  rw [← he]
  exact angleCLM.analyticAt _

private theorem graph_joint_input {x : ℂ × E × F1PhasePt} :
    AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt => (y.1, y.2.1, h3BaseQ y.2.2)) x := by
  have htail : AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt => y.2.2) x :=
    AnalyticAt.comp (f := Prod.snd) (g := Prod.snd) analyticAt_snd analyticAt_snd
  have hpass : AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt => y.2.1) x :=
    AnalyticAt.comp (f := Prod.snd) (g := Prod.fst) analyticAt_fst analyticAt_snd
  exact analyticAt_fst.prod (hpass.prod
    (AnalyticAt.comp (g := h3BaseQ) point_angle_analytic htail))

private theorem angular_analytic {f : ℂ × E × H3ModQ → ℂ} {x}
    (hf : AnalyticAt ℂ f x) (i : Fin 2) : AnalyticAt ℂ (h4ContractionAngularV1 f i) x :=
  analyticAt_directional hf _

private theorem speed_analytic {f : ℂ × E × H3ModQ → ℂ} {x}
    (hf : AnalyticAt ℂ f x) : AnalyticAt ℂ (h4ContractionSpeedV1 f) x :=
  analyticAt_directional hf _

private theorem coordinate_analytic {x : ℂ × E × F1PhasePt} (i : Fin 3) :
    AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt => y.2.2.1 i) x ∧
      AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt => y.2.2.2 i) x := by
  have htail : AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt => y.2.2) x :=
    AnalyticAt.comp (f := Prod.snd) (g := Prod.snd) analyticAt_snd analyticAt_snd
  let pr : F1Coord →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) i
  exact ⟨AnalyticAt.comp (g := fun v : F1Coord => pr v) (pr.analyticAt _)
      (AnalyticAt.comp (g := Prod.fst) analyticAt_fst htail),
    AnalyticAt.comp (g := fun v : F1Coord => pr v) (pr.analyticAt _)
      (AnalyticAt.comp (g := Prod.snd) analyticAt_snd htail)⟩

private theorem phase_analytic {f : ℂ × E × H3ModQ → ℂ} {x : ℂ × E × F1PhasePt}
    (h : AnalyticAt ℂ f (x.1, x.2.1, h3BaseQ x.2.2))
    (h0 : AnalyticAt ℂ f (0, x.2.1, h3BaseQ x.2.2)) (s : ℂ) :
    AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt =>
      h4ContractionPhaseV1 f s y.1 y.2.1 y.2.2) x := by
  have hJ := graph_joint_input (x := x)
  have hJ0 : AnalyticAt ℂ (fun y : ℂ × E × F1PhasePt =>
      ((0 : ℂ), y.2.1, h3BaseQ y.2.2)) x :=
    analyticAt_const.prod (AnalyticAt.comp (g := Prod.snd) analyticAt_snd hJ)
  let J := fun y : ℂ × E × F1PhasePt => (y.1, y.2.1, h3BaseQ y.2.2)
  let J0 := fun y : ℂ × E × F1PhasePt => ((0 : ℂ), y.2.1, h3BaseQ y.2.2)
  have hf := AnalyticAt.comp (f := J) (g := f) h hJ
  have hf0 := AnalyticAt.comp (f := J0) (g := f) h0 hJ0
  have hg (i : Fin 2) := (AnalyticAt.comp (f := J) (g := h4ContractionAngularV1 f i)
      (angular_analytic h i) hJ).sub
    (AnalyticAt.comp (f := J0) (g := h4ContractionAngularV1 f i) (angular_analytic h0 i) hJ0)
  have hs : AnalyticAt ℂ (fun _ : ℂ × E × F1PhasePt => s) x := analyticAt_const
  apply AnalyticAt.prod
  · apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact (coordinate_analytic 0).1.add (hs.mul (hf.sub hf0))
    · exact (coordinate_analytic 1).1
    · exact (coordinate_analytic 2).1
  · apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact (coordinate_analytic 0).2
    · exact (coordinate_analytic 1).2.sub ((hs.mul (coordinate_analytic 0).2).mul (hg 0))
    · exact (coordinate_analytic 2).2.sub ((hs.mul (coordinate_analytic 0).2).mul (hg 1))

private theorem phase_scale (f : ℂ × E × H3ModQ → ℂ) (s a : ℂ) (μ : E)
    (pt : F1PhasePt) (c : ℂ) :
    h4ContractionPhaseV1 f s a μ (pt.1, c • pt.2) =
      ((h4ContractionPhaseV1 f s a μ pt).1, c • (h4ContractionPhaseV1 f s a μ pt).2) := by
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i <;> simp [h4ContractionPhaseV1, h3BaseQ, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem graph_axis_line {F : ℂ × E × H3ModQ → ℂ} {x : ℂ × E × H3ModQ}
    (h : AnalyticAt ℂ F x) (i : Fin 2) :
    HasDerivAt (fun t : ℂ => F (x.1, x.2.1, x.2.2 + t • Pi.single i 1))
      (h4ContractionAngularV1 F i x) 0 := by
  have hline : HasDerivAt (fun t : ℂ => (x.1, x.2.1, x.2.2 + t • Pi.single i 1))
      (0, 0, Pi.single i 1) 0 := by
    have hd := (hasDerivAt_affine_line x.2.2 (Pi.single i (1 : ℂ))).hasFDerivAt
    have he := (hasFDerivAt_const x.1 (0 : ℂ)).prodMk
      ((hasFDerivAt_const x.2.1 (0 : ℂ)).prodMk hd)
    simpa only [ContinuousLinearMap.prod_apply, zero_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using he.hasDerivAt
  exact h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

private theorem phase_fixed_core {f : ℂ × E × H3ModQ → ℂ} {a : ℂ} {μ : E}
    {V : Set H3ModQ} {pt : F1PhasePt} (s : ℂ)
    (hV : IsOpen V) (hq : h3BaseQ pt ∈ V)
    (h : AnalyticAt ℂ f (a, μ, h3BaseQ pt)) (h0 : AnalyticAt ℂ f (0, μ, h3BaseQ pt))
    (hf : ∀ q ∈ V, f (a, μ, q) = f (0, μ, q)) :
    h4ContractionPhaseV1 f s a μ pt = pt := by
  have hd (i : Fin 2) : h4ContractionAngularV1 f i (a, μ, h3BaseQ pt) =
      h4ContractionAngularV1 f i (0, μ, h3BaseQ pt) := by
    have hNear : ∀ᶠ t : ℂ in 𝓝 0, h3BaseQ pt + t • Pi.single i 1 ∈ V := by
      have hc := (hasDerivAt_affine_line (h3BaseQ pt) (Pi.single i 1)).continuousAt
      exact hc.eventually (by simpa using hV.mem_nhds hq)
    exact (graph_axis_line h i).unique
      ((graph_axis_line h0 i).congr_of_eventuallyEq (hNear.mono fun _ ht => hf _ ht))
  apply Prod.ext <;> ext i <;> fin_cases i <;> simp [h4ContractionPhaseV1,
    h4ContractionDisplacementV1, hf _ hq, hd]

private def rayShift (c : ℂ) (pt : F1PhasePt) : F1PhasePt := (pt.1, c • pt.2)

private def raySat (W : Set F1PhasePt) : Set F1PhasePt :=
  ⋃ c : {a : ℂ // a ≠ 0}, rayShift c.val ⁻¹' W

private theorem raySat_open {W : Set F1PhasePt} (hW : IsOpen W) : IsOpen (raySat W) := by
  apply isOpen_iUnion
  intro c
  have h : Continuous (rayShift c.val) :=
    continuous_fst.prodMk ((continuous_const (y := c.val)).smul continuous_snd)
  exact hW.preimage h

private theorem raySat_contains {W : Set F1PhasePt} : W ⊆ raySat W := by
  intro pt hpt
  refine mem_iUnion.mpr ⟨⟨1, one_ne_zero⟩, ?_⟩
  simpa [rayShift] using hpt

private theorem raySat_conic (W : Set F1PhasePt) : f1IsConic (raySat W) := by
  intro pt hpt b hb
  obtain ⟨c, hc⟩ := mem_iUnion.mp hpt
  refine mem_iUnion.mpr ⟨⟨c.val * b⁻¹, mul_ne_zero c.property (inv_ne_zero hb)⟩, ?_⟩
  change rayShift (c.val * b⁻¹) (pt.1, b • pt.2) ∈ W
  simpa [rayShift, smul_smul, mul_assoc, hb] using hc

private theorem raySat_sub {W U : Set F1PhasePt} (hW : W ⊆ U) (hU : f1IsConic U) :
    raySat W ⊆ U := by
  intro pt hpt
  obtain ⟨c, hc⟩ := mem_iUnion.mp hpt
  have hh := hU _ (hW hc) c.val⁻¹ (inv_ne_zero c.property)
  simpa [rayShift, smul_smul, c.property] using hh

omit [NormedSpace ℂ E] in
private theorem phase_shrink
    {D C : Set ℂ} {Ω : Set E} {U W : Set F1PhasePt} {μ₀ : E} {pt₀ : F1PhasePt}
    {F : ℂ → E → F1PhasePt → F1PhasePt}
    (hD : IsOpen D) (hC : IsCompact C) (hCD : C ⊆ D) (hΩ : IsOpen Ω) (hμ : μ₀ ∈ Ω)
    (hU : IsOpen U) (hUc : f1IsConic U) (hp : pt₀ ∈ U) (hW : IsOpen W) (hWc : f1IsConic W)
    (hCont : ContinuousOn (fun x : ℂ × E × F1PhasePt => F x.1 x.2.1 x.2.2) (D ×ˢ Ω ×ˢ U))
    (hScale : ∀ a μ pt c, F a μ (rayShift c pt) = rayShift c (F a μ pt))
    (hSeed : ∀ a ∈ C, F a μ₀ pt₀ ∈ W) :
    ∃ Ω' U', IsOpen Ω' ∧ μ₀ ∈ Ω' ∧ Ω' ⊆ Ω ∧ IsOpen U' ∧ f1IsConic U' ∧ pt₀ ∈ U' ∧ U' ⊆ U ∧
      ∀ a ∈ C, ∀ μ ∈ Ω', Set.MapsTo (F a μ) U' W := by
  let G := (D ×ˢ Ω ×ˢ U) ∩ (fun x : ℂ × E × F1PhasePt => F x.1 x.2.1 x.2.2) ⁻¹' W
  have hG : IsOpen G := hCont.isOpen_inter_preimage (hD.prod (hΩ.prod hU)) hW
  have hCG : C ×ˢ ({(μ₀, pt₀)} : Set (E × F1PhasePt)) ⊆ G := by
    rintro ⟨a, μ, pt⟩ ⟨ha, hmp⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hmp)
    exact ⟨⟨hCD ha, hμ, hp⟩, hSeed a ha⟩
  obtain ⟨Dc, N, _, hN, hDc, hN₀, hProd⟩ :=
    generalized_tube_lemma hC isCompact_singleton hG hCG
  obtain ⟨Ns, W', hNs, hW', hNs₀, hW₀, hNW⟩ := generalized_tube_lemma
    (isCompact_singleton (x := μ₀)) (isCompact_singleton (x := pt₀)) hN
    (by
      rintro ⟨a, pt⟩ ⟨ha, hpt⟩
      have ha' : a = μ₀ := Set.mem_singleton_iff.mp ha
      have hp' : pt = pt₀ := Set.mem_singleton_iff.mp hpt
      subst a
      subst pt
      exact hN₀ (Set.mem_singleton (μ₀, pt₀)))
  refine ⟨Ns ∩ Ω, raySat (W' ∩ U), hNs.inter hΩ, ⟨hNs₀ (by simp), hμ⟩, inter_subset_right,
    raySat_open (hW'.inter hU), raySat_conic _, raySat_contains ⟨hW₀ (by simp), hp⟩,
    raySat_sub inter_subset_right hUc, ?_⟩
  intro a ha μ hm pt hpt
  obtain ⟨c, hc⟩ := mem_iUnion.mp hpt
  have hpair : (μ, rayShift c.val pt) ∈ Ns ×ˢ W' :=
    ⟨hm.1, (show rayShift c.val pt ∈ W' ∩ U from hc).1⟩
  have hmapped : (a, μ, rayShift c.val pt) ∈ G :=
    hProd (show (a, μ, rayShift c.val pt) ∈ Dc ×ˢ N from ⟨hDc ha, hNW hpair⟩)
  have hout : F a μ (rayShift c.val pt) ∈ W := hmapped.2
  rw [hScale] at hout
  have hw := hWc _ hout c.val⁻¹ (inv_ne_zero c.property)
  simpa [rayShift, smul_smul, c.property] using hw

private theorem analytic_restrict
    {m : ℤ} {U W : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hW : IsOpen W) (hWc : f1IsConic W) (hWU : W ⊆ U) :
    f1ZIsAnalytic m W P :=
  ⟨fun d hd q hq => hP.1 d hd q (hWU hq), hW,hWc,
    fun r => ⟨(hP.2.2.2.1 r).1.mono hWU,fun q hq => (hP.2.2.2.1 r).2 q (hWU hq)⟩,
    fun K hK hKW => hP.2.2.2.2 K hK (hKW.trans hWU)⟩

private theorem family_phase_restrict {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Ω : Set F} {m : ℤ} {U W : Set F1PhasePt} {P : F → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) (hW : IsOpen W) (hWc : f1IsConic W) (hWU : W ⊆ U) :
    f4FamilyIsAnalytic m Ω W P :=
  ⟨⟨hP.1.1,hW,hWc,fun x hx d hd q hq => hP.1.2.2.2.1 x hx d hd q (hWU hq),
      fun r => ⟨(hP.1.2.2.2.2 r).1.mono (prod_mono Subset.rfl hWU),
        fun x hx q hq => (hP.1.2.2.2.2 r).2 x hx q (hWU hq)⟩⟩,
    fun S K hS hSO hK hKW => hP.2 S K hS hSO hK (hKW.trans hWU)⟩

private theorem s6Family_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} (hΩ : IsOpen Ω) {U : Set F1PhasePt} {P : F1ZSym}
    (hP : f1ZIsAnalytic m U P) :
    f4FamilyIsAnalytic m Ω U (fun _ => P) := by
  refine ⟨⟨hΩ, hP.2.1, hP.2.2.1, fun _ _ => hP.1,
    fun r => ⟨fun x hx => ((hP.2.2.2.1 r).1 x.2 hx.2).comp ((ContinuousLinearMap.snd ℂ E F1PhasePt).analyticAt x),
      fun _ _ => (hP.2.2.2.1 r).2⟩⟩,
    fun S K _ _ hK hKU => ?_⟩
  obtain ⟨M, A, hG⟩ := hP.2.2.2.2 K hK hKU
  exact ⟨M, A, hG.1, hG.2.1, fun _ _ => hG⟩

private theorem restrict_flow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set ℂ} {Ω : Set E} {S T Big X Y : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D Ω S T Big H Φ Ψ)
    (hX : IsOpen X) (hXc : f1IsConic X) (hXS : X ⊆ S)
    (hY : IsOpen Y) (hYc : f1IsConic Y) (hYT : Y ⊆ T)
    (hMap : ∀ a ∈ D, ∀ μ ∈ Ω, MapsTo (Φ a μ) Y X) :
    f4IsClassicalTubeFlow D Ω X Y Big H Φ Ψ := by
  rcases hFlow with ⟨hD,hΩ,_,_,_,_,hBig,hBigc,hTB,hH,hHom,hΦ,hΨ,hInv,hRight,hΦ0,hΨ0,hΦc,hΨc,hODE⟩
  exact ⟨hD,hΩ,hX,hXc,hY,hYc,hBig,hBigc,hYT.trans hTB,hH,hHom,hΦ,
    hΨ.mono (prod_mono Subset.rfl (prod_mono Subset.rfl hXS)),
    fun a ha μ hμ q hq => ⟨hMap a ha μ hμ hq,(hInv a ha μ hμ q (hYT hq)).2⟩,
    fun a ha μ hμ q hq => hRight a ha μ hμ q (hXS hq),hΦ0,
    fun μ hμ q hq => hΨ0 μ hμ q (hXS hq),hΦc,
    fun a ha μ hμ q hq => hΨc a ha μ hμ q (hXS hq),hODE⟩

private theorem congr_comm (hF1 : T_f_1_local_model_v1) {W : Set F1PhasePt}
    (hW : IsOpen W) {m n : ℤ} {P P' Q Q' : F1ZSym}
    (hP : f1ZEqOn W P P') (hQ : f1ZEqOn W Q Q') :
    f1ZEqOn W (f1ZComm m n P Q) (f1ZComm m n P' Q') := by
  rcases hF1 with ⟨_,_,_,_,_,_,_,_,_,_,_,hAlg⟩
  have h₁ := hAlg.1 W hW m n P P' Q Q' hP hQ
  have h₂ := hAlg.1 W hW n m Q Q' P P' hQ hP
  intro d q hq
  simp only [f1ZComm,f1ZSub,h₁ d q hq,h₂ d q hq]

private theorem compose_actual {X Y Z : Set F1PhasePt} {F G F₀ G₀ : F1ZSym → F1ZSym}
    {E_F E_G : (F1PhasePt → ℂ) → F1PhasePt → ℂ}
    (hF1 : T_f_1_local_model_v1)
    (hF : f1IsLocalOpMap Y Z F E_F) (hG : f1IsLocalOpMap X Y G E_G)
    {m : ℤ}
    (hF₀ : ∀ P, f1ZIsAnalytic m Y P → f1ZEqOn Z (F P) (F₀ P))
    (hG₀ : ∀ P, f1ZIsAnalytic m X P → f1ZEqOn Y (G P) (G₀ P))
    {P : F1ZSym} (hP : f1ZIsAnalytic m X P) :
    f1ZEqOn Z (F (G P)) (F₀ (G₀ P)) := by
  rcases hF1 with ⟨_,_,_,_,_,_,_,_,_,_,hAnal,_⟩
  rcases hAnal with ⟨_,_,_,_,_,_,_,_,_,hRestr,_⟩
  have hGP := (hG.2.2.2.2.1 m P hP).1
  have hEg := hG₀ P hP
  have hP₀ := hRestr Y m (G P) (G₀ P) hGP hEg
  exact fun d q hq => (hF.1 _ _ hEg d q hq).trans (hF₀ (G₀ P) hP₀ d q hq)

private theorem analytic_coefficient {A : Set ℂ} {U : Set F1PhasePt} {m : ℤ} {P : ℂ → F1ZSym}
    (hP : f4FamilyIsAnalytic m A U P) {a : ℂ} (ha : a ∈ A) {q : F1PhasePt} (hq : q ∈ U)
    (d : ℤ) : AnalyticAt ℂ (fun t : ℂ => P t d q.1 q.2) a := by
  by_cases hd : d ≤ m
  · let r : ℕ := (m-d).toNat
    have he : m - (r : ℤ) = d := by dsimp [r]; omega
    have h := (hP.1.2.2.2.2 r).1 (a,q) ⟨ha,hq⟩
    rw [he] at h
    exact AnalyticAt.comp (f := fun t : ℂ => (t,q)) h (analyticAt_id.prod analyticAt_const)
  · have h : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 a] (fun t : ℂ => P t d q.1 q.2) :=
      Filter.eventually_of_mem (hP.1.1.mem_nhds ha) fun t ht =>
        (hP.1.2.2.2.1 t ht d (lt_of_not_ge hd) q hq).symm
    exact analyticAt_const.congr h

private theorem restrict_flow_parameters {D : Set ℂ} {Ω Ω' : Set E} {S T Big : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    (hFlow : f4IsClassicalTubeFlow D Ω S T Big H Φ Ψ)
    (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    f4IsClassicalTubeFlow D Ω' S T Big H Φ Ψ := by
  rcases hFlow with ⟨hD,_,hS,hSc,hT,hTc,hB,hBc,hTB,hH,hHom,hΦ,hΨ,hLeft,hRight,hΦ0,hΨ0,hΦc,hΨc,hODE⟩
  refine ⟨hD,hΩ',hS,hSc,hT,hTc,hB,hBc,hTB,hH.mono (prod_mono Subset.rfl (prod_mono hsub Subset.rfl)),
    fun a ha μ hμ => hHom a ha μ (hsub hμ),
    hΦ.mono (prod_mono Subset.rfl (prod_mono hsub Subset.rfl)),
    hΨ.mono (prod_mono Subset.rfl (prod_mono hsub Subset.rfl)),
    fun a ha μ hμ => hLeft a ha μ (hsub hμ),fun a ha μ hμ => hRight a ha μ (hsub hμ),
    fun μ hμ => hΦ0 μ (hsub hμ),fun μ hμ => hΨ0 μ (hsub hμ),
    fun a ha μ hμ => hΦc a ha μ (hsub hμ),fun a ha μ hμ => hΨc a ha μ (hsub hμ),
    fun a ha μ hμ => hODE a ha μ (hsub hμ)⟩

set_option maxHeartbeats 900000 in
private theorem inverse_derivative_on_live_windows
    (hF1 : T_f_1_local_model_v1) (hInvQ : T_f_4_transport_inv_v1)
    (hLeibniz : T_9_7_actual_time_sheaf_leibniz_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D N : Set ℂ} {Ω : Set E} {Src Yin Big Xm Yt Xe : Set F1PhasePt}
    {H : ℂ → E → F1PhasePt → ℂ} {Φ Ψ : ℂ → E → F1PhasePt → F1PhasePt}
    {B : ℂ → E → F1ZSym} {μ : E}
    (L K : ℂ → F1ZSym → F1ZSym)
    (hFlow : f4IsClassicalTubeFlow D Ω Src Yin Big H Φ Ψ)
    (hPhase : ∀ a ∈ D, ∀ ν ∈ Ω, ∀ q ∈ Big, Φ a ν q ∈ Src → Ψ a ν (Φ a ν q) = q)
    (hB : f4FamilyIsAnalytic 1 (D ×ˢ Ω) Big (fun x : ℂ × E => B x.1 x.2))
    (hBH : ∀ a ∈ D, ∀ ν ∈ Ω, ∀ q ∈ Big, f1Principal 1 (B a ν) q = H a ν q)
    (hN : IsOpen N) (hND : N ⊆ D) (hμ : μ ∈ Ω)
    (hXmo : IsOpen Xm) (hXmc : f1IsConic Xm) (hXm : Xm ⊆ Src)
    (hYto : IsOpen Yt) (hYtc : f1IsConic Yt) (hYt : Yt ⊆ Yin)
    (hXeo : IsOpen Xe) (hXec : f1IsConic Xe) (hXe : Xe ⊆ Xm)
    (hGuard : ∀ a ∈ D, ∀ ν ∈ Ω, MapsTo (Ψ a ν) Xm Yin ∧
      MapsTo (Φ a ν) Yt Xm ∧ MapsTo (Ψ a ν) Xe Yt)
    (hLocalL : ∀ a ∈ N, f1IsLocalOpMap Xm Yt (L a) (fun f q => f (Φ a μ q)))
    (hLocalK : ∀ a ∈ N, f1IsLocalOpMap Yin Xm (K a) (fun f q => f (Ψ a μ q)))
    (hLocalK' : ∀ a ∈ N, f1IsLocalOpMap Yt Xe (K a) (fun f q => f (Ψ a μ q)))
    (hLRaw : ∀ a ∈ N, ∀ m P, f1ZIsAnalytic m Xm P → f1ZEqOn Yt (L a P)
      (f4NormalTransportZ (fun s => B s μ) (fun s => Φ s μ) (fun s => Ψ s μ) m P a))
    (hKRaw : ∀ a ∈ N, ∀ m P, f1ZIsAnalytic m Yin P → f1ZEqOn Xm (K a P)
      (f4NormalTransportZ (fun s => f1ZSmul (-1) (B (a-s) μ))
        (f4RevPhi (fun s => Φ s μ) (fun s => Ψ s μ) a)
        (f4RevPsi (fun s => Φ s μ) (fun s => Ψ s μ) a) m P a))
    (hKRaw' : ∀ a ∈ N, ∀ m P, f1ZIsAnalytic m Yt P → f1ZEqOn Xe (K a P)
      (f4NormalTransportZ (fun s => f1ZSmul (-1) (B (a-s) μ))
        (f4RevPhi (fun s => Φ s μ) (fun s => Ψ s μ) a)
        (f4RevPsi (fun s => Φ s μ) (fun s => Ψ s μ) a) m P a))
    (hFixed : ∀ a ∈ N, ∀ m P, f1ZIsAnalytic m Xm P → ∀ q ∈ Yt, ∀ d : ℤ,
      HasDerivAt (fun s => L s P d q.1 q.2) (f1ZComm 1 m (B a μ) (L a P) d q.1 q.2) a)
    (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m Yin P)
    (hRF : f4FamilyIsAnalytic m N Xm (fun a => K a P)) :
    ∀ a ∈ N, ∀ q ∈ Xe, ∀ d : ℤ,
      HasDerivAt (fun s => K s P d q.1 q.2) (-(K a (f1ZComm 1 m (B a μ) P) d q.1 q.2)) a := by
  let Q := fun a n P => f4NormalTransportZ (fun s => B s μ) (fun s => Φ s μ) (fun s => Ψ s μ) n P a
  let Qr := fun a n P =>
    f4NormalTransportZ (fun s => f1ZSmul (-1) (B (a-s) μ))
      (f4RevPhi (fun s => Φ s μ) (fun s => Ψ s μ) a)
      (f4RevPsi (fun s => Φ s μ) (fun s => Ψ s μ) a) n P a
  have ⟨_,_,hSo,hSc,_,_,_,_,hYB,_,_,_,_,_,_,_,_,_,_,_⟩ := hFlow
  have hFlowEmpty := restrict_flow hFlow hSo hSc Subset.rfl isOpen_empty
    (fun _ h => h.elim) (empty_subset _) (fun _ _ _ _ _ h => h.elim)
  have hFlowLoc := restrict_flow hFlow hXmo hXmc hXm hYto hYtc hYt
    (fun a ha ν hν => (hGuard a ha ν hν).2.1)
  have hEqR := (hInvQ.1 E D Ω Src Yin Big H Φ Ψ B hFlow hB hBH).2.2
  have hEqL := (hInvQ.1 E D Ω Xm Yt Big H Φ Ψ B hFlowLoc hB hBH).2.1
  have hRptLeft (a : ℂ) (ha : a ∈ N) (n : ℤ) (R : F1ZSym) (hR : f1ZIsAnalytic n Xm R) :
      f1ZEqOn Xe (K a (L a R)) R := by
    have hComp := compose_actual hF1 (hLocalK' a ha) (hLocalL a ha)
      (F₀ := Qr a n) (G₀ := Q a n) (hKRaw' a ha n) (hLRaw a ha n) hR
    exact fun d q hq => (hComp d q hq).trans
      (hEqL n a μ Xe R (hND ha) hμ hXeo hXec hXe (hGuard a (hND ha) μ hμ).2.2 hR d q hq)
  have hRptRight (a : ℂ) (ha : a ∈ N) : f1ZEqOn Yt (L a (K a P)) P := by
    have hComp := compose_actual hF1 (hLocalL a ha) (hLocalK a ha)
      (F₀ := Q a m) (G₀ := Qr a m) (hLRaw a ha m) (hKRaw a ha m) hP
    exact fun d q hq => (hComp d q hq).trans
      (hEqR m a μ Xm Yt P (hND ha) hμ hXmo hXmc hXm hYto hYtc hYt
        (hGuard a (hND ha) μ hμ).1 (hGuard a (hND ha) μ hμ).2.1 hP d q hq)
  let R := fun a => K a P
  let Rp := fun a d y p => deriv (fun τ => R τ d y p) a
  have hJR := hLeibniz E D Ω Src Big H Φ Ψ B hFlowEmpty hPhase hB hBH μ hμ N Xm Yt
    L hN hND hXmo hXmc hXm hYto hYtc (hYt.trans hYB) (fun a ha => (hGuard a (hND ha) μ hμ).2.1)
    hLocalL hLRaw hFixed m R hRF
  obtain ⟨_,hRp,hJder⟩ := hJR
  intro a ha q hq d
  let C := f1ZComm 1 m (B a μ) P
  have hSum : f1ZEqOn Yt (L a (Rp a)) (f1ZSmul (-1) C) := by
    intro e z hz
    have hc := hJder a ha z hz e
    have hEq : (fun s => L s (R s) e z.1 z.2) =ᶠ[𝓝 a] fun _ => P e z.1 z.2 :=
      Filter.eventually_of_mem (hN.mem_nhds ha) fun s hs => hRptRight s hs e z hz
    have hzero := hc.unique ((hasDerivAt_const a (P e z.1 z.2)).congr_of_eventuallyEq hEq)
    have hComm := congr_comm hF1 hYto (m := 1) (n := m) (P := B a μ) (P' := B a μ)
      (fun _ _ _ => rfl) (hRptRight a ha) e z hz
    change f1ZComm 1 m (B a μ) (L a (R a)) e z.1 z.2 + L a (Rp a) e z.1 z.2 = 0 at hzero
    rw [hComm] at hzero
    change L a (Rp a) e z.1 z.2 = (-1 : ℂ) * C e z.1 z.2
    linear_combination hzero
  have hC := (hLocalK' a ha).1 _ _ hSum
  have hr := hRptLeft a ha m (Rp a) (h4s_family_pointwise hRp ha)
  have hKp : Rp a d q.1 q.2 = -(K a C d q.1 q.2) := by
    rw [← hr d q hq, hC d q hq, (hLocalK' a ha).2.2.2.1 (-1) C d q hq]
    simp only [f1ZSmul,neg_one_mul]
  have hc := (analytic_coefficient hRF ha (hXe hq) d).differentiableAt.hasDerivAt
  change HasDerivAt (fun s => K s P d q.1 q.2) (Rp a d q.1 q.2) a at hc
  rwa [hKp] at hc

set_option maxHeartbeats 1300000 in
private theorem controlled_graph_contraction_with_inverse_v2
    (hGraph : T_h_4c2c_sky_graph_contraction_transport_v1)
    (hTime : T_9_7_actual_time_sheaf_transport_v1)
    (hF6 : T_f_6_tube_transport_v1)
    (hF1 : T_f_1_local_model_v1)
    (hInvQ : T_f_4_transport_inv_v1) (hLeibniz : T_9_7_actual_time_sheaf_leibniz_v1) :
    T_h_3_controlled_graph_contraction_with_inverse_v2 := by
  intro E _ _ _ R D Ω μ₀ V f U pt₀ A Φ Ψ H B Q Qr hR hCD hD hΩ hμ₀ hV hf hStation hU hUc hSector hpt hq
  classical
  let U₀ := U ∩ h3BaseQ ⁻¹' V
  have hU₀ : IsOpen U₀ := hU.inter
    (hV.preimage (continuous_iff_continuousAt.mpr fun _ => point_angle_analytic.continuousAt))
  have hU₀c : f1IsConic U₀ := fun x hx c hc => ⟨hUc x hx.1 c hc,hx.2⟩
  obtain ⟨Ω',Big,Src,Tgt,Rev,Inv,hΩ'o,hμ',hΩ',hOpen,hIR,hRT,hTS,hSB,hBU,hGuard,
    hFlow,hB,hBH,hSkew,_hRawA,hRawLeft,hRawRight⟩ :=
    hGraph E R D Ω μ₀ V f U₀ pt₀ hR hCD hD hΩ hμ₀ hV hf hStation hU₀ hU₀c (inter_subset_left.trans hSector) ⟨hpt,hq⟩ hq
  have hFlow' : f4IsClassicalTubeFlow A Ω' Src Tgt Big H Φ Ψ := hFlow
  rcases hFlow' with ⟨hTO,hPO,hSO,hSC,hUO,hUC,hBO,hBC,hUB,hH,hHom,hΦ,hΨ,hLeft,hRight,
    hΦ0,hΨ0,hΦc,hΨc,hODE⟩
  obtain ⟨hRO,hRC,_⟩ := hOpen Rev (by simp)
  obtain ⟨hIO,hIC,_⟩ := hOpen Inv (by simp)
  have hRS := hRT.trans hTS
  have hIT := hIR.trans hRT
  have hFlowEmpty : f4IsClassicalTubeFlow A Ω' Src ∅ Big H Φ Ψ :=
    ⟨hTO,hPO,hSO,hSC,isOpen_empty,fun _ h => h.elim,hBO,hBC,empty_subset _,
      hH,hHom,hΦ,hΨ,fun _ _ _ _ _ h => h.elim,hRight,hΦ0,hΨ0,hΦc,hΨc,hODE⟩
  have hFlowRI : f4IsClassicalTubeFlow A Ω' Rev Inv Big H Φ Ψ :=
    ⟨hTO,hPO,hRO,hRC,hIO,hIC,hBO,hBC,hIT.trans hUB,hH,hHom,hΦ,
      hΨ.mono (prod_mono Subset.rfl (prod_mono Subset.rfl hRS)),
      fun a ha μ hm pt hp => ⟨(hGuard a ha μ hm).2 hp,(hLeft a ha μ hm pt (hIT hp)).2⟩,
      fun a ha μ hm pt hp => hRight a ha μ hm pt (hRS hp),
      hΦ0,fun μ hm pt hp => hΨ0 μ hm pt (hRS hp),hΦc,
      fun a ha μ hm pt hp => hΨc a ha μ hm pt (hRS hp),hODE⟩
  have hInvGlobal (a : ℂ) (μ : E) (q : F1PhasePt) : Ψ a μ (Φ a μ q) = q :=
    phase_inverse f 1 a μ q
  obtain ⟨L,hL,hLQ,hLFam,hLODE⟩ := hTime E A Ω' Src Big H Φ Ψ B hFlowEmpty
    (fun a _ μ _ pt _ _ => hInvGlobal a μ pt) hB hBH hSkew
  have hAlg := hF1
  rcases hAlg with ⟨_,_,_,_,_,_,_,_,_,_,hAna,_hAlg⟩
  rcases _hAlg with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hAdj⟩
  rcases hAna with ⟨_,_,_,_,_,_,_,_,_,hAnalyticCongr,_⟩
  have hRevExist : ∀ a₀ ∈ A, ∃ (N : Set ℂ) (K₀ : (ℂ × E) → F1ZSym → F1ZSym),
      IsOpen N ∧ a₀ ∈ N ∧ N ⊆ A ∧
      (∀ a ∈ N, ∀ μ ∈ Ω', f1IsSheafLocalOpMap Inv Tgt (K₀ (a, μ)) (Ψ a μ)) ∧
      (∀ a ∈ N, ∀ μ ∈ Ω', ∀ V' W : Set F1PhasePt, ∀ m P,
        IsOpen V' → f1IsConic V' → V' ⊆ Inv → W ⊆ Tgt →
        MapsTo (Ψ a μ) W V' → f1ZIsAnalytic m V' P →
        f1ZEqOn W (K₀ (a, μ) P) (Qr a μ m P)) ∧
      (∀ (Ω₁ : Set E) (V' W : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
        IsOpen Ω₁ → Ω₁ ⊆ Ω' → IsOpen V' → f1IsConic V' → V' ⊆ Inv →
        IsOpen W → f1IsConic W → W ⊆ Tgt →
        (∀ a ∈ N, ∀ μ ∈ Ω₁, MapsTo (Ψ a μ) W V') →
        f4FamilyIsAnalytic m Ω' V' P →
        f4FamilyIsAnalytic m (N ×ˢ Ω₁) W (fun x => K₀ x (P x.2))) := by
    intro a₀ ha₀
    let δ := (R - ‖a₀‖) / 4
    let N := Metric.ball a₀ δ
    let Ds := s6RevTimeDom R a₀
    obtain ⟨hδ, hDs, hNA, hNT, hSub⟩ := s6RevTimeDom_props ha₀
    let Hr := fun s (x : ℂ × E) q => -H (x.1 - s) x.2 q
    let Φr := fun s (x : ℂ × E) => f4RevPhi (fun u => Φ u x.2) (fun u => Ψ u x.2) x.1 s
    let Ψr := fun s (x : ℂ × E) => f4RevPsi (fun u => Φ u x.2) (fun u => Ψ u x.2) x.1 s
    let Br := fun s (x : ℂ × E) => f1ZSmul (-1) (B (x.1 - s) x.2)
    have hFr : f4IsClassicalTubeFlow Ds (N ×ˢ Ω') Inv ∅ Tgt Hr Φr Ψr ∧
      (∀ s ∈ Ds, ∀ x ∈ N ×ˢ Ω', ∀ q ∈ Tgt, Φr s x q ∈ Inv → Ψr s x (Φr s x q) = q) :=
      hF6.2.2.2.2.1 E R Ω' Big Src Rev Tgt Inv Inv H Φ Ψ a₀ hFlow hFlowRI
        (fun a ha μ hm _ hz => (hGuard a ha μ hm).1 hz) hIO hIC hIT
        (fun a ha μ hm _ hz => (hGuard a ha μ hm).2 hz) ha₀
    let g := fun y : ℂ × (ℂ × E) => (y.2.1 - y.1, y.2.2)
    have hg : AnalyticOnNhd ℂ g (Ds ×ˢ (N ×ˢ Ω')) := fun x _ =>
      ((analyticAt_fst.comp analyticAt_snd).sub analyticAt_fst).prod
        (analyticAt_snd.comp analyticAt_snd)
    have hMapg : MapsTo g (Ds ×ˢ (N ×ˢ Ω')) (A ×ˢ Ω') := fun _ hx =>
      ⟨hSub _ hx.2.1 _ hx.1,hx.2.2⟩
    have hBT : f4FamilyIsAnalytic 1 (A ×ˢ Ω') Tgt (fun x : ℂ × E => B x.1 x.2) :=
      family_phase_restrict (P := fun x : ℂ × E => B x.1 x.2) hB hUO hUC hUB
    have hBg : f4FamilyIsAnalytic 1 (Ds ×ˢ (N ×ˢ Ω')) Tgt
        (fun y : ℂ × (ℂ × E) => B (g y).1 (g y).2) :=
      reindex_family (g := g) (P := fun x : ℂ × E => B x.1 x.2)
        (hDs.1.prod (Metric.isOpen_ball.prod hΩ'o)) hMapg hg hBT
    have hBr : f4FamilyIsAnalytic 1 (Ds ×ˢ (N ×ˢ Ω')) Tgt (fun y : ℂ × (ℂ × E) => Br y.1 y.2) :=
      smul_family (-1) hBg
    have hBH' : ∀ s ∈ Ds, ∀ x ∈ N ×ˢ Ω', ∀ q ∈ Tgt, f1Principal 1 (Br s x) q = Hr s x q := by
      intro s hs x hx q hq
      simp only [Br,Hr,f1Principal,f1ZSmul,neg_one_mul]
      exact congrArg Neg.neg (hBH (x.1-s) (hSub _ hx.1 _ hs) _ hx.2 q (hUB hq))
    have hSkew' : ∀ s ∈ Ds, ∀ x ∈ N ×ˢ Ω',
        f1ZEqOn Tgt (f1ZAdjoint 1 (Br s x)) (f1ZSmul (-1) (Br s x)) := by
      intro s hs x hx d q hq
      have hP := h4s_family_pointwise hB (show (x.1 - s, x.2) ∈ A ×ˢ Ω' from ⟨hSub _ hx.1 _ hs,hx.2⟩)
      have hEq := hAdj 1 Big hBO hBC (-1) (B (x.1 - s) x.2) (fun r => (hP.2.2.2.1 r).1)
      unfold Br
      rw [hEq d q (hUB hq)]
      unfold f1ZSmul
      rw [hSkew (x.1 - s) (hSub _ hx.1 _ hs) x.2 hx.2 d q (hUB hq)]
      rfl
    obtain ⟨J,hJ,hJQ,hJFam,_hJODE⟩ :=
      hTime (ℂ × E) Ds (N ×ˢ Ω') Inv Tgt Hr Φr Ψr Br hFr.1 hFr.2 hBr hBH' hSkew'
    have hAt (a : ℂ) {μ : E} (hμ : μ ∈ Ω') {z : F1PhasePt} (hz : z ∈ Tgt) :
        Φr a (a, μ) z = Ψ a μ z := by
      change Ψ a μ (Φ (a-a) μ z) = Ψ a μ z
      rw [sub_self, hΦ0 μ hμ z (hUB hz)]
    let K₀ := fun x : ℂ × E => J x.1 x
    have hRep : ∀ a ∈ N, ∀ μ ∈ Ω', ∀ V' W : Set F1PhasePt, ∀ m P,
        IsOpen V' → f1IsConic V' → V' ⊆ Inv → W ⊆ Tgt →
        MapsTo (Ψ a μ) W V' → f1ZIsAnalytic m V' P →
        f1ZEqOn W (K₀ (a, μ) P) (Qr a μ m P) := by
      intro a ha μ hμ V' W m P hOV hCV hVI hWT hMap hP
      exact hJQ a (hNT ha) (a, μ) ⟨ha,hμ⟩ V' W m P hOV hCV hVI hWT
        (fun q hq => (hAt a hμ (hWT hq)).symm ▸ hMap hq) hP
    refine ⟨N,K₀,Metric.isOpen_ball,Metric.mem_ball_self hδ,hNA,?_,hRep,?_⟩
    · intro a ha μ hμ V' W hOV hCV hVI hOW hCW hWT hMap
      have hM : MapsTo (Φr a (a, μ)) W V' := fun q hq =>
        (hAt a hμ (hWT hq)).symm ▸ hMap hq
      have hOp := hJ a (hNT ha) (a,μ) ⟨ha,hμ⟩ V' W hOV hCV hVI hOW hCW hWT hM
      -- The pullback agrees on W; all other clauses use the same operator.
      refine ⟨hOp.1,hOp.2.1,hOp.2.2.1,hOp.2.2.2.1,?_,hOp.2.2.2.2.2.1,hOp.2.2.2.2.2.2⟩
      intro m P hP
      obtain ⟨han,hpr⟩ := hOp.2.2.2.2.1 m P hP
      exact ⟨han,fun q hq => by simpa only [hAt a hμ (hWT hq)] using hpr q hq⟩
    · intro Ω₁ V' W m P hΩ₁ hΩ₁' hOV hCV hVI hOW hCW hWT hMap hP
      have hP' : f4FamilyIsAnalytic m (N ×ˢ Ω') V' (fun x : ℂ × E => P x.2) :=
        reindex_family (Metric.isOpen_ball.prod hΩ'o) (fun _ (hx : _ ∈ N ×ˢ Ω') => hx.2)
          (fun _ _ => analyticAt_snd) hP
      exact hJFam (ℂ × E) (N ×ˢ Ω₁) Prod.fst id V' W m (fun x => P x.2)
        (Metric.isOpen_ball.prod hΩ₁) (fun _ _ => analyticAt_fst) analyticOnNhd_id
        (fun x hx => ⟨hNT hx.1,hx.1,hΩ₁' hx.2⟩) hOV hCV hVI hOW hCW hWT
        (fun x hx q hq => (hAt x.1 (hΩ₁' hx.2) (hWT hq)).symm ▸ hMap x.1 hx.1 x.2 hx.2 hq) hP'
  have hKExists : ∀ a ∈ A, ∃ K₁ : E → F1ZSym → F1ZSym,
      (∀ μ ∈ Ω', f1IsSheafLocalOpMap Inv Tgt (K₁ μ) (Ψ a μ)) ∧
      (∀ μ ∈ Ω', ∀ V' W : Set F1PhasePt, ∀ m P,
        IsOpen V' → f1IsConic V' → V' ⊆ Inv → W ⊆ Tgt →
        MapsTo (Ψ a μ) W V' → f1ZIsAnalytic m V' P → f1ZEqOn W (K₁ μ P) (Qr a μ m P)) := by
    intro a ha
    obtain ⟨N,K₀,_,haN,_,hp,hq,_⟩ := hRevExist a ha
    exact ⟨fun μ => K₀ (a, μ),hp a haN,hq a haN⟩
  let K := fun a μ => if ha : a ∈ A then Classical.choose (hKExists a ha) μ else fun _ => f1ZZero
  have hK a (ha : a ∈ A) :
      (∀ μ ∈ Ω', f1IsSheafLocalOpMap Inv Tgt (K a μ) (Ψ a μ)) ∧
      (∀ μ ∈ Ω', ∀ V' W : Set F1PhasePt, ∀ m P,
        IsOpen V' → f1IsConic V' → V' ⊆ Inv → W ⊆ Tgt →
        MapsTo (Ψ a μ) W V' → f1ZIsAnalytic m V' P → f1ZEqOn W (K a μ P) (Qr a μ m P)) := by
    simpa only [K, ha, dite_true] using Classical.choose_spec (hKExists a ha)
  have hJointK : ∀ a₀ ∈ A, ∃ A' : Set ℂ, IsOpen A' ∧ a₀ ∈ A' ∧ A' ⊆ A ∧
        ∀ (Ω₁ : Set E) (V' W : Set F1PhasePt) (m : ℤ) (P : E → F1ZSym),
          IsOpen Ω₁ → Ω₁ ⊆ Ω' → IsOpen V' → f1IsConic V' → V' ⊆ Inv →
          IsOpen W → f1IsConic W → W ⊆ Tgt →
          (∀ a ∈ A', ∀ μ ∈ Ω₁, MapsTo (Ψ a μ) W V') →
          f4FamilyIsAnalytic m Ω' V' P →
          f4FamilyIsAnalytic m (A' ×ˢ Ω₁) W (fun x => K x.1 x.2 (P x.2)) := by
    intro a ha
    obtain ⟨N,K₀,hNO,haN,hNA,_,hK₀Q,hK₀Fam⟩ := hRevExist a ha
    refine ⟨N,hNO,haN,hNA,?_⟩
    intro Ω₁ V' W m P hΩ₁ hΩ₁' hOV hCV hVI hOW hCW hWT hM hP
    refine h4s_family_congr (hK₀Fam Ω₁ V' W m P hΩ₁ hΩ₁' hOV hCV hVI hOW hCW hWT hM hP) ?_
    intro x hx d q hq
    have hp := h4s_family_pointwise hP (hΩ₁' hx.2)
    have hm := hM x.1 hx.1 x.2 hx.2
    exact (hK₀Q x.1 hx.1 x.2 (hΩ₁' hx.2) V' W m (P x.2) hOV hCV hVI hWT hm hp d q hq).trans
      (((hK x.1 (hNA hx.1)).2 x.2 (hΩ₁' hx.2) V' W m (P x.2) hOV hCV hVI hWT hm hp d q hq).symm)
  refine ⟨Ω',Big,Src,Tgt,Rev,Inv,L,K,hΩ'o,hμ',hΩ',hOpen,hIR,hRT,hTS,hSB,hBU.trans inter_subset_left,?_,
    ?_,hInvGlobal,hB,hBH,?_,hLQ,fun a ha => (hK a ha).2,?_,?_,hLODE,?_,?_⟩
  · exact fun a ha μ hμ =>
      ⟨fun q hq => (hLeft a ha μ hμ q hq).1,(hGuard a ha μ hμ).1,(hGuard a ha μ hμ).2⟩
  · exact ⟨hTO,hPO,hSO,hSC,hIO,hIC,hBO,hBC,hIT.trans hUB,hH,hHom,hΦ,hΨ,
       fun a ha μ hm pt hp => hLeft a ha μ hm pt (hIT hp),hRight,hΦ0,hΨ0,hΦc,hΨc,hODE⟩
  · exact fun a ha μ hμ => ⟨hL a ha μ hμ,(hK a ha).1 μ hμ⟩
  · intro N V' W m P hNO hNA hOV hCV hVS hOW hCW hWB hM hP
    exact hLFam (ℂ × E) (N ×ˢ Ω') Prod.fst Prod.snd V' W m P (hNO.prod hΩ'o)
      (fun _ _ => analyticAt_fst) (fun _ _ => analyticAt_snd)
      (fun x hx => ⟨hNA hx.1,hx.2⟩) hOV hCV hVS hOW hCW hWB
      (fun x hx => hM x.1 hx.1 x.2 hx.2) hP
  · exact hJointK
  · intro a ha μ hμ Ws Wt hWS hWSc hWsR hWT hWTc hWtI hMS hMT
    have hWsT := hWsR.trans hRT
    have hWsS := hWsR.trans hRS
    have hWtB := hWtI.trans (hIT.trans hUB)
    have hFwd : MapsTo (Φ a μ) Tgt Src := fun q hq => (hLeft a ha μ hμ q hq).1
    have hL₀ := hL a ha μ hμ Src Tgt hSO hSC Subset.rfl hUO hUC hUB hFwd
    have hK₀ := (hK a ha).1 μ hμ Inv Ws hIO hIC Subset.rfl hWS hWSc hWsT hMS
    have hL₁ := hL a ha μ hμ Ws Wt hWS hWSc hWsS hWT hWTc hWtB hMT
    constructor
    · intro m P hP
      have hPL := analytic_restrict (hL₀.2.2.2.2.1 m P hP).1 hIO hIC hIT
      have hLRep := hLQ a ha μ hμ Src Inv m P hSO hSC Subset.rfl (hIT.trans hUB)
        (fun q hq => hFwd (hIT hq)) hP
      have hPQ := hAnalyticCongr Inv m (L a μ P) (Q a μ m P) hPL hLRep
      have hKRep := (hK a ha).2 μ hμ Inv Ws m (Q a μ m P) hIO hIC Subset.rfl hWsT hMS hPQ
      have hC := hK₀.1 (L a μ P) (Q a μ m P) hLRep
      exact fun d q hq => (hC d q hq).trans
        ((hKRep d q hq).trans (hRawLeft a ha μ hμ m P hP d q (hWsR hq)))
    · intro m P hP
      have hPi := analytic_restrict hP hIO hIC hIT
      have hKP := (hK₀.2.2.2.2.1 m P hPi).1
      have hKRep := (hK a ha).2 μ hμ Inv Ws m P hIO hIC Subset.rfl hWsT hMS hPi
      have hPQ := hAnalyticCongr Ws m (K a μ P) (Qr a μ m P) hKP hKRep
      have hLRep := hLQ a ha μ hμ Ws Wt m (Qr a μ m P) hWS hWSc hWsS hWtB hMT hPQ
      have hC := hL₁.1 (K a μ P) (Qr a μ m P) hKRep
      exact fun d q hq => (hC d q hq).trans
        ((hLRep d q hq).trans (hRawRight a ha μ hμ m P hP d q (hWtI hq)))

  · intro Y hYo hYc hpY hYI
    let C := Metric.closedBall (0 : ℂ) R
    have hAC : A ⊆ C := Metric.ball_subset_closedBall
    have h0D : (0 : ℂ) ∈ D := hCD (hAC (Metric.mem_ball_self hR))
    have hSeed (e a : ℂ) (ha : a ∈ C) : h4ContractionPhaseV1 f e a μ₀ pt₀ = pt₀ :=
      phase_fixed_core e hV hq (hf _ ⟨hCD ha,hμ₀,hq⟩) (hf _ ⟨h0D,hμ₀,hq⟩) (hStation a ha)
    have hShrink (e : ℂ) {W : Set F1PhasePt} (hWo : IsOpen W) (hWc : f1IsConic W)
        (hpW : pt₀ ∈ W) (hWB : W ⊆ Big) :
        ∃ Ω'' W', IsOpen Ω'' ∧ μ₀ ∈ Ω'' ∧ Ω'' ⊆ Ω' ∧ IsOpen W' ∧ f1IsConic W' ∧ pt₀ ∈ W' ∧
          W' ⊆ W ∧ ∀ a ∈ C, ∀ μ ∈ Ω'', MapsTo (h4ContractionPhaseV1 f e a μ) W' W := by
      have hCont : ContinuousOn (fun x : ℂ × E × F1PhasePt =>
          h4ContractionPhaseV1 f e x.1 x.2.1 x.2.2) (D ×ˢ Ω' ×ˢ W) := by
        apply AnalyticOnNhd.continuousOn (𝕜 := ℂ)
        intro x hx
        have hv : h3BaseQ x.2.2 ∈ V := (hBU (hWB hx.2.2)).2
        exact phase_analytic (hf _ ⟨hx.1,hΩ' hx.2.1,hv⟩) (hf _ ⟨h0D,hΩ' hx.2.1,hv⟩) e
      exact phase_shrink hD (isCompact_closedBall _ _) hCD hΩ'o hμ' hWo hWc hpW hWo hWc
        hCont (phase_scale f e) (fun a ha => (hSeed e a ha).symm ▸ hpW)
    obtain ⟨Ωs,Ws,hΩso,hμs,hΩs,hWso,hWsc,hpWs,hWsY,hMS⟩ :=
      hShrink (-1) hYo hYc hpY (hYI.trans (hIT.trans hUB))
    obtain ⟨Ωt,Wt,hΩto,hμt,_,hWto,hWtc,hpWt,hWtWs,hMT⟩ :=
      hShrink 1 hWso hWsc hpWs (hWsY.trans (hYI.trans (hIT.trans hUB)))
    obtain ⟨Ωe,We,hΩeo,hμe,_,hWeo,hWec,hpWe,hWeWt,hME⟩ :=
      hShrink (-1) hWto hWtc hpWt (hWtWs.trans (hWsY.trans (hYI.trans (hIT.trans hUB))))
    let Θ := Ωs ∩ (Ωt ∩ Ωe)
    have hΘo : IsOpen Θ := hΩso.inter (hΩto.inter hΩeo)
    have hΘ : Θ ⊆ Ω' := inter_subset_left.trans hΩs
    have hWtY := hWtWs.trans hWsY
    have hWtI := hWtY.trans hYI
    have hWeWs := hWeWt.trans hWtWs
    have hWsT := hWsY.trans (hYI.trans hIT)
    have hWmS := hWsT.trans hTS
    have hWtB := hWtI.trans (hIT.trans hUB)
    have hMaps : ∀ a ∈ A, ∀ μ ∈ Θ, MapsTo (Ψ a μ) Ws Y ∧
        MapsTo (Φ a μ) Wt Ws ∧ MapsTo (Ψ a μ) We Wt := fun a ha μ hμ =>
      ⟨hMS a (hAC ha) μ hμ.1,hMT a (hAC ha) μ hμ.2.1,hME a (hAC ha) μ hμ.2.2⟩
    have hFlowI := restrict_flow hFlow hSO hSC Subset.rfl hYo hYc (hYI.trans hIT)
      (fun a ha μ hm z hz => (hLeft a ha μ hm z (hIT (hYI hz))).1)
    have hFlowΘ := restrict_flow_parameters hFlowI hΘo hΘ
    have hBΘ : f4FamilyIsAnalytic 1 (A ×ˢ Θ) Big (fun x : ℂ × E => B x.1 x.2) :=
      reindex_family (g := id) (Ω := A ×ˢ Ω') (D := A ×ˢ Θ)
        (P := fun x : ℂ × E => B x.1 x.2) (hTO.1.prod hΘo)
        (fun _ h => ⟨h.1,hΘ h.2⟩) analyticOnNhd_id hB
    refine ⟨Θ,Ws,Wt,We,hΘo,⟨hμs,hμt,hμe⟩,hΘ,
      hWso,hWsc,hpWs,hWsY.trans (hYI.trans hIR),hWsY,hWto,hWtc,hpWt,hWtY,hWeo,hWec,hpWe,hWeWs,hMaps,?_,?_⟩
    · intro a ha μ hμ m P hP
      have hYS : Y ⊆ Src := hYI.trans (hIR.trans hRS)
      have hFΘ := restrict_flow_parameters hFlow hΘo hΘ
      have hFlowL := restrict_flow hFΘ hYo hYc hYS hWto hWtc (hWtI.trans hIT)
        (fun t ht ν hν z hz => hWsY ((hMaps t ht ν hν).2.1 hz))
      obtain ⟨_,hQL,_⟩ := hInvQ.1 E A Θ Y Wt Big H Φ Ψ B hFlowL hBΘ
        (fun t ht ν hν z hz => hBH t ht ν (hΘ hν) z hz)
      obtain ⟨_,_,hQR⟩ := hInvQ.1 E A Θ Src Y Big H Φ Ψ B hFlowΘ hBΘ
        (fun t ht ν hν z hz => hBH t ht ν (hΘ hν) z hz)
      have hL_Y := hL a ha μ (hΘ hμ) Y Wt hYo hYc hYS hWto hWtc hWtB
        (fun z hz => hWsY ((hMaps a ha μ hμ).2.1 hz))
      have hL_Y_raw := hLQ a ha μ (hΘ hμ) Y Wt m P hYo hYc hYS hWtB
        (fun z hz => hWsY ((hMaps a ha μ hμ).2.1 hz)) hP
      have hK_Wt := (hK a ha).1 μ (hΘ hμ) Wt We hWto hWtc hWtI hWeo hWec
        (hWeWs.trans hWsT) (hMaps a ha μ hμ).2.2
      have hPK := (hL_Y.2.2.2.2.1 m P hP).1
      have hQLan := hAnalyticCongr Wt m (L a μ P) (Q a μ m P) hPK hL_Y_raw
      have hK_Wt_raw := (hK a ha).2 μ (hΘ hμ) Wt We m (Q a μ m P) hWto hWtc hWtI
        (hWeWs.trans hWsT) (hMaps a ha μ hμ).2.2 hQLan
      have hLeft_raw := hQL m a μ We P ha hμ hWeo hWec
        (hWeWs.trans hWsY) (hMaps a ha μ hμ).2.2 hP
      have hRight :=
        compose_actual hF1
          (hL a ha μ (hΘ hμ) Ws Wt hWso hWsc hWmS hWto hWtc hWtB (hMaps a ha μ hμ).2.1)
          ((hK a ha).1 μ (hΘ hμ) Y Ws hYo hYc hYI hWso hWsc hWsT (hMaps a ha μ hμ).1)
          (F₀ := Q a μ m) (G₀ := Qr a μ m)
          (fun C hC => hLQ a ha μ (hΘ hμ) Ws Wt m C hWso hWsc hWmS hWtB (hMaps a ha μ hμ).2.1 hC)
          (fun C hC => (hK a ha).2 μ (hΘ hμ) Y Ws m C hYo hYc hYI hWsT (hMaps a ha μ hμ).1 hC) hP
      have hRight_raw := hQR m a μ Ws Wt P ha hμ hWso hWsc hWmS hWto hWtc hWtY
        (hMaps a ha μ hμ).1 (hMaps a ha μ hμ).2.1 hP
      exact ⟨fun d z hz => (hK_Wt.1 _ _ hL_Y_raw d z hz).trans ((hK_Wt_raw d z hz).trans (hLeft_raw d z hz)),
        fun d z hz => (hRight d z hz).trans (hRight_raw d z hz)⟩
    · intro a ha μ hμ m P hP q hq d
      obtain ⟨N,hNo,haN,hNA,hNK⟩ := hJointK a ha
      have hPN : f4FamilyIsAnalytic m Ω' Y (fun _ : E => P) := s6Family_const hΩ'o hP
      have hFam := hNK Θ Y Ws m (fun _ => P) hΘo hΘ hYo hYc hYI hWso hWsc hWsT
        (fun s hs ν hn => (hMaps s (hNA hs) ν hn).1) hPN
      have hRK : f4FamilyIsAnalytic m N Ws (fun s => K s μ P) :=
        reindex_family (g := fun s : ℂ => (s, μ)) (Ω := N ×ˢ Θ) hNo (fun _ hs => ⟨hs,hμ⟩)
          (fun _ _ => analyticAt_id.prod analyticAt_const) hFam
      exact inverse_derivative_on_live_windows hF1 hInvQ hLeibniz (fun s => L s μ) (fun s => K s μ)
        hFlowΘ (fun s _ ν _ z _ _ => hInvGlobal s ν z) hBΘ
        (fun s hs ν hn => hBH s hs ν (hΘ hn))
        hNo hNA hμ hWso hWsc hWmS hWto hWtc hWtY hWeo hWec hWeWs hMaps
        (fun s hs => hL s (hNA hs) μ (hΘ hμ) Ws Wt hWso hWsc hWmS hWto hWtc hWtB
          (hMaps s (hNA hs) μ hμ).2.1)
        (fun s hs => (hK s (hNA hs)).1 μ (hΘ hμ) Y Ws hYo hYc hYI hWso hWsc hWsT
          (hMaps s (hNA hs) μ hμ).1)
        (fun s hs => (hK s (hNA hs)).1 μ (hΘ hμ) Wt We hWto hWtc hWtI hWeo hWec (hWeWs.trans hWsT)
          (hMaps s (hNA hs) μ hμ).2.2)
        (fun s hs n C hc => hLQ s (hNA hs) μ (hΘ hμ) Ws Wt n C hWso hWsc hWmS hWtB
          (hMaps s (hNA hs) μ hμ).2.1 hc)
        (fun s hs n C hc => (hK s (hNA hs)).2 μ (hΘ hμ) Y Ws n C hYo hYc hYI hWsT
          (hMaps s (hNA hs) μ hμ).1 hc)
        (fun s hs n C hc => (hK s (hNA hs)).2 μ (hΘ hμ) Wt We n C hWto hWtc hWtI (hWeWs.trans hWsT)
          (hMaps s (hNA hs) μ hμ).2.2 hc)
        (fun s hs n C hc z hz e => hLODE s (hNA hs) μ (hΘ hμ) Ws n C hWso hWsc hWmS hc
          z (hWtB hz) ((hMaps s (hNA hs) μ hμ).2.1 hz) e) m P hP hRK a haN q hq d

end ControlledInverse

section ActualClock

open Set Metric

private theorem affine_path {W : Set MPt} {x : MPt} (hW : IsOpen W) (hx : x ∈ W)
    (R : ℝ) (hR : 0 < R) :
    ∃ Ω : Set MPt, IsOpen Ω ∧ (0 : MPt) ∈ Ω ∧
      ∀ t ∈ ball (0 : ℂ) (R+1), ∀ μ ∈ Ω, x + t • μ ∈ W := by
  obtain ⟨r,hr,hrW⟩ := Metric.isOpen_iff.mp hW x hx
  have hRp : 0 < R+1 := by positivity
  refine ⟨ball 0 (r/(R+1)),isOpen_ball,mem_ball_self (div_pos hr hRp),?_⟩
  intro t ht μ hμ
  apply hrW
  have ht' : ‖t‖ < R+1 := by simpa only [mem_ball,dist_zero_right] using ht
  have hμ' : ‖μ‖ < r/(R+1) := by simpa only [mem_ball,dist_zero_right] using hμ
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
  calc
    ‖t‖ * ‖μ‖ ≤ (R+1)*‖μ‖ := mul_le_mul_of_nonneg_right ht'.le (norm_nonneg _)
    _ < (R+1)*(r/(R+1)) := mul_lt_mul_of_pos_left hμ' hRp
    _ = r := by field_simp

private theorem central_angle_zero : h3BaseQ (h4ReferenceSkyPhaseV1 0 1) = 0 := by
  funext i
  fin_cases i <;> rfl

theorem S_h_3_actual_chart_clock_v1_v1
    (hGraph : T_h_4c2c_sky_graph_contraction_transport_v1)
    (hTime : T_9_7_actual_time_sheaf_transport_v1)
    (hF6 : T_f_6_tube_transport_v1)
    (hF1 : T_f_1_local_model_v1)
    (hInvQ : T_f_4_transport_inv_v1)
    (hLeibniz : T_9_7_actual_time_sheaf_leibniz_v1) :
    T_h_3_actual_chart_clock_v1 := by
  have hFlow : T_h_3_controlled_graph_contraction_with_inverse_v2 :=
    controlled_graph_contraction_with_inverse_v2 hGraph hTime hF6 hF1 hInvQ hLeibniz
  intro ι O x β u i G R U hR hU hUc hUs hp₀
  let A := ball (0 : ℂ) R
  let f := G.contracted
  let pt₀ := h4ReferenceSkyPhaseV1 0 1
  let D := ball (0 : ℂ) (R+1)
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have hDA : closedBall (0 : ℂ) R ⊆ D := closedBall_subset_ball (by linarith)
  have hAD : A ⊆ D := ball_subset_ball (by linarith)
  obtain ⟨Ω,hΩ,hΩ0,hPath⟩ := affine_path G.open_W G.center_W R hR₀
  have hAnalytic : AnalyticOnNhd ℂ f (D ×ˢ Ω ×ˢ G.VNew) := by
    intro p hp
    have hAt : AnalyticAt ℂ (fun p : ℂ × MPt × H3ModQ => (x + p.1 • p.2.1,p.2.2)) p :=
      ((analyticAt_const.add (analyticAt_fst.smul (analyticAt_fst.comp analyticAt_snd))).prod
        (analyticAt_snd.comp analyticAt_snd))
    exact AnalyticAt.comp (f := fun z : ℂ × MPt × H3ModQ => (x + z.1 • z.2.1,z.2.2))
      (g := G.f) (G.f_analytic (x + p.1 • p.2.1,p.2.2) ⟨hPath p.1 hp.1 p.2.1 hp.2.1,hp.2.2⟩) hAt
  have hConst (t : ℂ) (_ht : t ∈ closedBall 0 R) (q : H3ModQ) (_hq : q ∈ G.VNew) :
      f (t,0,q) = f (0,0,q) := by
    simp only [f,H4CentralLabelledSkyGraphV1.contracted,smul_zero,add_zero]
  obtain ⟨Θ,Big,Src,Tgt,Rev,Inv,L,K,hΘ,hΘ0,hSub,hShape,
    hIR,hRT,hTS,hSB,hBU,hMaps,hClass,hPhaseId,hGen,hPrincipal,hOp,hFRaw,hBRaw,hFFam,hBFam,hFDer,hOpInv,hLocal⟩ :=
    hFlow MPt R D Ω 0 G.VNew f U pt₀ hR₀ hDA isOpen_ball hΩ hΩ0 G.open_new hAnalytic hConst
      hU hUc hUs hp₀ (by rw [show h3BaseQ pt₀ = 0 from central_angle_zero]; exact G.center_new)
  have hI := hShape Inv (by simp)
  obtain ⟨Θ',Mid,Test,Eval,hΘ',hΘ'0,hΘ'S,hMo,hMc,hM0,hMR,_,hTo,hTc,hT0,hTI,
    hEo,hEc,hE0,hEM,hClose,_,hBDer⟩ := hLocal Inv hI.1 hI.2.1 hI.2.2 Subset.rfl
  refine ⟨⟨Θ,Big,Src,Tgt,Rev,Inv,L,K,Θ',Mid,Test,Eval,?_,hLocal⟩⟩
  exact ⟨hΘ,hΘ0,fun t ht μ hμ => hPath t (hAD ht) μ (hSub hμ),hShape,
    hIR,hRT,hTS,hSB,hBU,hMaps,hClass,hPhaseId,hGen,hPrincipal,hOp,hFRaw,hBRaw,hFFam,hBFam,hFDer,hOpInv,
    hΘ',hΘ'0,hΘ'S,hMo,hMc,hM0,hMR,hTo,hTc,hT0,hTI,hEo,hEc,hE0,hEM,hClose,hBDer⟩

end ActualClock

end ProjectiveTwistorEinsteinGerms.Cards
