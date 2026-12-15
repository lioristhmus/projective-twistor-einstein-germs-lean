module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_given_actual_central_operator_inverse_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_fixed_contact_edge_fd_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_sheaf_contact_quant_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_8_relative_normalized_inner_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4a_closed_star_and_contracts_v1
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_fixed_quantized_edge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_f_4_analytic_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_chosen_straightening_phase_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_lift_liouville_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_actual_sky_edge_tangent_generator_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric FixedTangent PlaneWaves CoordinateFields
open scoped Topology Matrix BigOperators

/-- A given central contact edge has an actual two-sided analytic operator inverse
on a matched pair of conic windows about the same marked ray. The forward operator
is kept fixed. The classical inverse is the specified reverse contact lift. -/
private def central_operator_inverse_contract : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (g gInv : H2ContactPt → H2ContactPt) (c : H2ContactPt → ℂ)
    (r : ℝ) (U_src U_tgt : Set F1PhasePt) (φ : F1ZSym → F1ZSym) (t : ℂ),
    let cInv := fun y => (c (gInv y))⁻¹
    let Φ := h4CentralContactLiftV1 g c
    let Ψ := h4CentralContactLiftV1 gInv cInv
    let p₀ := h4ReferenceSkyPhaseV1 0 t
    0 < r → t ≠ 0 → g 0 = 0 →
    AnalyticOnNhd ℂ g (Metric.ball 0 r) → AnalyticOnNhd ℂ gInv (Metric.ball 0 r) →
    AnalyticOnNhd ℂ c (Metric.ball 0 r) → c 0 ≠ 0 →
    (∀ y ∈ Metric.ball 0 r, ∀ v, h2Alpha (g y) (fderiv ℂ g y v) = c y * h2Alpha y v) →
    (∀ᶠ y in 𝓝 (0 : H2ContactPt), gInv (g y) = y) →
    (∀ᶠ y in 𝓝 (0 : H2ContactPt), g (gInv y) = y) →
    IsOpen U_src → f1IsConic U_src → IsOpen U_tgt → f1IsConic U_tgt →
    p₀ ∈ U_tgt → Φ p₀ ∈ U_src →
    f1IsSheafLocalOpMap U_src U_tgt φ Φ →
    ∃ (V W : Set F1PhasePt) (φInv : F1ZSym → F1ZSym),
      IsOpen V ∧ f1IsConic V ∧ IsOpen W ∧ f1IsConic W ∧
      V ⊆ U_src ∧ W ⊆ U_tgt ∧ V ⊆ f1ConicSector ∧ W ⊆ f1ConicSector ∧
      Φ p₀ ∈ V ∧ p₀ ∈ W ∧
      MapsTo Φ W V ∧ MapsTo Ψ V W ∧ LeftInvOn Ψ Φ W ∧ LeftInvOn Φ Ψ V ∧
      AnalyticOnNhd ℂ Φ W ∧ AnalyticOnNhd ℂ Ψ V ∧
      f1IsSheafLocalOpMap V W φ Φ ∧ f1IsSheafLocalOpMap W V φInv Ψ ∧
      (∀ (A : Set F1PhasePt), IsOpen A → f1IsConic A → A ⊆ V →
        ∀ m P, f1ZIsAnalytic m A P → f1ZEqOn A (φInv (φ P)) P) ∧
      (∀ (B : Set F1PhasePt), IsOpen B → f1IsConic B → B ⊆ W →
        ∀ m Q, f1ZIsAnalytic m B Q → f1ZEqOn B (φ (φInv Q)) Q) ∧
      (∀ A B : Set F1PhasePt,
        IsOpen A → f1IsConic A → A ⊆ V →
        IsOpen B → f1IsConic B → B ⊆ W → MapsTo Φ B A →
        ∀ (D : Set E) (m : ℤ) (P : E → F1ZSym),
          f4FamilyIsAnalytic m D A P → f4FamilyIsAnalytic m D B (fun p => φ (P p))) ∧
      ∀ A B : Set F1PhasePt,
        IsOpen A → f1IsConic A → A ⊆ V →
        IsOpen B → f1IsConic B → B ⊆ W → MapsTo Ψ A B →
        ∀ (D : Set E) (m : ℤ) (Q : E → F1ZSym),
          f4FamilyIsAnalytic m D B Q → f4FamilyIsAnalytic m D A (fun p => φInv (Q p))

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

private lemma h4s_analyticAt_prod {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {a : E} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun x => (f x, g x)) a :=
  hf.prod hg

private lemma h4s_analyticAt_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 : E → ℂ} {a : E} (h0 : AnalyticAt ℂ f0 a) (h1 : AnalyticAt ℂ f1 a) :
    AnalyticAt ℂ (fun x => (![f0 x, f1 x] : Fin 2 → ℂ)) a := by
  have heq : (fun x => (![f0 x, f1 x] : Fin 2 → ℂ)) =
      fun x => f0 x • Pi.single (0 : Fin 2) (1 : ℂ) + f1 x • Pi.single (1 : Fin 2) (1 : ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]; exact (h0.smul analyticAt_const).add (h1.smul analyticAt_const)

private lemma h4s_analyticAt_fin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 f2 : E → ℂ} {a : E} (h0 : AnalyticAt ℂ f0 a) (h1 : AnalyticAt ℂ f1 a)
    (h2 : AnalyticAt ℂ f2 a) :
    AnalyticAt ℂ (fun x => (![f0 x, f1 x, f2 x] : Fin 3 → ℂ)) a := by
  have heq : (fun x => (![f0 x, f1 x, f2 x] : Fin 3 → ℂ)) =
      fun x => (f0 x • Pi.single (0 : Fin 3) (1 : ℂ) + f1 x • Pi.single (1 : Fin 3) (1 : ℂ)) +
        f2 x • Pi.single (2 : Fin 3) (1 : ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]; exact ((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add (h2.smul analyticAt_const)

private lemma h4s_p9ToH2Pt_h2ToP9Pt (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> (funext i; fin_cases i <;> rfl)

private lemma h4s_phaseToContact_contactToPhase (x : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase x t) = x := by
  funext i; fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma h4s_contactToPhase_phaseToContact {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q := by
  have h0 : q.2 0 ≠ 0 := hq
  apply Prod.ext
  · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact]
  · funext i; fin_cases i <;> simp [f1ContactToPhase, f1PhaseToContact, mul_div_cancel₀ _ h0]

private lemma h4s_phaseToContact_scale (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private lemma h4s_pi_ana {q : F1PhasePt} (hq : q ∈ f1ConicSector) :
    AnalyticAt ℂ (fun w : F1PhasePt => p9ToH2Pt (f1PhaseToContact w)) q := by
  have h0 : q.2 0 ≠ 0 := hq
  have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.1 i) q := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt q
  have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun w : F1PhasePt => w.2 i) q := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  exact h4s_analyticAt_prod (hy 0)
    (h4s_analyticAt_prod (h4s_analyticAt_fin2 (hy 1) (hy 2))
      (h4s_analyticAt_fin2 ((hp 1).div (hp 0) h0) ((hp 2).div (hp 0) h0)))

private lemma h4s_conicTube_basics (a0 : H2ContactPt) (r : ℝ) :
    IsOpen (h2ConicTube a0 r) ∧ f1IsConic (h2ConicTube a0 r) ∧ h2ConicTube a0 r ⊆ f1ConicSector := by
  have hOsec : IsOpen f1ConicSector := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  refine ⟨?_, ?_, fun q hq => hq.1⟩
  · rw [Metric.isOpen_iff]; intro q hq
    have hcont : ContinuousAt (fun w : F1PhasePt => ‖p9ToH2Pt (f1PhaseToContact w) - a0‖) q :=
      ((h4s_pi_ana hq.1).continuousAt.sub continuousAt_const).norm
    exact Metric.mem_nhds_iff.mp (Filter.inter_mem (hOsec.mem_nhds hq.1)
      (hcont.preimage_mem_nhds ((isOpen_gt' r).mem_nhds hq.2)))
  · intro q hq c hc
    exact ⟨mul_ne_zero hc hq.1, by
      show ‖p9ToH2Pt (f1PhaseToContact (q.1, c • q.2)) - a0‖ < r
      rw [h4s_phaseToContact_scale q hc]; exact hq.2⟩

private lemma h4s_contactSymplect_pi (φ : H2ContactPt → H2ContactPt) (c : H2ContactPt → ℂ)
    {q : F1PhasePt} (hq : q ∈ f1ConicSector) (hc : c (p9ToH2Pt (f1PhaseToContact q)) ≠ 0) :
    let Φq := f1ContactSymplect (fun y => h2ToP9Pt (φ (p9ToH2Pt y))) (fun y => c (p9ToH2Pt y)) q
    Φq ∈ f1ConicSector ∧
    p9ToH2Pt (f1PhaseToContact Φq) = φ (p9ToH2Pt (f1PhaseToContact q)) ∧
    Φq.2 0 = (c (p9ToH2Pt (f1PhaseToContact q)))⁻¹ * q.2 0 := by
  dsimp only
  have ht : (c (p9ToH2Pt (f1PhaseToContact q)))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hq
  exact ⟨ht, by simp only [f1ContactSymplect, h4s_phaseToContact_contactToPhase _ ht, h4s_p9ToH2Pt_h2ToP9Pt],
    by simp [f1ContactSymplect, f1ContactToPhase]⟩

private lemma h4s_contactPt_coords_ana {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → H2ContactPt} {a : E} (hf : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (fun x => (f x).1) a ∧
    AnalyticAt ℂ (fun x => (f x).2.1 0) a ∧
    AnalyticAt ℂ (fun x => (f x).2.1 1) a ∧
    AnalyticAt ℂ (fun x => (f x).2.2 0) a ∧
    AnalyticAt ℂ (fun x => (f x).2.2 1) a :=
  ⟨((ContinuousLinearMap.fst ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ))).analyticAt (f a)).comp hf,
   ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp
       (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
     (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt (f a)).comp hf,
   ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp
       (ContinuousLinearMap.fst ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
     (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt (f a)).comp hf,
   ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (0 : Fin 2)).comp
       (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
     (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt (f a)).comp hf,
   ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (1 : Fin 2)).comp
       (ContinuousLinearMap.snd ℂ (Fin 2 → ℂ) (Fin 2 → ℂ))).comp
     (ContinuousLinearMap.snd ℂ ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)))).analyticAt (f a)).comp hf⟩

private lemma h4s_h2ToP9Pt_p9ToH2Pt (x : P9Pt) : h2ToP9Pt (p9ToH2Pt x) = x := by
  funext i; fin_cases i <;> rfl

private theorem phase_analytic
    {Phi : H2ContactPt → H2ContactPt} {c : H2ContactPt → ℂ} {q : F1PhasePt}
    (hq : q ∈ f1ConicSector)
    (hΦ : AnalyticAt ℂ Phi (p9ToH2Pt (f1PhaseToContact q)))
    (hc : AnalyticAt ℂ c (p9ToH2Pt (f1PhaseToContact q)))
    (hc0 : c (p9ToH2Pt (f1PhaseToContact q)) ≠ 0) :
    AnalyticAt ℂ (f1ContactSymplect (fun x => h2ToP9Pt (Phi (p9ToH2Pt x)))
      (fun x => c (p9ToH2Pt x))) q := by
  have hPhi' : AnalyticAt ℂ (fun w => Phi (p9ToH2Pt (f1PhaseToContact w))) q :=
    AnalyticAt.comp (f := fun w => p9ToH2Pt (f1PhaseToContact w)) hΦ (h4s_pi_ana hq)
  have hc' : AnalyticAt ℂ (fun w => c (p9ToH2Pt (f1PhaseToContact w))) q :=
    AnalyticAt.comp (f := fun w => p9ToH2Pt (f1PhaseToContact w)) hc (h4s_pi_ana hq)
  obtain ⟨hz,hq1,hq2,hp1,hp2⟩ := h4s_contactPt_coords_ana hPhi'
  have ht : AnalyticAt ℂ (fun z : F1PhasePt => z.2 0) q :=
    ((ContinuousLinearMap.proj (R := ℂ) 0).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt q
  have hscale := (hc'.inv hc0).mul ht
  exact (h4s_analyticAt_fin3 hz hq1 hq2).prod
    (h4s_analyticAt_fin3 hscale (hscale.mul hp1) (hscale.mul hp2))

private theorem phase_scale (Phi : P9Pt → P9Pt) (c : P9Pt → ℂ) (q : F1PhasePt)
    {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Phi c (q.1, s • q.2) =
      ((f1ContactSymplect Phi c q).1, s • (f1ContactSymplect Phi c q).2) := by
  unfold f1ContactSymplect
  rw [h4s_phaseToContact_scale q hs]
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma spatial_conic_preimage {U W : Set F1PhasePt} {φ : F1PhasePt → F1PhasePt}
    (hU : f1IsConic U) (hW : f1IsConic W)
    (hφ : ∀ q ∈ U, ∀ s : ℂ, s ≠ 0 → φ (q.1,s • q.2) = ((φ q).1,s • (φ q).2)) :
    f1IsConic (U ∩ φ ⁻¹' W) := fun q hq s hs =>
  ⟨hU q hq.1 s hs, by
    change φ (q.1,s • q.2) ∈ W
    rw [hφ q hq.1 s hs]
    exact hW _ hq.2 s hs⟩

private theorem coord_analytic {W : Set F1PhasePt} (hW : IsOpen W) (hWc : f1IsConic W)
    (i : Fin 3) : f1ZIsAnalytic 0 W (f1ZCoordY i) := by
  refine ⟨fun d hd _ _ => by simp [f1ZCoordY, f1OfDrop, not_le.mpr hd], hW, hWc, ?_, ?_⟩
  · intro r
    change AnalyticOnNhd ℂ (f1Piece (f1ToDrop 0 (f1ZCoordY i)) r) W ∧ _
    by_cases hr : r = 0
    · subst hr
      have he : f1Piece (f1ToDrop 0 (f1ZCoordY i)) 0 = fun z => z.1 i := by
        funext z; simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]
      rw [he]
      exact ⟨fun z _ =>
        ((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt z,
        by intro q _ s _; simp⟩
    · have he : f1Piece (f1ToDrop 0 (f1ZCoordY i)) r = fun _ => 0 := by
        funext z
        simp [f1Piece, f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hr]
      rw [he]
      exact ⟨analyticOnNhd_const, fun _ _ _ _ => by simp⟩
  · intro K hK _
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (((continuous_apply i).comp continuous_fst).continuousOn)
    refine ⟨max C 0,1,le_max_right C 0,one_pos,fun r q hq => ?_⟩
    by_cases hr : r = 0
    · subst hr
      simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using (hC q hq).trans (le_max_left C 0)
    · have hle : (0 : ℤ) - (r : ℤ) ≤ 0 := by omega
      have hn : (0 - (0 - (r : ℤ))).toNat = r := by omega
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, hle, ↓reduceIte, hn, f1DropQ0, hr, norm_zero]
      positivity

private theorem compose_local {V W : Set F1PhasePt} {Φ Ψ : F1PhasePt → F1PhasePt}
    {φ kInv : F1ZSym → F1ZSym} (hMaps : MapsTo Ψ V W) (hInv : LeftInvOn Φ Ψ V)
    (h1 : f1IsLocalOpMap V W φ (fun f q => f (Φ q)))
    (h2 : f1IsLocalOpMap W V kInv (fun f q => f (Ψ q))) :
    f1IsLocalOpMap V V (fun P => kInv (φ P)) id := by
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    fun d q hq => (h2.1 _ _ h1.2.1 d q hq).trans (h2.2.1 d q hq),
    fun P Q d q hq => (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 _ _ d q hq),
    fun c P d q hq => (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c _ d q hq),
    fun m P hP => ⟨(h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).1, fun q hq =>
      ((h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).2 q hq).trans
        (((h1.2.2.2.2.1 m P hP).2 (Ψ q) (hMaps hq)).trans (by dsimp only [id]; rw [hInv hq]))⟩,
    fun m n P Q hP hQ d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
        (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1 d q hq),
    fun m P hP d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
        (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1 d q hq)⟩

private lemma h2_f1ZIsAnalytic_add {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZAdd P Q) := by
  refine ⟨fun d hd q hq => by simp [f1ZAdd, hP.1 d hd q hq, hQ.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
  · exact (hP.2.2.2.1 r).1.add (hQ.2.2.2.1 r).1
  · intro q hq c hc
    have h1 := (hP.2.2.2.1 r).2 q hq c hc
    have h2 := (hQ.2.2.2.1 r).2 q hq c hc
    simp only [f1Piece, f1ToDrop] at h1 h2
    simp only [f1Piece, f1ToDrop, f1ZAdd]
    rw [h1, h2, mul_add]
  · obtain ⟨MP, AP, hMP, hAP, hGP⟩ := hP.2.2.2.2 K hK hKU
    obtain ⟨MQ, AQ, hMQ, hAQ, hGQ⟩ := hQ.2.2.2.2 K hK hKU
    refine ⟨MP + MQ, max AP AQ, add_nonneg hMP hMQ, lt_of_lt_of_le hAP (le_max_left _ _),
      fun r q hq => ?_⟩
    have h1 : ‖P (m - r) q.1 q.2‖ ≤ MP * (max AP AQ) ^ r * (r.factorial : ℝ) := by
      refine le_trans (hGP r q hq) ?_; gcongr; exact le_max_left _ _
    have h2 : ‖Q (m - r) q.1 q.2‖ ≤ MQ * (max AP AQ) ^ r * (r.factorial : ℝ) := by
      refine le_trans (hGQ r q hq) ?_; gcongr; exact le_max_right _ _
    calc
      ‖f1ToDrop m (f1ZAdd P Q) r q.1 q.2‖
        = ‖P (m - r) q.1 q.2 + Q (m - r) q.1 q.2‖ := rfl
      _ ≤ ‖P (m - r) q.1 q.2‖ + ‖Q (m - r) q.1 q.2‖ := norm_add_le _ _
      _ ≤ (MP + MQ) * (max AP AQ) ^ r * (r.factorial : ℝ) := by linarith

private lemma h2_f1ZIsAnalytic_smul {m : ℤ} {U : Set F1PhasePt} {P : F1ZSym} (c : ℂ)
    (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m U (f1ZSmul c P) := by
  refine ⟨fun d hd q hq => by simp [f1ZSmul, hP.1 d hd q hq],
    hP.2.1, hP.2.2.1, fun r => ⟨?_, ?_⟩, fun K hK hKU => ?_⟩
  · exact (analyticOnNhd_const (v := c)).mul (hP.2.2.2.1 r).1
  · intro q hq lam hlam
    have h1 := (hP.2.2.2.1 r).2 q hq lam hlam
    simp only [f1Piece, f1ToDrop] at h1
    simp only [f1Piece, f1ToDrop, f1ZSmul]
    rw [h1]; ring
  · obtain ⟨MP, AP, hMP, hAP, hGP⟩ := hP.2.2.2.2 K hK hKU
    refine ⟨‖c‖ * MP, AP, mul_nonneg (norm_nonneg c) hMP, hAP, fun r q hq => ?_⟩
    simp only [f1ToDrop, f1ZSmul, norm_mul]
    calc
      ‖c‖ * ‖P (m - r) q.1 q.2‖ ≤ ‖c‖ * (MP * AP ^ r * (r.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hGP r q hq) (norm_nonneg c)
      _ = ‖c‖ * MP * AP ^ r * (r.factorial : ℝ) := by ring

private lemma h2_f1ZIsAnalytic_sub {m : ℤ} {U : Set F1PhasePt} {P Q : F1ZSym}
    (hP : f1ZIsAnalytic m U P) (hQ : f1ZIsAnalytic m U Q) :
    f1ZIsAnalytic m U (f1ZSub P Q) := by
  have h : f1ZSub P Q = f1ZAdd P (f1ZSmul (-1) Q) := by
    funext d y p; simp [f1ZSub, f1ZAdd, f1ZSmul, sub_eq_add_neg]
  rw [h]; exact h2_f1ZIsAnalytic_add hP (h2_f1ZIsAnalytic_smul (-1) hQ)

private lemma drop_ofDrop (m : ℤ) (P : F1DropSym) :
    f1ToDrop m (f1OfDrop m P) = P := by
  funext r y p
  simp only [f1ToDrop, f1OfDrop, sub_le_self_iff, Nat.cast_nonneg, ↓reduceIte,
    sub_sub_cancel, Int.toNat_natCast]

private lemma adjoint_invol_zero (hF1 : T_f_1_local_model_v1)
    {V : Set F1PhasePt} {u : F1ZSym} (hu : f1ZIsAnalytic 0 V u) :
    f1ZEqOn V (f1ZAdjoint 0 (f1ZAdjoint 0 u)) u := by
  have hI := (hF1.2.2.1 V 0 0 (f1ToDrop 0 u) (f1ToDrop 0 u) hu.2 hu.2).2.2.1
  intro d q hq
  simp only [f1ZAdjoint,drop_ofDrop,f1OfDrop]
  split_ifs with hd
  · rw [hI (0-d).toNat q hq]
    simp only [f1ToDrop]
    have hsub : 0 - ((0 - d).toNat : ℤ) = d := by omega
    rw [hsub]
  · exact (hu.1 d (not_le.mp hd) q hq).symm

private lemma adjoint_first_zero (hF1 : T_f_1_local_model_v1)
    {V : Set F1PhasePt} {u : F1ZSym} (hu : f1ZIsAnalytic 0 V u)
    (hstar : f1ZIsAnalytic 0 V (f1ZAdjoint 0 u)) (hU1 : f1FirstUnitClass V u) :
    f1FirstUnitClass V (f1ZAdjoint 0 u) := by
  have hP := (hF1.2.2.1 V 0 0 (f1ToDrop 0 u) (f1ToDrop 0 u) hu.2 hu.2).2.2.2.2.1
  refine ⟨hstar.1,fun q hq => ?_⟩
  simp only [f1ZAdjoint,f1OfDrop,le_refl,↓reduceIte,sub_self,Int.toNat_zero]
  rw [hP q hq,zpow_zero,one_mul]
  simpa [f1ToDrop] using hU1.2 q hq

private lemma local_comp {A B C : Set F1PhasePt}
    {f g : F1ZSym → F1ZSym} {α β : F1PhasePt → F1PhasePt}
    (hf : f1IsLocalOpMap A B f (fun h p => h (α p)))
    (hg : f1IsLocalOpMap B C g (fun h p => h (β p)))
    (hβ : MapsTo β C B) :
    f1IsLocalOpMap A C (g ∘ f) (fun h p => h (α (β p))) := by
  refine ⟨fun P Q h => hg.1 _ _ (hf.1 P Q h),?_,?_,?_,?_,?_,?_⟩
  · exact fun d q hq => (hg.1 _ _ hf.2.1 d q hq).trans (hg.2.1 d q hq)
  · exact fun P Q d q hq =>
      (hg.1 _ _ (hf.2.2.1 P Q) d q hq).trans (hg.2.2.1 _ _ d q hq)
  · exact fun c P d q hq =>
      (hg.1 _ _ (hf.2.2.2.1 c P) d q hq).trans (hg.2.2.2.1 _ _ d q hq)
  · intro m P hP
    have hF := hf.2.2.2.2.1 m P hP
    have hG := hg.2.2.2.2.1 m (f P) hF.1
    exact ⟨hG.1,fun p hp => (hG.2 p hp).trans (hF.2 (β p) (hβ hp))⟩
  · intro m n P Q hP hQ d q hq
    exact (hg.1 _ _ (hf.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
      (hg.2.2.2.2.2.1 m n _ _ (hf.2.2.2.2.1 m P hP).1 (hf.2.2.2.2.1 n Q hQ).1 d q hq)
  · intro m P hP d q hq
    exact (hg.1 _ _ (hf.2.2.2.2.2.2 m P hP) d q hq).trans
      (hg.2.2.2.2.2.2 m _ (hf.2.2.2.2.1 m P hP).1 d q hq)

private theorem reverse_contact_ball {g gInv : H2ContactPt → H2ContactPt}
    {c : H2ContactPt → ℂ} {r : ℝ} (hr : 0 < r) (hgInv0 : gInv 0 = 0)
    (hg : AnalyticOnNhd ℂ g (ball 0 r)) (hInv : AnalyticOnNhd ℂ gInv (ball 0 r))
    (hc : AnalyticOnNhd ℂ c (ball 0 r)) (hc0 : c 0 ≠ 0)
    (hLaw : ∀ y ∈ ball 0 r, ∀ v, h2Alpha (g y) (fderiv ℂ g y v) = c y * h2Alpha y v)
    (hEq : ∀ᶠ y in 𝓝 (0 : H2ContactPt), g (gInv y) = y) :
    ∃ s : ℝ, 0 < s ∧ s ≤ r ∧
      AnalyticOnNhd ℂ (fun y => (c (gInv y))⁻¹) (ball 0 s) ∧
      (∀ y ∈ ball 0 s, c y ≠ 0 ∧ (c (gInv y))⁻¹ ≠ 0) ∧
      ∀ y ∈ ball 0 s, ∀ v, h2Alpha (gInv y) (fderiv ℂ gInv y v) = (c (gInv y))⁻¹ * h2Alpha y v := by
  have h0 : (0 : H2ContactPt) ∈ ball 0 r := mem_ball_self hr
  have hI := (hInv _ h0).continuousAt
  have hN : ∀ᶠ y in 𝓝 (0 : H2ContactPt), c y ≠ 0 := (hc _ h0).continuousAt.eventually_ne hc0
  have hInvR : ∀ᶠ y in 𝓝 (0 : H2ContactPt), gInv y ∈ ball 0 r := by
    apply hI.preimage_mem_nhds
    simpa only [hgInv0] using isOpen_ball.mem_nhds h0
  have hInvC : ∀ᶠ y in 𝓝 (0 : H2ContactPt), c (gInv y) ≠ 0 := by
    apply hI.eventually (p := fun y => c y ≠ 0)
    simpa only [hgInv0] using hN
  have hR : ∀ᶠ y in 𝓝 (0 : H2ContactPt), y ∈ ball 0 r := isOpen_ball.mem_nhds h0
  have hEqNear : ∀ᶠ y in 𝓝 (0 : H2ContactPt), ∀ᶠ z in 𝓝 y, g (gInv z) = z :=
    eventually_eventually_nhds.2 hEq
  have hAll := ((hR.and hInvR).and (hN.and hInvC)).and hEqNear
  obtain ⟨s,hs,hsah⟩ := Metric.mem_nhds_iff.mp hAll
  let u := min r s
  have hu : 0 < u := lt_min hr hs
  have hu₁ : u ≤ r := min_le_left _ _
  have hu₂ : ball (0 : H2ContactPt) u ⊆ ball 0 s := ball_subset_ball (min_le_right _ _)
  refine ⟨u,hu,hu₁,?_,?_,?_⟩
  · intro y hy
    have hy' := hsah (hu₂ hy)
    exact ((hc (gInv y) hy'.1.1.2).comp (hInv y hy'.1.1.1)).inv hy'.1.2.2
  · intro y hy
    have hy' := hsah (hu₂ hy)
    exact ⟨hy'.1.2.1,inv_ne_zero hy'.1.2.2⟩
  · intro y hy v
    have hy' := hsah (hu₂ hy)
    have he : g ∘ gInv =ᶠ[𝓝 y] id := hy'.2
    have hF := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp y (hg _ hy'.1.1.2).differentiableAt
      (hInv _ hy'.1.1.1).differentiableAt,fderiv_id] at hF
    have hD : fderiv ℂ g (gInv y) (fderiv ℂ gInv y v) = v :=
      congrArg (fun L : H2ContactPt →L[ℂ] H2ContactPt => L v) hF
    have hL := hLaw (gInv y) hy'.1.1.2 (fderiv ℂ gInv y v)
    have hyEq : g (gInv y) = y := hy'.2.self_of_nhds
    rw [hyEq,hD] at hL
    calc
      _ = (c (gInv y))⁻¹ * (c (gInv y) * h2Alpha (gInv y) (fderiv ℂ gInv y v)) := by
        rw [← mul_assoc,inv_mul_cancel₀ hy'.1.2.2,one_mul]
      _ = _ := by rw [← hL]

private theorem central_operator_inverse
    (hFam : T_h_4c2c_actual_fixed_contact_edge_fd_family_v1)
    (hH2 : T_h_4a_sheaf_contact_quant_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1)
    (hF1 : T_f_1_local_model_v1)
    (hH4 : T_h_4a_closed_star_and_contracts_v1) :
    central_operator_inverse_contract := by
  intro E _ _ _ g gInv c r₀ U_src U_tgt φ t cInv Φ Ψ p₀
    hr₀ ht hg0 hg₀ hgInv₀ hc₀ hc0 hContact₀ hLeft hRight hUo hUc hWo hWc hp hz hφ
  have hInv0 : gInv 0 = 0 := by simpa only [hg0] using hLeft.self_of_nhds
  obtain ⟨r,hr,hrr₀,hcInv,hne,hContactInv⟩ :=
    reverse_contact_ball hr₀ hInv0 hg₀ hgInv₀ hc₀ hc0 hContact₀ hRight
  have hsub₀ : ball (0 : H2ContactPt) r ⊆ ball 0 r₀ := ball_subset_ball hrr₀
  have hg := hg₀.mono hsub₀
  have hgInv := hgInv₀.mono hsub₀
  have hc := hc₀.mono hsub₀
  have hContact := fun y hy => hContact₀ y (hsub₀ hy)
  have h0r : (0 : H2ContactPt) ∈ ball 0 r := mem_ball_self hr
  have hcI0 : cInv 0 ≠ 0 := (hne 0 h0r).2
  have hpDef : p₀ = f1ContactToPhase (h2ToP9Pt 0) t := rfl
  have hzDef : Φ p₀ = f1ContactToPhase (h2ToP9Pt 0) ((c 0)⁻¹ * t) := by
    rw [hpDef]
    simp only [Φ,h4CentralContactLiftV1,f1ContactSymplect,Function.comp_apply,
      h4s_phaseToContact_contactToPhase _ ht,h4s_p9ToH2Pt_h2ToP9Pt,hg0]
    rfl
  let Ω₀ : Set ℂ := ball 0 1
  have hSnd : Filter.Tendsto (fun p : ℂ × H2ContactPt => p.2)
      (𝓝 ((0 : ℂ),(0 : H2ContactPt))) (𝓝 (0 : H2ContactPt)) :=
    continuous_snd.continuousAt
  obtain ⟨Ω,rs,rt,rr,ri,k,kInv,hΩ,hμ,hΩ₀,hrr,hrs,hrsr,hri,hrt,hrtr,
    _,_,_,hk,hkInv,hkLeft,hkRight,_,_⟩ :=
    hH2.1 ℂ Ω₀ 0 r (fun _ => g) (fun _ => gInv) (fun _ => c)
      isOpen_ball (mem_ball_self one_pos) hr
      (fun y hy => (hg y.2 hy.2).comp analyticAt_snd)
      (fun y hy => (hgInv y.2 (by simpa only [hg0] using hy.2)).comp analyticAt_snd)
      (fun y hy => (hc y.2 hy.2).comp analyticAt_snd)
      hc0 (fun _ _ x hx v => hContact x hx v)
      (hSnd.eventually hLeft)
      (by simpa only [hg0] using hSnd.eventually hRight)
  let Vs₀ := U_src ∩ h2ConicTube 0 rr
  let Wt₀ := U_tgt ∩ h2ConicTube 0 ri
  have hVs₀o : IsOpen Vs₀ := hUo.inter (h4s_conicTube_basics 0 rr).1
  have hWt₀o : IsOpen Wt₀ := hWo.inter (h4s_conicTube_basics 0 ri).1
  have hVs₀c : f1IsConic Vs₀ := fun p hp a ha => ⟨hUc p hp.1 a ha,(h4s_conicTube_basics 0 rr).2.1 p hp.2 a ha⟩
  have hWt₀c : f1IsConic Wt₀ := fun p hp a ha => ⟨hWc p hp.1 a ha,(h4s_conicTube_basics 0 ri).2.1 p hp.2 a ha⟩
  have hCentralTube (u : ℂ) (hu : u ≠ 0) {s : ℝ} (hs : 0 < s) :
      f1ContactToPhase (h2ToP9Pt 0) u ∈ h2ConicTube 0 s := by
    refine ⟨hu,?_⟩
    rw [h4s_phaseToContact_contactToPhase _ hu,h4s_p9ToH2Pt_h2ToP9Pt,sub_self,norm_zero]
    exact hs
  have hpW : p₀ ∈ Wt₀ := ⟨hp,hCentralTube t ht hri⟩
  have hzV : Φ p₀ ∈ Vs₀ := ⟨hz,by rw [hzDef]; exact hCentralTube _ (mul_ne_zero (inv_ne_zero hc0) ht) hrr⟩
  have hφ₀ : f1IsSheafLocalOpMap Vs₀ Wt₀ φ Φ :=
    fun A B hAo hAc hAV hBo hBc hBW hAB =>
      hφ A B hAo hAc (hAV.trans inter_subset_left) hBo hBc (hBW.trans inter_subset_left) hAB
  obtain ⟨V,W,hVo,hVc,hWo',hWc',hV₀,hW₀,hVS,hWS,hz',hp',hΦ,hΨ,hΨΦ,hΦΨ,hFwd⟩ :=
    hFam E g gInv c r Vs₀ Wt₀ φ t hr ht hg
      (by simpa only [hg0] using hgInv) hc hc0 hContact hLeft (by simpa only [hg0] using hRight)
      hVs₀o hVs₀c hWt₀o hWt₀c hpW hzV hφ₀
  have hVT : V ⊆ h2ConicTube 0 rr := hV₀.trans inter_subset_right
  have hWT : W ⊆ h2ConicTube 0 ri := hW₀.trans inter_subset_right
  have hVr : V ⊆ h2ConicTube 0 rs := fun p hp => ⟨(hVT hp).1,(hVT hp).2.trans_le hrs⟩
  have hWr : W ⊆ h2ConicTube 0 rt := fun p hp => ⟨(hWT hp).1,(hWT hp).2.trans_le hrt⟩
  have hΦA : AnalyticOnNhd ℂ Φ W := by
    intro p hp
    have hmem : p9ToH2Pt (f1PhaseToContact p) ∈ ball 0 r :=
      mem_ball.mpr (by simpa only [dist_eq_norm] using (hWT hp).2.trans_le (hrt.trans hrtr))
    exact phase_analytic (hWS hp) (hg _ hmem) (hc _ hmem) (hne _ hmem).1
  have hΨA : AnalyticOnNhd ℂ Ψ V := by
    intro p hp
    have hmem : p9ToH2Pt (f1PhaseToContact p) ∈ ball 0 r :=
      mem_ball.mpr (by simpa only [dist_eq_norm] using (hVT hp).2.trans_le (hrs.trans hrsr))
    exact phase_analytic (hVS hp) (hgInv _ hmem) (hcInv _ hmem) (hne _ hmem).2
  have hΦs (p : F1PhasePt) (a : ℂ) (ha : a ≠ 0) :
      Φ (p.1,a • p.2) = ((Φ p).1,a • (Φ p).2) := phase_scale _ _ p ha
  have hΨs (p : F1PhasePt) (a : ℂ) (ha : a ≠ 0) :
      Ψ (p.1,a • p.2) = ((Ψ p).1,a • (Ψ p).2) := phase_scale _ _ p ha
  have hkW : f1IsSheafLocalOpMap V W (k 0) Φ := fun A B hAo hAc hAV hBo hBc hBW hAB =>
    hk 0 hμ A B hAo hAc (by simpa only [hg0] using hAV.trans hVr) hBo hBc (hBW.trans hWr) hAB
  have hkV : f1IsSheafLocalOpMap W V (kInv 0) Ψ := fun A B hAo hAc hAV hBo hBc hBW hAB =>
    hkInv 0 hμ A B hAo hAc (hAV.trans hWr) hBo hBc (by simpa only [hg0] using hBW.trans hVT) hAB
  have hφW : f1IsSheafLocalOpMap V W φ Φ := fun A B hAo hAc hAV hBo hBc hBW hAB =>
    hφ₀ A B hAo hAc (hAV.trans hV₀) hBo hBc (hBW.trans hW₀) hAB
  have hkr (A B : Set F1PhasePt) (hAo : IsOpen A) (hAc : f1IsConic A) (hAV : A ⊆ V)
      (hBo : IsOpen B) (hBc : f1IsConic B) (hBW : B ⊆ W)
      (hAB : MapsTo Φ B A) (hBA : MapsTo Ψ A B) (m : ℤ) (Q : F1ZSym)
      (hQ : f1ZIsAnalytic m B Q) : f1ZEqOn B (k 0 (kInv 0 Q)) Q :=
    hkRight 0 hμ B A B hBo hBc (hBW.trans hWr) hAo hAc
      (by simpa only [hg0] using hAV.trans hVT) hBo hBc (hBW.trans hWT) Subset.rfl hBA hAB m Q hQ
  let χ := fun P => kInv 0 (φ P)
  have hχ (A : Set F1PhasePt) (hAV : A ⊆ V) (hAo : IsOpen A) (hAc : f1IsConic A) :
      f1IsLocalOpMap A A χ id := by
    let B := W ∩ Φ ⁻¹' A
    have hBo : IsOpen B := hΦA.continuousOn.isOpen_inter_preimage hWo' hAo
    have hBc : f1IsConic B := spatial_conic_preimage hWc' hAc (fun p _ => hΦs p)
    have hAB : MapsTo Φ B A := fun _ hp => hp.2
    have hBA : MapsTo Ψ A B := fun q hq => ⟨hΨ (hAV hq),Eq.mpr (congrArg (fun z => z ∈ A) (show Φ (Ψ q) = q from hΦΨ (hAV hq))) hq⟩
    exact compose_local hBA (fun q hq => hΦΨ (hAV hq))
      (hφW A B hAo hAc hAV hBo hBc inter_subset_left hAB)
      (hkV B A hBo hBc inter_subset_left hAo hAc hAV hBA)
  have hInnerOn (A : Set F1PhasePt) (hAV : A ⊆ V) (hAo : IsOpen A) (hAc : f1IsConic A) :=
    hF8.2.2.2.2.2.2 ℂ (Set.univ : Set ℂ) A (fun _ => χ)
      isOpen_univ hAo hAc (hAV.trans hVS)
      (fun _ _ C hCA => hχ C (hCA.trans hAV))
      (fun i => s6Family_const isOpen_univ
        (h2_f1ZIsAnalytic_sub ((hχ A hAV hAo hAc).2.2.2.2.1 0 _ (coord_analytic hAo hAc i)).1
          (coord_analytic hAo hAc i)))
  let u := f1EulerInnerUnit (f4CoordDiff (fun _ : ℂ => χ) 0)
  have hInnerV := hInnerOn V Subset.rfl hVo hVc
  have hUan : f1ZIsAnalytic 0 V u := h4s_family_pointwise hInnerV.1 (mem_univ (0 : ℂ))
  have hUsan : f1ZIsAnalytic 0 V (f1ZAdjoint 0 u) :=
    h4s_family_pointwise hInnerV.2.1 (mem_univ (0 : ℂ))
  have hUprops := hInnerV.2.2.1 0 (mem_univ (0 : ℂ))
  have hU1 : f1FirstUnitClass V u := hUprops.1
  have hUL : f1ZEqOn V (f1ZProd 0 0 (f1ZAdjoint 0 u) u) f1ZOne := hUprops.2.1
  have hUR : f1ZEqOn V (f1ZProd 0 0 u (f1ZAdjoint 0 u)) f1ZOne := hUprops.2.2.1
  have hUinv := adjoint_invol_zero hF1 hUan
  have hProd := hF1.2.2.2.2.2.2.2.2.2.2.2.1 V hVo 0 0
  have hUstarL : f1ZEqOn V (f1ZProd 0 0 (f1ZAdjoint 0 (f1ZAdjoint 0 u)) (f1ZAdjoint 0 u)) f1ZOne :=
    fun d q hq => (hProd _ _ _ _ hUinv (fun _ _ _ => rfl) d q hq).trans (hUR d q hq)
  have hUstarR : f1ZEqOn V (f1ZProd 0 0 (f1ZAdjoint 0 u) (f1ZAdjoint 0 (f1ZAdjoint 0 u))) f1ZOne :=
    fun d q hq => (hProd _ _ _ _ (fun _ _ _ => rfl) hUinv d q hq).trans (hUL d q hq)
  let ad := h4AdUnit V u
  let adInv := h4AdUnit V (f1ZAdjoint 0 u)
  have hAd := hH4.2.2.1 V u hVo hVc hVS hUan hU1 hUL hUR
  have hAdInv := hH4.2.2.1 V (f1ZAdjoint 0 u) hVo hVc hVS hUsan
    (adjoint_first_zero hF1 hUan hUsan hU1) hUstarL hUstarR
  let φInv := adInv ∘ kInv 0
  have hφInv : f1IsSheafLocalOpMap W V φInv Ψ := by
    intro B A hBo hBc hBW hAo hAc hAV hBA
    exact local_comp (hkV B A hBo hBc hBW hAo hAc hAV hBA)
      (hAdInv.1 A A hAo hAc hAV hAo hAc hAV (fun _ h => h)) (fun _ h => h)
  have hFactor (A : Set F1PhasePt) (hAo : IsOpen A) (hAc : f1IsConic A) (hAV : A ⊆ V)
      (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m A P) : f1ZEqOn A (χ P) (ad P) := by
    have h := ((hInnerOn A hAV hAo hAc).2.2.1 0 (mem_univ (0 : ℂ))).2.2.2.2.1 m P hP
    have h' := (hAd.2 A m P hAo hAc hAV hP).1
    exact fun d q hq => (h d q hq).trans (h' d q hq).symm
  have hInvφ (A : Set F1PhasePt) (hAo : IsOpen A) (hAc : f1IsConic A) (hAV : A ⊆ V)
      (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m A P) : f1ZEqOn A (φInv (φ P)) P := by
    have hLocal := hAdInv.1 A A hAo hAc hAV hAo hAc hAV (fun _ h => h)
    have h₁ := hLocal.1 _ _ (hFactor A hAo hAc hAV m P hP)
    have h₂ := (hAd.2 A m P hAo hAc hAV hP).2.1
    exact fun d q hq => (h₁ d q hq).trans (h₂ d q hq)
  have hφInvR (B : Set F1PhasePt) (hBo : IsOpen B) (hBc : f1IsConic B) (hBW : B ⊆ W)
      (m : ℤ) (Q : F1ZSym) (hQ : f1ZIsAnalytic m B Q) : f1ZEqOn B (φ (φInv Q)) Q := by
    let A := V ∩ Ψ ⁻¹' B
    have hAo : IsOpen A := hΨA.continuousOn.isOpen_inter_preimage hVo hBo
    have hAc : f1IsConic A := spatial_conic_preimage hVc hBc (fun p _ => hΨs p)
    have hAV : A ⊆ V := inter_subset_left
    have hBA : MapsTo Ψ A B := fun _ h => h.2
    have hAB : MapsTo Φ B A := fun p hp => ⟨hΦ (hBW hp),Eq.mpr (congrArg (fun z => z ∈ B) (show Ψ (Φ p) = p from hΨΦ (hBW hp))) hp⟩
    have hkLoc := hkW A B hAo hAc hAV hBo hBc hBW hAB
    have hInvQ := ((hkV B A hBo hBc hBW hAo hAc hAV hBA).2.2.2.2.1 m Q hQ).1
    have hAdInvQ := ((hAdInv.1 A A hAo hAc hAV hAo hAc hAV (fun _ h => h)).2.2.2.2.1
      m _ hInvQ).1
    have hφInvQ := ((hφW A B hAo hAc hAV hBo hBc hBW hAB).2.2.2.2.1 m _ hAdInvQ).1
    have hF := hkLoc.1 _ _ (hFactor A hAo hAc hAV m (φInv Q) hAdInvQ)
    have hR := hkLoc.1 _ _ ((hAd.2 A m (kInv 0 Q) hAo hAc hAV hInvQ).2.2)
    exact fun d q hq =>
      ((hkr A B hAo hAc hAV hBo hBc hBW hAB hBA m _ hφInvQ d q hq).symm.trans
       (hF d q hq)).trans ((hR d q hq).trans (hkr A B hAo hAc hAV hBo hBc hBW hAB hBA m Q hQ d q hq))
  let tInv := (c 0)⁻¹ * t
  let Φback := h4CentralContactLiftV1 g (fun y => (cInv (g y))⁻¹)
  have hqInv : f1ContactToPhase (h2ToP9Pt 0) tInv = Φ p₀ := hzDef.symm
  have hBack0 : Ψ (f1ContactToPhase (h2ToP9Pt 0) tInv) ∈ W :=
    hΨ (hqInv.symm ▸ hz')
  obtain ⟨W',V',hWo',hWc',hVo',hVc',hW'W,hV'V,hW'S,hV'S,hW'₀,hV'₀,hΨ',hΦback,
    hΦbackΨ,hΨΦback,hBackFam⟩ :=
    hFam E gInv g cInv r W V φInv tInv hr (mul_ne_zero (inv_ne_zero hc0) ht)
      hgInv (by simpa only [hInv0] using hg) hcInv hcI0 hContactInv hRight
      (by simpa only [hInv0] using hLeft) hWo' hWc' hVo hVc (hqInv.symm ▸ hz') hBack0 hφInv
  have hBackEq (q : F1PhasePt) (hq : q ∈ W') : Φback q = Φ q := by
    have hqv : Φback q ∈ V := hV'V (hΦback hq)
    have h := hΨΦback hq
    change Ψ (Φback q) = q at h
    exact (hΦΨ hqv).symm.trans (congrArg Φ h)
  have hΦ' : MapsTo Φ W' V' := fun q hq => hBackEq q hq ▸ hΦback hq
  have h₀W' : p₀ ∈ W' := by
    have hK := hΨ' hV'₀
    change Ψ (f1ContactToPhase (h2ToP9Pt 0) tInv) ∈ W' at hK
    rw [hqInv] at hK
    exact (show Ψ (Φ p₀) = p₀ from hΨΦ hp') ▸ hK
  refine ⟨V',W',φInv,hVo',hVc',hWo',hWc',hV'V.trans (hV₀.trans inter_subset_left),
    hW'W.trans (hW₀.trans inter_subset_left),hV'S,hW'S,?_,h₀W',hΦ',hΨ',
    (fun _ h => hΨΦ (hW'W h)),(fun _ h => hΦΨ (hV'V h)),hΦA.mono hW'W,hΨA.mono hV'V,
    ?_,?_,?_,?_,?_,?_⟩
  · exact hqInv ▸ hV'₀
  · exact fun A B hAo hAc hAV hBo hBc hBW hAB =>
      hφW A B hAo hAc (hAV.trans hV'V) hBo hBc (hBW.trans hW'W) hAB
  · exact fun B A hBo hBc hBW hAo hAc hAV hBA =>
      hφInv B A hBo hBc (hBW.trans hW'W) hAo hAc (hAV.trans hV'V) hBA
  · exact fun A hAo hAc hAV => hInvφ A hAo hAc (hAV.trans hV'V)
  · exact fun B hBo hBc hBW => hφInvR B hBo hBc (hBW.trans hW'W)
  · exact fun A B hAo hAc hAV hBo hBc hBW => hFwd A B hAo hAc (hAV.trans hV'V) hBo hBc (hBW.trans hW'W)
  · exact fun A B hAo hAc hAV hBo hBc hBW => hBackFam B A hBo hBc hBW hAo hAc hAV

private theorem contact_contact_inverse (x : H2ContactPt) : p9ToH2Pt (h2ToP9Pt x) = x := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> (funext i; fin_cases i <;> rfl)

private lemma h4s_analyticAt_fin5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 f2 f3 f4 : E → ℂ} {a : E}
    (h0 : AnalyticAt ℂ f0 a) (h1 : AnalyticAt ℂ f1 a) (h2 : AnalyticAt ℂ f2 a)
    (h3 : AnalyticAt ℂ f3 a) (h4 : AnalyticAt ℂ f4 a) :
    AnalyticAt ℂ (fun x => (![f0 x, f1 x, f2 x, f3 x, f4 x] : Fin 5 → ℂ)) a := by
  have heq : (fun x => (![f0 x, f1 x, f2 x, f3 x, f4 x] : Fin 5 → ℂ)) =
      fun x => (((f0 x • Pi.single (0 : Fin 5) (1 : ℂ) + f1 x • Pi.single (1 : Fin 5) (1 : ℂ)) +
        f2 x • Pi.single (2 : Fin 5) (1 : ℂ)) + f3 x • Pi.single (3 : Fin 5) (1 : ℂ)) +
        f4 x • Pi.single (4 : Fin 5) (1 : ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]
  exact ((((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add
    (h2.smul analyticAt_const)).add (h3.smul analyticAt_const)).add (h4.smul analyticAt_const)

private theorem p9_contact_contact_inverse (y : P9Pt) : h2ToP9Pt (p9ToH2Pt y) = y := by
  funext i; fin_cases i <;> rfl

private lemma contact_linear_equiv :
    ∃ L : P9Pt ≃L[ℂ] H2ContactPt,
      (∀ y, L y = p9ToH2Pt y) ∧ (∀ x, L.symm x = h2ToP9Pt x) := by
  let e : P9Pt ≃ₗ[ℂ] H2ContactPt :=
    { toFun := p9ToH2Pt
      invFun := h2ToP9Pt
      left_inv := p9_contact_contact_inverse
      right_inv := contact_contact_inverse
      map_add' := fun _ _ =>
        Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl))
      map_smul' := fun _ _ =>
        Prod.ext rfl (Prod.ext (funext fun i => by fin_cases i <;> rfl)
          (funext fun i => by fin_cases i <;> rfl)) }
  exact ⟨e.toContinuousLinearEquiv,fun _ => rfl,fun _ => rfl⟩

private lemma alpha_coordinates (y v : P9Pt) :
    h2Alpha (p9ToH2Pt y) (p9ToH2Pt v) = p81ContactForm y v := by
  simp [h2Alpha,p9ToH2Pt,p81ContactForm]

private theorem overlap_coords {ι : Type} {U : ι → Set P9Pt}
    {O : ι → ι → Set P9Pt} {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have hback : atlasCoord phi p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : phi i p.1 (atlasCoord phi p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private theorem old_contact_edge (hOsgood : T_holo_osgood) {ι : Type} {Lam : ℂ}
    {O : IndependentOperatorTuple ι} (hO : IsH3PointAlgebroidV4 Lam O) (i j : ι) :
    let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
    let c := O.cY i j ∘ h2ToP9Pt
    let C := h2ToP9Pt ⁻¹' O.OY i j
    IsOpen C ∧ AnalyticOnNhd ℂ g C ∧ AnalyticOnNhd ℂ c C ∧
      ∀ y ∈ C, c y ≠ 0 ∧ ∀ v, h2Alpha (g y) (fderiv ℂ g y v) = c y * h2Alpha y v := by
  have hCal := hO.2.2.2.2.2.2.2.2.2.2.2.2
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hCal.1.1
  have hCon : IsHoloContact O.UY O.OY O.phiY O.alphaY O.cY := hCal.1.2.1
  have hAlpha := hO.2.2.2.1
  obtain ⟨L,hL,hL'⟩ := contact_linear_equiv
  let M := (L : P9Pt →L[ℂ] H2ContactPt)
  let N := (L.symm : H2ContactPt →L[ℂ] P9Pt)
  have hΦa : AnalyticOnNhd ℂ (O.phiY i j) (O.OY i j) := by
    have hc (k : Fin 5) : AnalyticOnNhd ℂ (fun x => O.phiY i j x k) (O.OY i j) := by
      let proj : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj k
      have hd : DifferentiableOn ℂ proj univ := proj.differentiable.differentiableOn
      exact hOsgood P9Pt _ _ (hAt.2.1 i j).1
        (hd.comp (hAt.2.2.2.1 i j) (fun _ _ => mem_univ _))
    intro x hx
    have he : O.phiY i j = fun z =>
        ![O.phiY i j z 0,O.phiY i j z 1,O.phiY i j z 2,O.phiY i j z 3,O.phiY i j z 4] := by
      funext z k
      fin_cases k <;> rfl
    rw [he]
    exact h4s_analyticAt_fin5 (hc 0 x hx) (hc 1 x hx) (hc 2 x hx) (hc 3 x hx) (hc 4 x hx)
  have hcA : AnalyticOnNhd ℂ (O.cY i j) (O.OY i j) :=
    hOsgood P9Pt _ _ (hAt.2.1 i j).1 (hCon.1.1 i j)
  have hMN : (M : P9Pt → H2ContactPt) = p9ToH2Pt := funext hL
  have hNM : (N : H2ContactPt → P9Pt) = h2ToP9Pt := funext hL'
  change IsOpen (h2ToP9Pt ⁻¹' O.OY i j) ∧ _
  rw [← hMN, ← hNM]
  refine ⟨(hAt.2.1 i j).1.preimage N.continuous,?_,?_,?_⟩
  · intro y hy
    exact (M.analyticAt _).comp ((hΦa _ hy).comp (N.analyticAt y))
  · intro y hy
    exact (hcA _ hy).comp (N.analyticAt y)
  · intro y hy
    have hy' : O.phiY i j (N y) ∈ O.OY j i := hAt.2.2.2.2.1 i j hy
    have hmult := hCon.1.2.2 i j i (N y) hy hy'
    rw [hCon.1.2.1 i (N y) ((hAt.2.1 i j).2 hy)] at hmult
    refine ⟨?_,?_⟩
    · intro hz
      change O.cY i j (N y) = 0 at hz
      rw [hz,mul_zero] at hmult
      exact zero_ne_one hmult
    intro v
    have hPhiD := M.hasFDerivAt.comp y
      ((hΦa _ hy).differentiableAt.hasFDerivAt.comp y N.hasFDerivAt)
    have hform := hCon.2.2.2.2 i j (N y) hy (N v)
    rw [hAlpha j _ ((hAt.2.1 j i).2 hy'), hAlpha i _ ((hAt.2.1 i j).2 hy)] at hform
    rw [show fderiv ℂ (fun w => M (O.phiY i j (N w))) y = _ from hPhiD.fderiv]
    change h2Alpha (M (O.phiY i j (N y))) (M (fderiv ℂ (O.phiY i j) (N y) (N v))) =
      O.cY i j (N y) * h2Alpha y v
    have hConv (x w : P9Pt) : h2Alpha (M x) (M w) = p81ContactForm x w := by
      simpa only [hMN] using alpha_coordinates x w
    have hInv (x w : H2ContactPt) : h2Alpha x w = p81ContactForm (N x) (N w) := by
      simpa only [M,N,ContinuousLinearEquiv.coe_coe,L.apply_symm_apply] using hConv (N x) (N w)
    rw [hConv,hInv]
    exact hform

private theorem actual_central_contact_input (hOsgood : T_holo_osgood)
    {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} (hO : IsH3PointAlgebroidV4 Lam O)
    {x₀ : MPt} {b₁ b₂ : Bool} {u₀ : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ i)
    (K : H4CentralLabelledSkyGraphV1 O x₀ b₁ b₂ u₀ j)
    (hi : AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) i)
    (hj : AtlasInChart O.OY (O.Q x₀ b₁ b₂ (u₀ 0,u₀ 1)) j) :
    let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
    let gInv := fun y => p9ToH2Pt (O.phiY j i (h2ToP9Pt y))
    let g' := K.JInv ∘ g ∘ G.J
    let gInv' := G.JInv ∘ gInv ∘ K.J
    let c' := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / K.d (g' y)
    g' 0 = 0 ∧ ∃ r : ℝ, 0 < r ∧
      AnalyticOnNhd ℂ g' (ball 0 r) ∧ AnalyticOnNhd ℂ gInv' (ball 0 r) ∧
      AnalyticOnNhd ℂ c' (ball 0 r) ∧
      (∀ y ∈ ball 0 r, c' y ≠ 0 ∧ ∀ v,
        h2Alpha (g' y) (fderiv ℂ g' y v) = c' y * h2Alpha y v) ∧
      (∀ᶠ y in 𝓝 (0 : H2ContactPt), gInv' (g' y) = y) ∧
      (∀ᶠ y in 𝓝 (0 : H2ContactPt), g' (gInv' y) = y) := by
  let g : H2ContactPt → H2ContactPt := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
  let g' := K.JInv ∘ g ∘ G.J
  let c' := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / K.d (g' y)
  let Co := h2ToP9Pt ⁻¹' O.OY i j
  obtain ⟨hCo,hga,hca,hgContact⟩ := old_contact_edge hOsgood hO i j
  have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hO.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hOld (x : MPt) (u : H3ModQ)
      (hi' : AtlasInChart O.OY (O.Q x b₁ b₂ (u 0,u 1)) i)
      (hj' : AtlasInChart O.OY (O.Q x b₁ b₂ (u 0,u 1)) j) :
      let Yi := p9ToH2Pt (atlasCoord O.phiY (O.Q x b₁ b₂ (u 0,u 1)) i)
      let Yj := p9ToH2Pt (atlasCoord O.phiY (O.Q x b₁ b₂ (u 0,u 1)) j)
      Yi ∈ Co ∧ g Yi = Yj := by
    have he := overlap_coords hAt hi' hj'
    exact ⟨by simpa only [Co,mem_preimage,p9_contact_contact_inverse] using he.1,
      by simpa only [g,p9_contact_contact_inverse] using congrArg p9ToH2Pt he.2⟩
  have hJ0m : G.J 0 ∈ Co := by
    rw [G.at_center]
    exact (hOld x₀ u₀ hi hj).1
  have hJ0g : g (G.J 0) = K.J 0 := by rw [G.at_center,K.at_center]; exact (hOld x₀ u₀ hi hj).2
  let C1 := G.CNew ∩ G.J ⁻¹' Co
  have hC1 : IsOpen C1 :=
    G.J_analytic.continuousOn.isOpen_inter_preimage G.contact_open_new hCo
  let C := C1 ∩ (g ∘ G.J) ⁻¹' K.COld
  have hgJa : AnalyticOnNhd ℂ (g ∘ G.J) C1 := fun y hy =>
    (hga _ hy.2).comp (G.J_analytic y hy.1)
  have hC : IsOpen C := hgJa.continuousOn.isOpen_inter_preimage hC1 K.contact_open_old
  have hC0 : (0 : H2ContactPt) ∈ C :=
    ⟨⟨G.contact_center_new,hJ0m⟩,by
      change g (G.J 0) ∈ K.COld
      rw [hJ0g]
      exact K.J_maps K.contact_center_new⟩
  have hg0 : g' 0 = 0 := by
    change K.JInv (g (G.J 0)) = 0
    rw [hJ0g]
    exact K.left_inv K.contact_center_new
  have hg'a : AnalyticOnNhd ℂ g' C := fun y hy =>
    (K.JInv_analytic _ hy.2).comp (hgJa _ hy.1)
  have hg'm : MapsTo g' C K.CNew := fun _ hy => K.JInv_maps hy.2
  have hc'a : AnalyticOnNhd ℂ c' C := by
    intro y hy
    exact (((hca _ hy.1.2).comp (G.J_analytic _ hy.1.1)).mul
      (G.d_analytic _ hy.1.1)).div ((K.d_analytic _ (hg'm hy)).comp (hg'a _ hy))
        (K.contact _ (hg'm hy)).1
  have hc' (y : H2ContactPt) (hy : y ∈ C) :
      c' y ≠ 0 ∧ ∀ v, h2Alpha (g' y) (fderiv ℂ g' y v) = c' y * h2Alpha y v := by
    have hG := G.contact y hy.1.1
    have hg := hgContact _ hy.1.2
    have hK := K.contact _ (hg'm hy)
    refine ⟨div_ne_zero (mul_ne_zero hg.1 hG.1) hK.1,?_⟩
    intro v
    have hd := (K.JInv_analytic _ hy.2).differentiableAt.hasFDerivAt.comp y
      ((hga _ hy.1.2).differentiableAt.hasFDerivAt.comp y
        (G.J_analytic _ hy.1.1).differentiableAt.hasFDerivAt)
    rw [show fderiv ℂ g' y = _ from hd.fderiv]
    change h2Alpha (g' y) (fderiv ℂ K.JInv (g (G.J y))
      (fderiv ℂ g (G.J y) (fderiv ℂ G.J y v))) = _
    have hinv := K.inverse_contact (g (G.J y)) hy.2 (fderiv ℂ g (G.J y) (fderiv ℂ G.J y v))
    change h2Alpha (g' y) _ = (K.d (g' y))⁻¹ *
      h2Alpha (g (G.J y)) (fderiv ℂ g (G.J y) (fderiv ℂ G.J y v)) at hinv
    have hmid : h2Alpha (g (G.J y)) (fderiv ℂ g (G.J y) (fderiv ℂ G.J y v)) =
        O.cY i j (h2ToP9Pt (G.J y)) * h2Alpha (G.J y) (fderiv ℂ G.J y v) := hg.2 _
    rw [hinv,hmid,hG.2]
    simp only [c',div_eq_mul_inv]
    ring
  let gInv := fun y => p9ToH2Pt (O.phiY j i (h2ToP9Pt y))
  let gInv' := G.JInv ∘ gInv ∘ K.J
  have old_inv_analytic := (old_contact_edge hOsgood hO j i).2.1
  have hOldInv (s t : ι) (y : H2ContactPt) (hy : h2ToP9Pt y ∈ O.OY s t) :
      p9ToH2Pt (O.phiY t s (h2ToP9Pt (p9ToH2Pt (O.phiY s t (h2ToP9Pt y))))) = y := by
    rw [p9_contact_contact_inverse,hAt.2.2.2.2.2.1 s t _ hy,contact_contact_inverse]
  let C1 := K.CNew ∩ (h2ToP9Pt ∘ K.J) ⁻¹' O.OY j i
  let C2 := C1 ∩ (gInv ∘ K.J) ⁻¹' G.COld
  have hC1 : IsOpen C1 := K.J_analytic.continuousOn.isOpen_inter_preimage K.contact_open_new
    (old_contact_edge hOsgood hO j i).1
  have hInvJa : AnalyticOnNhd ℂ (gInv ∘ K.J) C1 := by
    intro y hy
    exact AnalyticAt.comp (f := K.J) (g := gInv) (old_inv_analytic _ hy.2)
      (K.J_analytic _ hy.1)
  have hC2 : IsOpen C2 := hInvJa.continuousOn.isOpen_inter_preimage hC1 G.contact_open_old
  have hj0 : h2ToP9Pt (K.J 0) ∈ O.OY j i := by
    rw [K.at_center,p9_contact_contact_inverse]
    exact (overlap_coords hAt hj hi).1
  have hInv0 : gInv (K.J 0) = G.J 0 := by
    rw [K.at_center,G.at_center]
    simpa only [gInv,p9_contact_contact_inverse] using congrArg p9ToH2Pt (overlap_coords hAt hj hi).2
  have hC20 : (0 : H2ContactPt) ∈ C2 := ⟨⟨K.contact_center_new,hj0⟩,by
    change gInv (K.J 0) ∈ G.COld
    rw [hInv0]
    exact G.J_maps G.contact_center_new⟩
  have hInv'a : AnalyticOnNhd ℂ gInv' C2 := fun y hy =>
    (G.JInv_analytic _ hy.2).comp (hInvJa _ hy.1)
  have hl : LeftInvOn gInv' g' C := by
    intro y hy
    change G.JInv (gInv (K.J (K.JInv (g (G.J y))))) = y
    rw [show K.J (K.JInv (g (G.J y))) = g (G.J y) from K.right_inv (hy.2)]
    have he : gInv (g (G.J y)) = G.J y := hOldInv i j (G.J y) (hy.1.2)
    rw [he,G.left_inv (hy.1.1)]
  have hr : LeftInvOn g' gInv' C2 := by
    intro y hy
    change K.JInv (g (G.J (G.JInv (gInv (K.J y))))) = y
    rw [show G.J (G.JInv (gInv (K.J y))) = gInv (K.J y) from G.right_inv hy.2]
    have he : g (gInv (K.J y)) = K.J y := hOldInv j i (K.J y) hy.1.2
    rw [he,K.left_inv hy.1.1]
  obtain ⟨r1,h1,hC1r⟩ := Metric.isOpen_iff.mp hC 0 hC0
  obtain ⟨r2,h2,hC2r⟩ := Metric.isOpen_iff.mp hC2 0 hC20
  let r := min r1 r2
  have hCr : ball (0 : H2ContactPt) r ⊆ C := (ball_subset_ball (min_le_left _ _)).trans hC1r
  have hC2r : ball (0 : H2ContactPt) r ⊆ C2 := (ball_subset_ball (min_le_right _ _)).trans hC2r
  exact ⟨hg0,r,lt_min h1 h2,hg'a.mono hCr,hInv'a.mono hC2r,hc'a.mono hCr,
    fun y hy => hc' y (hCr hy),
    Filter.eventually_of_mem (hC.mem_nhds hC0) (fun _ hy => hl hy),
    Filter.eventually_of_mem (hC2.mem_nhds hC20) (fun _ hy => hr hy)⟩

private theorem centralLift_liouville (hLio : T_9_7_contact_lift_liouville_v1)
    {C : Set H2ContactPt} {J : H2ContactPt → H2ContactPt} {d : H2ContactPt → ℂ}
    (hJ : AnalyticOnNhd ℂ J C) (hd : AnalyticOnNhd ℂ d C)
    (hContact : ∀ x ∈ C, d x ≠ 0 ∧ ∀ v,
      h2Alpha (J x) (fderiv ℂ J x v) = d x * h2Alpha x v) :
    h1ChosenStraighteningLiouvilleV1 (h4CentralContactLiftV1 J d) {p | p ∈ f1ConicSector ∧ p9ToH2Pt (f1PhaseToContact p) ∈ C} := by
  obtain ⟨L,hL,hLi⟩ := contact_linear_equiv
  intro p hp v
  let z := f1PhaseToContact p
  let A := h2ToP9Pt ∘ J ∘ p9ToH2Pt
  let c := d ∘ p9ToH2Pt
  have hJ' : HasFDerivAt (fun z => h2ToP9Pt (J (p9ToH2Pt z)))
      (L.symm.toContinuousLinearMap.comp ((fderiv ℂ J (p9ToH2Pt z)).comp L.toContinuousLinearMap)) z := by
    have hz : AnalyticAt ℂ J (p9ToH2Pt z) := hJ _ hp.2
    have hz' : HasFDerivAt J (fderiv ℂ J (p9ToH2Pt z)) (L z) := by
      rw [hL]
      exact hz.differentiableAt.hasFDerivAt
    have h := L.symm.toContinuousLinearMap.hasFDerivAt.comp z
      (hz'.comp z L.toContinuousLinearMap.hasFDerivAt)
    have he : (L.symm ∘ J ∘ L) = fun z => h2ToP9Pt (J (p9ToH2Pt z)) := by
      funext z
      simp only [Function.comp_apply,hL,hLi]
    change HasFDerivAt (L.symm ∘ J ∘ L) _ z at h
    rw [he] at h
    exact h
  have hOn := phase_analytic hp.1 (hJ _ hp.2) (hd _ hp.2) (hContact _ hp.2).1
  refine hLio A c p hp.1 hJ'.differentiableAt hOn.differentiableAt (hContact _ hp.2).1 ?_ v
  intro w
  have hAlpha (x y : H2ContactPt) : k5AlphaCLM (h2ToP9Pt x) (h2ToP9Pt y) = h2Alpha x y := by
    simp [h2ToP9Pt,h2Alpha,k5AlphaCLM, smul_eq_mul]
  change k5AlphaCLM (h2ToP9Pt (J (p9ToH2Pt z)))
    (fderiv ℂ (fun z => h2ToP9Pt (J (p9ToH2Pt z))) z w) = d (p9ToH2Pt z) * k5AlphaCLM z w
  rw [hJ'.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, hL, hLi, hAlpha]
  have hw : k5AlphaCLM z w = h2Alpha (p9ToH2Pt z) (p9ToH2Pt w) := by
    simpa only [p9_contact_contact_inverse] using hAlpha (p9ToH2Pt z) (p9ToH2Pt w)
  rw [hw]
  exact (hContact _ hp.2).2 _


theorem S_h_3_given_actual_central_operator_inverse_v1_point_v4_v1
    (hFam : T_h_4c2c_actual_fixed_contact_edge_fd_family_v1) (hH2 : T_h_4a_sheaf_contact_quant_v1)
    (hF8 : T_f_8_relative_normalized_inner_v1) (hF1 : T_f_1_local_model_v1)
    (hH4 : T_h_4a_closed_star_and_contracts_v1) (hOsgood : T_holo_osgood)
    (hLio : T_9_7_contact_lift_liouville_v1) : T_h_3_given_actual_central_operator_inverse_v1_point_v4 := by
  intro ι Lam O x β u i j G K U V X Y S T Qi Qj g gi c Φ Ψ p₀ φ hO hi hj hSo hSc hTo hTc hp hz hOp
  obtain ⟨hg₀,rc,hrc,hga,hgia,hca,hLaw,hLeft,hRight⟩ := actual_central_contact_input hOsgood hO G K hi hj
  let Tsmall := T ∩ h2ConicTube 0 rc
  have hSmall := h4s_conicTube_basics 0 rc
  have hTsmallo : IsOpen Tsmall := hTo.inter hSmall.1
  have hTsmallc : f1IsConic Tsmall := fun p hp t ht => ⟨hTc p hp.1 t ht,hSmall.2.1 p hp.2 t ht⟩
  have hPsmall : p₀ ∈ Tsmall := by
    refine ⟨hp,one_ne_zero,?_⟩
    change ‖p9ToH2Pt (f1PhaseToContact (f1ContactToPhase (h2ToP9Pt 0) 1)) - 0‖ < rc
    rw [h4s_phaseToContact_contactToPhase _ one_ne_zero,h4s_p9ToH2Pt_h2ToP9Pt,sub_self,norm_zero]
    exact hrc
  have hSmallOp : f1IsSheafLocalOpMap S Tsmall φ Φ :=
    fun A B ha hc hs hb hd ht hm => hOp A B ha hc hs hb hd (ht.trans inter_subset_left) hm
  obtain ⟨S',T',φInv,hS'o,hS'c,hT'o,hT'c,hS'S,hT'T,hS's,hT's,hz',hp',hMap,hMapInv,hInv,hInv',
    hΦ,hΨ,hφ,hφInv,hLR,hRL,hFwd,hBack⟩ :=
    central_operator_inverse hFam hH2 hF8 hF1 hH4 ℂ g gi c rc S Tsmall φ 1 hrc one_ne_zero
      hg₀ hga hgia hca (hLaw 0 (mem_ball_self hrc)).1 (fun y hy => (hLaw y hy).2) hLeft hRight
      hSo hSc hTsmallo hTsmallc hPsmall hz hSmallOp
  have hL : h1ChosenStraighteningLiouvilleV1 Φ T' := by
    intro p hp v
    have hh := (hT'T hp).2
    have hball : p9ToH2Pt (f1PhaseToContact p) ∈ ball (0 : H2ContactPt) rc :=
      mem_ball.mpr (by simpa only [dist_eq_norm] using hh.2)
    exact centralLift_liouville hLio hga hca hLaw p ⟨hT's hp,hball⟩ v
  exact ⟨S',T',φInv,hS'o,hS'c,hT'o,hT'c,hS'S,hT'T.trans inter_subset_left,hS's,hT's,hz',hp',
    hMap,hMapInv,hInv,hInv',hΦ,hΨ,fun p _ a ha => phase_scale _ _ p ha,
    fun p _ a ha => phase_scale _ _ p ha,hL,hφ,hφInv,hLR,hRL,hFwd,hBack⟩

end ProjectiveTwistorEinsteinGerms.Cards
