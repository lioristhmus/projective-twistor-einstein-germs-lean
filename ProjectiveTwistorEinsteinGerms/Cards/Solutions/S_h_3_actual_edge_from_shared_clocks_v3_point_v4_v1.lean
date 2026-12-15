module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_actual_edge_from_shared_clocks_v3_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_given_chart_clock_edge_derivative_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_given_quantized_edge_family_marked_ray_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_given_sky_graphs_tangent_generator_v1_point_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_complete_point_objects_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import ProjectiveTwistorEinsteinGerms.Analysis.DirectionalDerivatives

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

section ClockZero
open Set
private def T_h_3_given_chart_clock_zero_v1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {β : P1P1Chart} {u : H3ModQ} {i : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i) (R : ℝ) (U : Set F1PhasePt)
    (F : H3ActualChartClockV1 G R U),
    0 < R → F.Eval ⊆ F.Inv ∧
    ∀ μ ∈ F.Ω, ∀ (V : Set F1PhasePt), IsOpen V → f1IsConic V → ∀ m : ℤ,
      (V ⊆ F.Src → ∀ P, f1ZIsAnalytic m V P → f1ZEqOn V (F.L 0 μ P) P) ∧
      (V ⊆ F.Inv → ∀ P, f1ZIsAnalytic m V P → f1ZEqOn V (F.K 0 μ P) P)
open Set Metric

private def s6DirY (i : Fin 3) : F1PhasePt := (Pi.single i 1, 0)
private def s6DirP (i : Fin 3) : F1PhasePt := (0, Pi.single i 1)
private def s6DirD (v : F1PhasePt) (f : F1PhasePt → ℂ) (q : F1PhasePt) : ℂ := fderiv ℂ f q v

private theorem s6DirD_congr (v : F1PhasePt) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (s6DirD v f) (s6DirD v g) U := fun _ hq =>
  congrArg (fun L : F1PhasePt →L[ℂ] ℂ => L v)
    (Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hq) hfg))

private theorem s6DirD_iter_congr (v : F1PhasePt) (n : ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn ((s6DirD v)^[n] f) ((s6DirD v)^[n] g) U := by
  induction n generalizing f g with
  | zero => exact hfg
  | succ n ih => intro q hq; simp only [Function.iterate_succ_apply]; exact ih (s6DirD_congr v hU hfg) hq

private theorem s6IterY_congr (α : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterY α f) (f1IterY α g) U :=
  s6DirD_iter_congr (s6DirY 2) (α 2) hU
    (s6DirD_iter_congr (s6DirY 1) (α 1) hU (s6DirD_iter_congr (s6DirY 0) (α 0) hU hfg))

private theorem s6IterP_congr (β : Fin 3 → ℕ) {U : Set F1PhasePt} (hU : IsOpen U)
    {f g : F1PhasePt → ℂ} (hfg : Set.EqOn f g U) :
    Set.EqOn (f1IterP β f) (f1IterP β g) U :=
  s6DirD_iter_congr (s6DirP 2) (β 2) hU
    (s6DirD_iter_congr (s6DirP 1) (β 1) hU (s6DirD_iter_congr (s6DirP 0) (β 0) hU hfg))


private theorem s6NormalTransportZ_zero (hF1 : T_f_1_local_model_v1)
    {U_src W_tgt : Set F1PhasePt} (hWtgt : IsOpen W_tgt) (hWtgt_c : f1IsConic W_tgt)
    (hSub : W_tgt ⊆ U_src)
    {B : ℂ → F1ZSym} {Φ Ψ : ℂ → F1PhasePt → F1PhasePt}
    (hΦ0 : ∀ q ∈ W_tgt, Φ 0 q = q)
    {m : ℤ} {P : F1ZSym} (hP : f1ZIsAnalytic m U_src P) :
    f1ZEqOn W_tgt (f4NormalTransportZ B Φ Ψ m P 0) P := by
  have hP_W : f1ZIsAnalytic m W_tgt P :=
    ⟨fun d hd q hq => hP.1 d hd q (hSub hq), hWtgt, hWtgt_c,
     fun r => ⟨(hP.2.2.2.1 r).1.mono hSub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hSub hq) c hc⟩,
     fun K hK hKW => hP.2.2.2.2 K hK (hKW.trans hSub)⟩
  have hInt0 : ∀ (BW : ℂ → F1DropSym) (PW : F1DropSym) (n k : ℕ) (q : F1PhasePt),
      f4WeylInteractPrefix BW Φ Ψ PW n 0 k q.1 q.2 = if k ≤ n then PW k q.1 q.2 else 0 := by
    intro BW PW n
    induction n with
    | zero => intro k q; unfold f4WeylInteractPrefix; by_cases hk : k = 0 <;> simp [hk]
    | succ n ih =>
      intro k q; unfold f4WeylInteractPrefix; dsimp only
      by_cases hkn : k ≤ n
      · rw [ite_eq_left hkn, ite_eq_left (by omega : k ≤ n + 1), ih k q, ite_eq_left hkn]
      · by_cases hk1 : k = n + 1
        · subst hk1; simp [hkn]
        · rw [ite_eq_right hkn, ite_eq_right hk1, ite_eq_right (by omega : ¬ k ≤ n + 1)]
  intro d q hq
  unfold f4NormalTransportZ f1OfDrop
  by_cases hdm : d ≤ m
  · rw [ite_eq_left hdm]
    unfold f4NormalTransportDrop
    set k : ℕ := (m - d).toNat
    have hdk : m - (k : ℤ) = d := by omega
    have hWT_eq : ∀ r : ℕ, Set.EqOn
        (f1Piece (f4WeylTransport (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ))) Φ Ψ
          (f1NormalToWeyl (f1ToDrop m P)) 0) r)
        (f1Piece (f1NormalToWeyl (f1ToDrop m P)) r) W_tgt := fun r w hw => by
      unfold f1Piece f4WeylTransport f4WeylInteract
      rw [hΦ0 w hw, hInt0 _ _ r r w, ite_eq_left le_rfl]
    have hEqW : f1WeylToNormal (f4WeylTransport (fun τ => f1NormalToWeyl (f1ToDrop 1 (B τ))) Φ Ψ
          (f1NormalToWeyl (f1ToDrop m P)) 0) k q.1 q.2 =
        f1WeylToNormal (f1NormalToWeyl (f1ToDrop m P)) k q.1 q.2 := by
      unfold f1WeylToNormal f1DropWeylConv
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold f1MultiSum
      refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
      dsimp only
      exact congrArg ((1 / 2 : ℂ) ^ (k - r) * ((f1MultiFact ![a0, a1, k - r - a0 - a1] : ℂ))⁻¹ * ·)
        (s6IterP_congr _ hWtgt (s6IterY_congr _ hWtgt (hWT_eq r)) hq)
    rw [hEqW, (hF1.2.2.1 W_tgt m m (f1ToDrop m P) (f1ToDrop m P) hP_W.2 hP_W.2).2.2.2.2.2.2.1 k q hq]
    unfold f1ToDrop; rw [hdk]
  · rw [ite_eq_right hdm]; exact (hP.1 d (by omega) q (hSub hq)).symm

private theorem contraction_zero (f : ℂ × MPt × H3ModQ → ℂ) (s : ℂ) (μ : MPt) (p : F1PhasePt) :
    h4ContractionPhaseV1 f s 0 μ p = p := by
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    simp [h4ContractionPhaseV1, h4ContractionDisplacementV1]

private theorem given_chart_clock_zero_v1
    (hF1 : T_f_1_local_model_v1) : T_h_3_given_chart_clock_zero_v1 := by
  intro ι O x β u i G R U F hR
  obtain ⟨_,_,_,_,hInvR,hRT,_,hSB,_,_,_,_,_,_,_,hRawF,hRawK,_,_,_,_,
    _,hΩclose₀,_,_,_,_,_,_,_,_,hTestInv,_,_,_,_,hCloseMaps,_⟩ := F.cert
  have hZero : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  have hE : F.Eval ⊆ F.Inv := by
    intro p hp
    have h := (hCloseMaps 0 hZero 0 hΩclose₀).2.2 hp
    change h4ContractionPhaseV1 G.contracted (-1) 0 0 p ∈ F.Test at h
    rw [contraction_zero] at h
    exact hTestInv h
  refine ⟨hE,?_⟩
  intro μ hμ V hVo hVc m
  let Φ := h4ContractionPhaseV1 G.contracted 1
  let Ψ := h4ContractionPhaseV1 G.contracted (-1)
  have hF p : Φ 0 μ p = p := contraction_zero _ _ _ _
  have hK p : Ψ 0 μ p = p := contraction_zero _ _ _ _
  have hR0 (p : F1PhasePt) : f4RevPhi (fun t => Φ t μ) (fun t => Ψ t μ) 0 0 p = p := by
    simp only [f4RevPhi,sub_zero,hF,hK]
  have hMapF : MapsTo (Φ 0 μ) V V := by intro p hp; rwa [hF p]
  have hMapK : MapsTo (Ψ 0 μ) V V := by intro p hp; rwa [hK p]
  constructor
  · intro hVs P hP
    have hRaw := hRawF 0 hZero μ hμ V V m P hVo hVc hVs (hVs.trans hSB)
      hMapF hP
    exact fun d p hp => (hRaw d p hp).trans
      ((s6NormalTransportZ_zero hF1 hVo hVc Subset.rfl (fun q _ => hF q) hP) d p hp)
  · intro hVi P hP
    have hRaw := hRawK 0 hZero μ hμ V V m P hVo hVc hVi (hVi.trans (hInvR.trans hRT))
      hMapK hP
    exact fun d p hp => (hRaw d p hp).trans
      ((s6NormalTransportZ_zero hF1 hVo hVc Subset.rfl (fun q _ => hR0 q) hP) d p hp)
end ClockZero

section SharedClockEdgeZero
open Set
private def T_h_3_given_shared_clock_edge_at_zero_v1 : Prop :=
  ∀ {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (K : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u j)
    (R : ℝ) (U V : Set F1PhasePt)
    (F : H3ActualChartClockV1 G R U) (J : H3ActualChartClockV1 K R V)
    (Vs Vt : Set F1PhasePt) (φ : F1ZSym → F1ZSym) (P₀ : F1PhasePt → F1PhasePt),
    0 < R → IsOpen Vs → f1IsConic Vs → Vs ⊆ J.Inv →
    IsOpen Vt → f1IsConic Vt → Vt ⊆ F.Src →
    f1IsLocalOpMap Vs Vt φ (fun f p => f (P₀ p)) →
    ∀ μ ∈ F.Ω ∩ J.Ω, ∀ m P, f1ZIsAnalytic m Vs P →
      f1ZEqOn Vt (F.L 0 μ (φ (J.K 0 μ P))) (φ P)
open Set

private theorem sz_zero_phase (f : ℂ × MPt × H3ModQ → ℂ) (c : ℂ) (μ : MPt) (p : F1PhasePt) :
    h4ContractionPhaseV1 f c 0 μ p = p := by
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    simp [h4ContractionPhaseV1,h4ContractionDisplacementV1]

private theorem given_shared_clock_edge_at_zero_v1
    (hZero : T_h_3_given_chart_clock_zero_v1) :
    T_h_3_given_shared_clock_edge_at_zero_v1 := by
  intro ι O x β u i j G K R U V F J Vs Vt φ P₀ hR hVos hVcs hVs hVot hVct hVt hφ
    μ hμ m P hP
  have hK := ((hZero K R V J hR).2 μ hμ.2 Vs hVos hVcs m).2 hVs P hP
  have hL := ((hZero G R U F hR).2 μ hμ.1 Vt hVot hVct m).1 hVt (φ P)
    (hφ.2.2.2.2.1 m P hP).1
  have hAt : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  obtain ⟨_,_,_,_,_,_,_,hSB,_,_,_,_,_,_,hOp,_,_⟩ := F.cert
  have hLocal := (hOp 0 hAt μ hμ.1).1 Vt Vt hVot hVct hVt hVot hVct (hVt.trans hSB)
    (by intro p hp; rwa [sz_zero_phase])
  have hComp := hLocal.1 _ _ (hφ.1 _ _ hK)
  exact fun d p hp => (hComp d p hp).trans (hL d p hp)
end SharedClockEdgeZero

section ActualEdgeFromClocks
open Set
private def T_h_3_given_quantized_edge_family_v1 : Prop :=
  ∀ {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι} {x : MPt} {β : P1P1Chart} {u : H3ModQ} {i j : ι}
    (G : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u i)
    (K : H4CentralLabelledSkyGraphV1 O x β.1 β.2 u j)
    (U V X Y T S : Set F1PhasePt)
    (Qi : H4CentralChartQuantizationV1 G.J G.JInv G.d U X)
    (Qj : H4CentralChartQuantizationV1 K.J K.JInv K.d V Y),
    let p₀ := h4ReferenceSkyPhaseV1 0 1
    let ai := h4CentralContactLiftV1 G.J G.d
    let aiInv := h4CentralContactLiftV1 G.JInv (fun y => (G.d (G.JInv y))⁻¹)
    let ajInv := h4CentralContactLiftV1 K.JInv (fun y => (K.d (K.JInv y))⁻¹)
    let Φold := f1ContactSymplect (O.phiY i j) (O.cY i j)
    let Φ := ajInv ∘ Φold ∘ ai
    let φ := Qi.k ∘ O.phiOp i j ∘ Qj.kInv
    IsH3PointAlgebroidV4 Lam O → h3PointSkyDataV4 O x →
    IsOpen X → f1IsConic X → IsOpen Y → f1IsConic Y → Y ⊆ O.UOp j →
    ContinuousOn aiInv X → ContinuousOn ajInv Y →
    IsOpen T → f1IsConic T → T ⊆ U → p₀ ∈ T → ContinuousOn ai T →
    IsOpen S → f1IsConic S → S ⊆ V → p₀ ∈ S →
    ∃ T' S' : Set F1PhasePt,
      IsOpen T' ∧ f1IsConic T' ∧ T' ⊆ T ∧ p₀ ∈ T' ∧
      IsOpen S' ∧ f1IsConic S' ∧ S' ⊆ S ∧ Φ p₀ ∈ S' ∧
      (let g := fun y => p9ToH2Pt (O.phiY i j (h2ToP9Pt y))
       let g' := K.JInv ∘ g ∘ G.J
       let c' := fun y => O.cY i j (h2ToP9Pt (G.J y)) * G.d y / K.d (g' y)
       EqOn (h4CentralContactLiftV1 g' c') Φ T') ∧
      ContinuousOn Φ T' ∧ f1IsSheafLocalOpMap S' T' φ Φ ∧
      ∀ (Xi Xj : Set F1PhasePt), IsOpen Xi → f1IsConic Xi → Xi ⊆ T' →
        IsOpen Xj → f1IsConic Xj → Xj ⊆ S' → MapsTo Φ Xi Xj →
        ∀ (D : Set (ℂ × MPt)) (m : ℤ) (P : ℂ × MPt → F1ZSym),
          f4FamilyIsAnalytic m D Xj P → f4FamilyIsAnalytic m D Xi (fun p => φ (P p))
open Set Filter Metric ProjectiveTwistorEinsteinGerms.DirectionalDerivatives
open scoped Topology Matrix

section Graph

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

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

end Graph

private lemma h4c2_f1PhaseToContact_smul (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private lemma h4c2_f1ContactToPhase_smul (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private lemma h4c2_f1ContactSymplect_smul (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {s : ℂ} (hs : s ≠ 0) :
    f1ContactSymplect Φ c (q.1, s • q.2) =
      ((f1ContactSymplect Φ c q).1, s • (f1ContactSymplect Φ c q).2) := by
  simp only [f1ContactSymplect, h4c2_f1PhaseToContact_smul _ hs, Pi.smul_apply, smul_eq_mul,
    h4c2_f1ContactToPhase_smul]
  congr 1; ring

private theorem base_q_continuous : Continuous h3BaseQ := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_apply 1).comp continuous_fst
  · exact (continuous_apply 2).comp continuous_fst

private theorem compose_local {U V W : Set F1PhasePt} {Φ Ψ Θ : F1PhasePt → F1PhasePt}
    {g h : F1ZSym → F1ZSym} (hMap : MapsTo Ψ W V) (hPhase : EqOn (Φ ∘ Ψ) Θ W)
    (h1 : f1IsLocalOpMap U V g (fun f q => f (Φ q)))
    (h2 : f1IsLocalOpMap V W h (fun f q => f (Ψ q))) :
    f1IsLocalOpMap U W (fun P => h (g P)) (fun f q => f (Θ q)) := by
  refine ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
    fun d q hq => (h2.1 _ _ h1.2.1 d q hq).trans (h2.2.1 d q hq),
    fun P Q d q hq => (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 _ _ d q hq),
    fun c P d q hq => (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c _ d q hq),
    fun m P hP => ⟨(h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).1, fun q hq =>
      ((h2.2.2.2.2.1 m _ (h1.2.2.2.2.1 m P hP).1).2 q hq).trans
        (((h1.2.2.2.2.1 m P hP).2 (Ψ q) (hMap hq)).trans (congrArg _ (hPhase hq)))⟩,
    fun m n P Q hP hQ d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
        (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1 d q hq),
    fun m P hP d q hq =>
      (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
        (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1 d q hq)⟩

private abbrev contactProjection (q : F1PhasePt) : H2ContactPt :=
  p9ToH2Pt (f1PhaseToContact q)

private theorem reference_coordinates (q : H3ModQ) (t : ℂ) :
    h3BaseQ (h4ReferenceSkyPhaseV1 q t) = q := by
  funext k
  fin_cases k <;> rfl

private theorem reference_reconstruct {p : F1PhasePt} (hp : p ∈ h3Lambda0Set) :
    h4ReferenceSkyPhaseV1 (h3BaseQ p) (p.2 0) = p := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · fin_cases k
    · exact hp.1.symm
    · rfl
    · rfl
  · fin_cases k
    · rfl
    · change p.2 0 * 0 = p.2 1
      rw [mul_zero,hp.2.1]
    · change p.2 0 * 0 = p.2 2
      rw [mul_zero,hp.2.2.1]

private theorem graph_skew (hH3 : T_h_3_complete_point_objects_v1)
    {F : ℂ × MPt × H3ModQ → ℂ} {a : ℂ} {μ : MPt}
    {V : Set H3ModQ} {U : Set F1PhasePt}
    (hV : IsOpen V) (hU : IsOpen U) (hUc : f1IsConic U) (hUs : U ⊆ f1ConicSector)
    (hF : ∀ q ∈ V, AnalyticAt ℂ F (a,μ,q)) (hQ : ∀ z ∈ U, h3BaseQ z ∈ V) :
    let B := h3FlattenGen (fun q => -h4ContractionSpeedV1 F (a,μ,q))
    f1ZIsAnalytic 1 U B ∧ f1ZEqOn U (f1ZAdjoint 1 B) (f1ZSmul (-1) B) := by
  let f := fun q : H3ModQ => F (a,μ,q)
  let g := fun q : H3ModQ => -h4ContractionSpeedV1 F (a,μ,q)
  let fill := fun q : H3ModQ => (a,μ,q)
  have hfill (q : H3ModQ) : AnalyticAt ℂ fill q :=
    analyticAt_const.prod (analyticAt_const.prod analyticAt_id)
  have hf : AnalyticOnNhd ℂ f V := fun q hq =>
    AnalyticAt.comp (f := fill) (g := F) (hF q hq) (hfill q)
  have hg : AnalyticOnNhd ℂ g V := fun q hq =>
    AnalyticAt.comp (f := fill) (g := fun z => -h4ContractionSpeedV1 F z)
      ((analyticAt_directional (hF q hq) (1,0,0)).neg) (hfill q)
  have h := hH3.2.2.2.2.2.2.1.1 V f g U hV hU hUc hUs hf hg hQ
  exact ⟨h.2.2.1,h.2.2.2.1⟩

private theorem skew_sub (hH3 : T_h_3_complete_point_objects_v1)
    {U : Set F1PhasePt} (hU : IsOpen U) (hUc : f1IsConic U) (hUs : U ⊆ f1ConicSector)
    {B C : F1ZSym} (hB : f1ZIsAnalytic 1 U B) (hC : f1ZIsAnalytic 1 U C)
    (hBs : f1ZEqOn U (f1ZAdjoint 1 B) (f1ZSmul (-1) B))
    (hCs : f1ZEqOn U (f1ZAdjoint 1 C) (f1ZSmul (-1) C)) :
    f1ZIsAnalytic 1 U (f1ZSub B C) ∧
      f1ZEqOn U (f1ZAdjoint 1 (f1ZSub B C)) (f1ZSmul (-1) (f1ZSub B C)) := by
  have hid : f1IsLocalOpMap U U id id :=
    ⟨fun _ _ h => h,fun _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,
      fun _ _ h => ⟨h,fun _ _ => rfl⟩,fun _ _ _ _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩
  have hz := hH3.2.2.2.2.2.2.1.1 univ (fun _ => 0) (fun _ => 0) U isOpen_univ
    hU hUc hUs analyticOnNhd_const analyticOnNhd_const (fun _ _ => mem_univ _)
  have hz0 : h3FlattenGen (fun _ => 0) = f1ZZero := by
    funext d y t
    simp [h3FlattenGen,f1OfDrop,f1DropQ0,f1ZZero]
  have ha := hz.2.2.1
  have hs := hz.2.2.2.1
  rw [hz0] at ha hs
  have h := hH3.2.2.2.2.2.2.1.2 U id id id id id id B C f1ZZero hU hUc hUs
    hid hid hid (fun _ _ h => h) (fun _ _ h => h) hB hBs hC hCs ha hs
  have hEq : h3FlattenedGen id (h3FlattenedComp id id id) B C f1ZZero = f1ZSub B C := by
    funext d y t
    simp [h3FlattenedGen,h3FlattenedComp,f1ZSub,f1ZAdd,f1ZZero]
  exact hEq ▸ ⟨h.1,h.2.1⟩

private theorem skew_image {U W : Set F1PhasePt} {φ : F1ZSym → F1ZSym}
    {F : (F1PhasePt → ℂ) → F1PhasePt → ℂ} (hm : f1IsLocalOpMap U W φ F)
    {B : F1ZSym} (hB : f1ZIsAnalytic 1 U B)
    (hS : f1ZEqOn U (f1ZAdjoint 1 B) (f1ZSmul (-1) B)) :
    f1ZEqOn W (f1ZAdjoint 1 (φ B)) (f1ZSmul (-1) (φ B)) := by
  intro d p hp
  rw [← hm.2.2.2.2.2.2 1 B hB d p hp,hm.1 _ _ hS d p hp,hm.2.2.2.1 (-1) B d p hp]

private theorem restrict_analytic_symbol {m : ℤ} {X Y : Set F1PhasePt} {P : F1ZSym}
    (hY : IsOpen Y) (hYc : f1IsConic Y) (hYX : Y ⊆ X)
    (hP : f1ZIsAnalytic m X P) : f1ZIsAnalytic m Y P := by
  refine ⟨fun d hd p hp => hP.1 d hd p (hYX hp),hY,hYc,?_,?_⟩
  · intro r
    exact ⟨(hP.2.2.2.1 r).1.mono hYX,fun p hp c hc => (hP.2.2.2.1 r).2 p (hYX hp) c hc⟩
  · exact fun K hK hKY => hP.2.2.2.2 K hK (hKY.trans hYX)

private theorem zero_phase (f : ℂ × MPt × H3ModQ → ℂ) (c : ℂ) (μ : MPt) (p : F1PhasePt) :
    h4ContractionPhaseV1 f c 0 μ p = p := by
  apply Prod.ext <;> ext i <;> fin_cases i <;>
    simp [h4ContractionPhaseV1,h4ContractionDisplacementV1]

theorem S_h_3_actual_edge_from_shared_clocks_v3_point_v4_v1
    (hGeom : T_h_3_given_sky_graphs_tangent_generator_v1_point_v4)
    (hFixedRay : T_h_3_given_quantized_edge_family_marked_ray_v1_point_v4)
    (hDerivative : T_h_3_given_chart_clock_edge_derivative_v2)
    (hH3 : T_h_3_complete_point_objects_v1)
    (hF1 : T_f_1_local_model_v1) :
    T_h_3_actual_edge_from_shared_clocks_v3_point_v4 := by
  have hFixed : T_h_3_given_quantized_edge_family_v1 := fun G K U V X Y T S Qi Qj
      hO hL hX hXc hY hYc hYs hAiI hAjI hT hTc hTU hpT hAi hS hSc hSV hpS => by
    obtain ⟨T',S',h1,h2,h3,h4,h5,h6,h7,h8,h9,_hRay,h10,h11,h12⟩ :=
      hFixedRay G K U V X Y T S Qi Qj hO hL hX hXc hY hYc hYs hAiI hAjI hT hTc hTU hpT hAi hS hSc hSV hpS
    exact ⟨T',S',h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  have hZero : T_h_3_given_shared_clock_edge_at_zero_v1 :=
    given_shared_clock_edge_at_zero_v1 (given_chart_clock_zero_v1 hF1)
  intro ι Lam O x β u i j G K R U V X Y Uc Vc Qi Qj F J Θ₀ E₀ N A p₀ ai aiInv ajInv g g' c' P φ Φi Ψj Bi Bj ψ Δ
    hO hLocal hR hUc hVc hU hV hX hXc hY hYc hYj hAi hAiI hAjI hKq hΘ₀ hΘ₀0 hE₀ hE₀c hE₀0 hNo hNc hN0 hNI
  obtain ⟨hΩi,hΩi0,_,hSi,_,_,hTSi,hSBi,hBUi,_,_,_,_,_,hOi,_,_,_,_,_,_,_⟩ := F.cert
  obtain ⟨_,_,_,_,hIR,hRT,hTSj,hSBj,hBUj,_,_,_,_,_,hOj,_,_,_,_,_,_,_⟩ := J.cert
  obtain ⟨Ωj,Mid,Test,Eval,hΩj,hΩj0,hΩjΩ,_,_,_,hMR,_,_,_,_,hTN,hEv,hEvc,hEv0,hEM,hMaps,_,hRevD⟩ :=
    J.local_cert N hNo hNc hN0 hNI
  have hSrcU := hSBi.trans (hBUi.trans hUc)
  have hTgtU := hTSi.trans hSrcU
  have hBigU := hBUi.trans hUc
  have hInvV := hIR.trans (hRT.trans (hTSj.trans (hSBj.trans (hBUj.trans hVc))))
  have hEvV := hEM.trans (hMR.trans (hRT.trans (hTSj.trans (hSBj.trans (hBUj.trans hVc)))))
  obtain ⟨hSio,hSic,hSip⟩ := hSi F.Src (by simp)
  obtain ⟨hTio,hTic,hTip⟩ := hSi F.Tgt (by simp)
  obtain ⟨Ti,Sj,hTi,hTic',hTiS,hTip',hSjo,hSjc,hSjE,hP₀,hEq,hPcont,hφ,hFam⟩ :=
    hFixed G K U V X Y F.Src Eval Qi Qj hO hLocal hX hXc hY hYc hYj hAiI hAjI
      hSio hSic hSrcU hSip (hAi.mono hSrcU) hEv hEvc hEvV hEv0
  let Xi := Ti ∩ P ⁻¹' Sj
  have hXi : IsOpen Xi := hPcont.isOpen_inter_preimage hTi hSjo
  have hXic : f1IsConic Xi := by
    intro p hp s hs
    have hΦ {z : F1PhasePt} : P (z.1,s • z.2) = ((P z).1,s • (P z).2) := by
      change h4CentralContactLiftV1 K.JInv (fun y => (K.d (K.JInv y))⁻¹)
        (f1ContactSymplect (O.phiY i j) (O.cY i j) (h4CentralContactLiftV1 G.J G.d (z.1,s • z.2))) = _
      simp only [h4CentralContactLiftV1,h4c2_f1ContactSymplect_smul _ _ _ hs,P,ai,ajInv,Function.comp_apply]
    exact ⟨hTic' p hp.1 s hs,by change P (p.1,s • p.2) ∈ Sj; rw [hΦ]; exact hSjc _ hp.2 s hs⟩
  have hXiS : Xi ⊆ F.Src := inter_subset_left.trans hTiS
  have hpXi : p₀ ∈ Xi := ⟨hTip',hP₀⟩
  have hXiMap : MapsTo P Xi Sj := fun _ hp => hp.2
  have hLocalφ := hφ Sj Xi hSjo hSjc Subset.rfl hXi hXic inter_subset_left hXiMap
  have hFamφ := hFam Xi Sj hXi hXic inter_subset_left hSjo hSjc Subset.rfl hXiMap
  have hi := (G.visible x G.center_W u G.center_old).1
  have hj := (K.visible x K.center_W u K.center_old).1
  obtain ⟨D,Ω,Vq,C,hD,hDR,hΩ,hΩ0,hVq,hVq0,hVqG,_,_,_,_,_,_,_,_,_,_,hPath,hFa,hKa,hRead⟩ :=
    hGeom hO hi hj G K R (zero_lt_one.trans hR)
  let Ωseed := Θ₀ ∩ Ω ∩ F.Ω ∩ Ωj
  let Wseed := (E₀ ∩ F.Tgt) ∩ h3BaseQ ⁻¹' Vq
  have hΩseed : IsOpen Ωseed := ((hΘ₀.inter hΩ).inter hΩi).inter hΩj
  have hΩseed0 : (0 : MPt) ∈ Ωseed := ⟨⟨⟨hΘ₀0,hΩ0⟩,hΩi0⟩,hΩj0⟩
  have hWseed : IsOpen Wseed := (hE₀.inter hTio).inter (hVq.preimage base_q_continuous)
  have hWseedc : f1IsConic Wseed := fun p hp s hs => ⟨⟨hE₀c p hp.1.1 s hs,hTic p hp.1.2 s hs⟩,hp.2⟩
  have hpq : h3BaseQ p₀ = 0 := by funext k; fin_cases k <;> rfl
  have hpWseed : p₀ ∈ Wseed := ⟨⟨hE₀0,hTip⟩,by change h3BaseQ p₀ ∈ Vq; rw [hpq]; exact hVq0⟩
  have h0D : (0 : ℂ) ∈ D := hDR (mem_closedBall_self (zero_lt_one.trans hR).le)
  have hCont : ContinuousOn (fun p : ℂ × MPt × F1PhasePt => Φi p.1 p.2.1 p.2.2)
      (D ×ˢ Ωseed ×ˢ Wseed) := by
    apply AnalyticOnNhd.continuousOn (𝕜 := ℂ)
    intro p hp
    have hq : h3BaseQ p.2.2 ∈ G.VNew := hVqG hp.2.2.2
    exact phase_analytic (hFa _ ⟨hp.1,hp.2.1.1.1.2,hq⟩)
      (hFa _ ⟨h0D,hp.2.1.1.1.2,hq⟩) 1
  have hSeed (a : ℂ) (ha : a ∈ closedBall (0 : ℂ) R) : Φi a 0 p₀ ∈ Xi := by
    have hId : Φi a 0 p₀ = p₀ := phase_fixed_core 1 G.open_new (hpq.symm ▸ G.center_new)
      (hFa _ ⟨hDR ha,hΩ0,hpq.symm ▸ G.center_new⟩)
      (hFa _ ⟨h0D,hΩ0,hpq.symm ▸ G.center_new⟩) (by simp [H4CentralLabelledSkyGraphV1.contracted])
    rwa [hId]
  obtain ⟨Θ,W,hΘ,hΘ0,hΘs,hW,hWc,hWp,hWs,hWMap⟩ :=
    phase_shrink hD (isCompact_closedBall _ _) hDR hΩseed hΩseed0
      hWseed hWseedc hpWseed hXi hXic hCont (phase_scale G.contracted 1) hSeed
  have hΘi : Θ ⊆ F.Ω := fun _ h => (hΘs h).1.2
  have hΘj : Θ ⊆ Ωj := fun _ h => (hΘs h).2
  have hΘΩ : Θ ⊆ Ω := fun _ h => (hΘs h).1.1.2
  have hWT : W ⊆ F.Tgt := fun _ h => (hWs h).1.2
  have hWB := hWT.trans (hTSi.trans hSBi)
  have hWU := hWT.trans hTgtU
  have hAC : A ⊆ closedBall (0 : ℂ) R := ball_subset_closedBall
  have hPhaseMap (a : ℂ) (ha : a ∈ A) (μ : MPt) (hμ : μ ∈ Θ) :
      MapsTo (Φi a μ) W Xi := hWMap a (hAC ha) μ hμ
  have hMapJ (a : ℂ) (ha : a ∈ A) (μ : MPt) (hμ : μ ∈ Θ) :
      MapsTo (Ψj a μ) Sj N := fun _ hp =>
    hTN ((hMaps a ha μ (hΘj hμ)).2.2 (hSjE hp))
  have hSjT := hSjE.trans (hEM.trans (hMR.trans hRT))
  obtain ⟨hFamψ,hFamΔ,hDψ⟩ := hDerivative G K R Uc Vc F J Θ Xi Sj W N P φ hΘ hΘi (hΘj.trans hΩjΩ)
    hXi hXic hXiS hSjo hSjc hSjT hNo hNc hNI hW hWc hWB hPhaseMap hMapJ
      (fun a ha μ hμ m P hP q hq d => hRevD a ha μ (hΘj hμ) m P hP q (hSjE hq) d)
      hLocalφ hFamφ
  have hZeroA : (0 : ℂ) ∈ A := mem_ball_self (zero_lt_one.trans hR)
  have hWX : W ⊆ Xi := by
    intro p hp
    have hp' := hPhaseMap 0 hZeroA 0 hΘ0 hp
    simpa only [Φi,zero_phase] using hp'
  have hSjN : Sj ⊆ N := by
    intro p hp
    have hp' := hMapJ 0 hZeroA 0 hΘ0 hp
    simpa only [Ψj,zero_phase] using hp'
  have hPhi0 : f1IsLocalOpMap N W φ (fun f p => f (P p)) := by
    have hRestrict := fun m P => @restrict_analytic_symbol m N Sj P hSjo hSjc hSjN
    refine ⟨fun P Q hPQ d p hp => hLocalφ.1 P Q (fun n q hq => hPQ n q (hSjN hq)) d p (hWX hp),
      fun d p hp => hLocalφ.2.1 d p (hWX hp),
      fun P Q d p hp => hLocalφ.2.2.1 P Q d p (hWX hp),
      fun c P d p hp => hLocalφ.2.2.2.1 c P d p (hWX hp),?_,?_,?_⟩
    · intro m Q hQ
      obtain ⟨hAna,hPrincipal⟩ := hLocalφ.2.2.2.2.1 m Q (hRestrict m Q hQ)
      exact ⟨restrict_analytic_symbol hW hWc hWX hAna,fun p hp => hPrincipal p (hWX hp)⟩
    · intro m n P Q hP hQ d p hp
      exact hLocalφ.2.2.2.2.2.1 m n P Q (hRestrict m P hP) (hRestrict n Q hQ) d p (hWX hp)
    · intro m Q hQ d p hp
      exact hLocalφ.2.2.2.2.2.2 m Q (hRestrict m Q hQ) d p (hWX hp)
  have hInit (μ : MPt) (hμ : μ ∈ Θ) (m : ℤ) (Q : F1ZSym) (hQ : f1ZIsAnalytic m N Q) :
      f1ZEqOn W (ψ 0 μ Q) (φ Q) :=
    hZero G K R Uc Vc F J N W φ P (zero_lt_one.trans hR) hNo hNc hNI hW hWc (hWX.trans hXiS)
      hPhi0 μ ⟨hΘi hμ,hΩjΩ (hΘj hμ)⟩ m Q hQ
  refine ⟨Θ,W,hΘ,hΘ0,fun _ h => (hΘs h).1.1.1,hW,hWc,hWp,fun _ h => (hWs h).1.1,hWT,
    hWU.trans hU,hFamψ,hFamΔ,hDψ,hPhi0,hInit,?_⟩
  intro a ha μ hμ
  have hL := (hOi a ha μ (hΘi hμ)).1 Xi W hXi hXic hXiS hW hWc hWB (hPhaseMap a ha μ hμ)
  have hK := (hOj a ha μ (hΩjΩ (hΘj hμ))).2 N Sj hNo hNc hNI hSjo hSjc hSjT (hMapJ a ha μ hμ)
  have hMid := compose_local (g := J.K a μ) (h := φ) (Φ := Ψj a μ) (Ψ := P) (Θ := Ψj a μ ∘ P)
    hXiMap (fun _ _ => rfl) hK hLocalφ
  have hψ : f1IsLocalOpMap N W (ψ a μ) (fun f p => f (Ψj a μ (P (Φi a μ p)))) :=
    compose_local (g := φ ∘ J.K a μ) (h := F.L a μ) (Φ := Ψj a μ ∘ P) (Ψ := Φi a μ)
      (Θ := Ψj a μ ∘ P ∘ Φi a μ) (hPhaseMap a ha μ hμ) (fun _ _ => rfl) hMid hL
  have hd := hDR (hAC ha)
  have hBi := graph_skew hH3 G.open_new hW hWc (hWU.trans hU)
    (fun q hq => hFa (a,μ,q) ⟨hd,hΘΩ hμ,hq⟩) (fun _ hp => hVqG (hWs hp).2)
  have hBj := graph_skew hH3 K.open_new hNo hNc (hNI.trans (hInvV.trans hV))
    (fun q hq => hKa (a,μ,q) ⟨hd,hΘΩ hμ,hq⟩) (fun q hq => hKq q (hNI hq))
  have hPush := hψ.2.2.2.2.1 1 (Bj a μ) hBj.1
  have hSkew := skew_sub hH3 hW hWc (hWU.trans hU) hBi.1 hPush.1 hBi.2 (skew_image hψ hBj.1 hBj.2)
  have hAt (p : F1PhasePt) (hp : p ∈ W) :=
    hRead a hd μ (hΘΩ hμ) (h3BaseQ p) (hWs hp).2
  have hContact (p : F1PhasePt) (hp : p ∈ W) :
      h4CentralContactLiftV1 g' c' (Φi a μ p) = P (Φi a μ p) :=
    hEq (hPhaseMap a ha μ hμ hp).1
  refine ⟨hψ,⟨hSkew.1,hSkew.2,?_⟩,?_⟩
  · intro p hp
    change f1Principal 1 (Bi a μ) p - f1Principal 1 (ψ a μ (Bj a μ)) p = 0
    rw [hPush.2 p hp.1]
    change f1Principal 1 (Bi a μ) p -
      f1Principal 1 (Bj a μ) (Ψj a μ (P (Φi a μ p))) = 0
    rw [← hContact p hp.1]
    have he := (hAt p hp.1).2.2.2.2.2.2 (p.2 0) hp.2.2.2.2
    have hVan := he.2.2.2.2.2
    rwa [reference_reconstruct hp.2] at hVan
  · intro p hp
    have h := hAt p hp.1
    have he := h.2.2.2.2.2.2 (p.2 0) hp.2.2.2.2
    have hAxis := he.2.2.2.1
    rw [reference_reconstruct hp.2] at hAxis
    refine ⟨h.2.2.2.1,h.2.2.2.2.1,he.1,?_⟩
    rw [← hContact p hp.1]
    exact hAxis
end ActualEdgeFromClocks

end ProjectiveTwistorEinsteinGerms.Cards
