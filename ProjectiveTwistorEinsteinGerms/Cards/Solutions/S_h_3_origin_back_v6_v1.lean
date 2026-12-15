module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_back_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_inverse_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_f_1_local_model_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_lift_liouville_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_literal_roundtrip_unit_joint_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_old_transport_from_actual_f8_normalization_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix BigOperators

private lemma s34c_SL_mono {Ds Dt Ds' Dt' : Set F1PhasePt} {φ : F1ZSym → F1ZSym}
    {Φ : F1PhasePt → F1PhasePt} (h : f1IsSheafLocalOpMap Ds Dt φ Φ) (hs : Ds' ⊆ Ds) (ht : Dt' ⊆ Dt) :
    f1IsSheafLocalOpMap Ds' Dt' φ Φ :=
  fun Vs Vt a b c d e f g => h Vs Vt a b (c.trans hs) d e (f.trans ht) g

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

private lemma literalRoundtrip_family_congr
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {P Q : E → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω U P) (hEq : ∀ s ∈ Ω, f1ZEqOn U (P s) (Q s)) :
    f4FamilyIsAnalytic m Ω U Q := by
  rcases hP with ⟨⟨hΩ, hUo, hUc, hFil, hPieces⟩, hGev⟩
  refine ⟨⟨hΩ, hUo, hUc, fun p hp d hd q hq => by rw [← hEq p hp d q hq]; exact hFil p hp d hd q hq,
    fun r => ⟨fun x hx => ((hPieces r).1 x hx).congr
        (Filter.eventually_of_mem ((hΩ.prod hUo).mem_nhds hx) fun z hz => hEq z.1 hz.1 _ z.2 hz.2),
      fun p hp q hq c hc => by
        simp only [f1ZPiece]
        rw [← hEq p hp _ (q.1, c • q.2) (hUc q hq c hc), ← hEq p hp _ q hq]
        exact (hPieces r).2 p hp q hq c hc⟩⟩,
    fun S K hSc hS hKc hK => by
      obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hGev S K hSc hS hKc hK
      exact ⟨M, A_bd, hM, hA_pos, fun p hp => ⟨hM, hA_pos, fun r q hq => by
        simpa only [f1ToDrop, ← hEq p (hS hp) _ q (hK hq)] using (hBd p hp).2.2 r q hq⟩⟩⟩

private lemma h3ng_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω : Set E} {U : Set F1PhasePt} {A : F1ZSym}
    (hΩ : IsOpen Ω) (hA : f1ZIsAnalytic m U A) : f4FamilyIsAnalytic m Ω U (fun _ => A) :=
  ⟨⟨hΩ, hA.2.1, hA.2.2.1, fun _ _ => hA.1, fun r =>
    ⟨fun x hx => ((hA.2.2.2.1 r).1 x.2 hx.2).comp analyticAt_snd, fun _ _ => (hA.2.2.2.1 r).2⟩⟩,
   fun S K _ _ hKc hKu => by
     obtain ⟨M, A0, hG⟩ := hA.2.2.2.2 K hKc hKu
     exact ⟨M, A0, hG.1, hG.2.1, fun _ _ => hG⟩⟩

private lemma h3ng_ball {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Ω : Set F} {μ : F} {y : P9Pt}
    {Φ Ψ : F → P9Pt → P9Pt} {c : F → P9Pt → ℂ}
    (hΩ : IsOpen Ω) (hμ : μ ∈ Ω)
    (h : (∀ᶠ t : F × P9Pt in 𝓝 (μ,y),
            AnalyticAt ℂ (fun z : F × P9Pt => Φ z.1 z.2) t ∧
            AnalyticAt ℂ (fun z : F × P9Pt => c z.1 z.2) t ∧
            c t.1 t.2 ≠ 0 ∧ Ψ t.1 (Φ t.1 t.2) = t.2 ∧
            ∀ v, p81ContactForm (Φ t.1 t.2) (fderiv ℂ (Φ t.1) t.2 v) =
              c t.1 t.2 * p81ContactForm t.2 v) ∧
          (∀ᶠ t : F × P9Pt in 𝓝 (μ,Φ μ y),
            AnalyticAt ℂ (fun z : F × P9Pt => Ψ z.1 z.2) t ∧ Φ t.1 (Ψ t.1 t.2) = t.2)) :
        ∃ (B : Set F) (r : ℝ),
          IsOpen B ∧ μ ∈ B ∧ B ⊆ Ω ∧ 0 < r ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => Φ x.1 x.2) (B ×ˢ Metric.ball y r) ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => Ψ x.1 x.2) (B ×ˢ Metric.ball (Φ μ y) r) ∧
          AnalyticOnNhd ℂ (fun x : F × P9Pt => c x.1 x.2) (B ×ˢ Metric.ball y r) ∧
          c μ y ≠ 0 ∧
          (∀ ν ∈ B, ∀ w ∈ Metric.ball y r, ∀ v : P9Pt,
            p81ContactForm (Φ ν w) (fderiv ℂ (Φ ν) w v) = c ν w * p81ContactForm w v) ∧
          (∀ᶠ x : F × P9Pt in 𝓝 (μ, y), Ψ x.1 (Φ x.1 x.2) = x.2) ∧
          (∀ᶠ x : F × P9Pt in 𝓝 (μ, Φ μ y), Φ x.1 (Ψ x.1 x.2) = x.2) := by
  obtain ⟨A,hA,U,hU,ha⟩ := mem_nhds_prod_iff.mp h.1
  obtain ⟨C,hC,V,hV,hc⟩ := mem_nhds_prod_iff.mp h.2
  obtain ⟨B,hB,hBo,hμB⟩ := mem_nhds_iff.mp (inter_mem (hΩ.mem_nhds hμ) (inter_mem hA hC))
  obtain ⟨r,hr,hur⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨s,hs,hvs⟩ := Metric.mem_nhds_iff.mp hV
  have hu := (Metric.ball_subset_ball (min_le_left r s)).trans hur
  have hv := (Metric.ball_subset_ball (min_le_right r s)).trans hvs
  exact ⟨B,min r s,hBo,hμB,fun _ hb => (hB hb).1,lt_min hr hs,
    fun t ht => (@ha t ⟨(hB ht.1).2.1,hu ht.2⟩).1,
    fun t ht => (@hc t ⟨(hB ht.1).2.2,hv ht.2⟩).1,
    fun t ht => (@ha t ⟨(hB ht.1).2.1,hu ht.2⟩).2.1,
    h.1.self_of_nhds.2.2.1,
    fun ν hν w hw => (@ha (ν,w) ⟨(hB hν).2.1,hu hw⟩).2.2.2.2,
    h.1.mono fun _ ht => ht.2.2.2.1, h.2.mono fun _ ht => ht.2⟩

private theorem h4Rpa_lift_analytic (u : P9Pt × ℂ) :
    AnalyticAt ℂ (fun z : P9Pt × ℂ => f1ContactToPhase z.1 z.2) u := by
  have hy (i : Fin 5) : AnalyticAt ℂ (fun z : P9Pt × ℂ => z.1 i) u :=
    ((ContinuousLinearMap.proj i : P9Pt →L[ℂ] ℂ).analyticAt u.1).comp analyticAt_fst
  have ht : AnalyticAt ℂ (fun z : P9Pt × ℂ => z.2) u := analyticAt_snd
  unfold f1ContactToPhase
  refine (AnalyticAt.pi fun i => ?_).prod (AnalyticAt.pi fun i => ?_)
  · fin_cases i
    · exact hy 0
    · exact hy 1
    · exact hy 4
  · fin_cases i
    · exact ht
    · exact ht.mul (hy 2)
    · exact ht.mul (hy 3)

private theorem h4Rpa_project_analytic (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
    AnalyticAt ℂ f1PhaseToContact q := by
  have hy (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.1 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).analyticAt q.1).comp analyticAt_fst
  have hp (i : Fin 3) : AnalyticAt ℂ (fun z : F1PhasePt => z.2 i) q :=
    ((ContinuousLinearMap.proj i : F1Coord →L[ℂ] ℂ).analyticAt q.2).comp analyticAt_snd
  unfold f1PhaseToContact
  refine AnalyticAt.pi fun i => ?_
  fin_cases i
  · exact hy 0
  · exact hy 1
  · exact (hp 1).div (hp 0) hq
  · exact (hp 2).div (hp 0) hq
  · exact hy 2

private theorem h3pos_hom (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) (t : ℂ) (ht : t ≠ 0) :
    f1ContactSymplect Φ c (q.1, t • q.2) =
      ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2) := by
  have hp : f1PhaseToContact (q.1, t • q.2) = f1PhaseToContact q := by
    funext i
    fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]
  refine Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, hp]) (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, hp, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem h3pos_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {A : Set E} {U W : Set F1PhasePt} {Q : E → F1ZSym}
    (ho : IsOpen W) (hc : f1IsConic W) (hs : W ⊆ U)
    (h : f4FamilyIsAnalytic m A U Q) : f4FamilyIsAnalytic m A W Q :=
  ⟨⟨h.1.1, ho, hc, fun p hp d hd q hq => h.1.2.2.2.1 p hp d hd q (hs hq),
    fun r => ⟨(h.1.2.2.2.2 r).1.mono (Set.prod_mono Subset.rfl hs),
      fun p hp q hq => (h.1.2.2.2.2 r).2 p hp q (hs hq)⟩⟩,
    fun S K hSc hS hKc hK => h.2 S K hSc hS hKc (hK.trans hs)⟩

private lemma phaseJoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : E → P9Pt → P9Pt) (c : E → P9Pt → ℂ)
    (b : E) (q : F1PhasePt) (ht : q ∈ f1ConicSector)
    (hΦ : AnalyticAt ℂ (fun x : E × P9Pt => Φ x.1 x.2) (b,f1PhaseToContact q))
    (hc : AnalyticAt ℂ (fun x : E × P9Pt => c x.1 x.2) (b,f1PhaseToContact q))
    (hn : c b (f1PhaseToContact q) ≠ 0) :
    AnalyticAt ℂ (fun u : E × F1PhasePt => f1ContactSymplect (Φ u.1) (c u.1) u.2) (b,q) := by
  let P := fun v : E × F1PhasePt => (v.1, f1PhaseToContact v.2)
  have hP : AnalyticAt ℂ P (b,q) :=
    analyticAt_fst.prod ((h4Rpa_project_analytic q (show q.2 0 ≠ 0 from ht)).comp
      (f := fun u : E × F1PhasePt => u.2) (x := (b,q)) analyticAt_snd)
  have hY : AnalyticAt ℂ (fun v => Φ v.1 (f1PhaseToContact v.2)) (b,q) :=
    hΦ.comp_of_eq hP rfl
  have hM : AnalyticAt ℂ (fun v => c v.1 (f1PhaseToContact v.2)) (b,q) :=
    hc.comp_of_eq hP rfl
  have hMomentum : AnalyticAt ℂ (fun v : E × F1PhasePt => v.2.2 0) (b,q) :=
    (((ContinuousLinearMap.proj 0 : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
      (ContinuousLinearMap.snd ℂ E F1PhasePt)).analyticAt (b,q)
  exact (h4Rpa_lift_analytic _).comp (hY.prod ((hM.inv hn).mul hMomentum))

/-- Pass through the model passive space by projection and zero section.
The two windows are kept fixed through both pullbacks. -/
private lemma allOrders
    (coord : T_9_12_coordinate_to_family_transport_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (A : Set E) (S T : Set F1PhasePt)
    (Φ Ψ : E → P9Pt → P9Pt) (c : E → P9Pt → ℂ)
    (K : E → F1ZSym → F1ZSym) :
    let f := fun μ => f1ContactSymplect (Φ μ) (c μ)
    IsOpen A → IsOpen S → f1IsConic S → S ⊆ f1ConicSector →
    IsOpen T → f1IsConic T → T ⊆ f1ConicSector →
    ContinuousOn (fun z : E × F1PhasePt => f z.1 z.2) (A ×ˢ T) →
    (∀ μ ∈ A, MapsTo (f μ) T S) →
    (∀ μ ∈ A, f1IsSheafLocalOpMap S T (K μ) (f μ)) →
    (∀ l : Fin 3, f4FamilyIsAnalytic 0 A T (fun μ => K μ (f1ZCoordY l))) →
    (∀ μ ∈ A, ∀ z ∈ T,
      let y := f1PhaseToContact z
      ∃ (B : Set E) (r : ℝ),
        IsOpen B ∧ μ ∈ B ∧ B ⊆ A ∧ 0 < r ∧
        AnalyticOnNhd ℂ (fun x : E × P9Pt => Φ x.1 x.2) (B ×ˢ Metric.ball y r) ∧
        AnalyticOnNhd ℂ (fun x : E × P9Pt => Ψ x.1 x.2) (B ×ˢ Metric.ball (Φ μ y) r) ∧
        AnalyticOnNhd ℂ (fun x : E × P9Pt => c x.1 x.2) (B ×ˢ Metric.ball y r) ∧
        c μ y ≠ 0 ∧
        (∀ ν ∈ B, ∀ w ∈ Metric.ball y r, ∀ v : P9Pt,
          p81ContactForm (Φ ν w) (fderiv ℂ (Φ ν) w v) = c ν w * p81ContactForm w v) ∧
        (∀ᶠ x : E × P9Pt in 𝓝 (μ,y), Ψ x.1 (Φ x.1 x.2) = x.2) ∧
        (∀ᶠ x : E × P9Pt in 𝓝 (μ,Φ μ y), Φ x.1 (Ψ x.1 x.2) = x.2)) →
    H4JointAnalyticOpTransportV1 A S T K := by
  intro f hA hS hSc hSs hT hTc hTs hf hmap hsheaf hcoord hcontact m Q hQ
  let n := Module.finrank ℂ E
  let e : E ≃L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
  let a := fun t : H1PassiveParameterV1 n => e.symm t.1
  let j := fun u : E => ((e u, (0 : ℂ)) : H1PassiveParameterV1 n)
  have hj : AnalyticOnNhd ℂ j A := fun u _ => (e.analyticAt u).prod analyticAt_const
  have haj (u : E) : a (j u) = u := e.symm_apply_apply u
  let A' := a ⁻¹' A
  have hA' : IsOpen A' := hA.preimage (e.symm.continuous.comp continuous_fst)
  have hm : MapsTo j A A' := fun u hu => show a (j u) ∈ A by rwa [haj]
  have ha : AnalyticOnNhd ℂ a A' := fun _ _ => (e.symm.analyticAt _).comp analyticAt_fst
  have ham : MapsTo a A' A := fun _ ht => ht
  have hEdge : h912ForwardEdgeV1 A' S T (fun t => f (a t)) (fun t => K (a t)) := by
    refine coord.2.1 A' S T (fun t => Φ (a t)) (fun t => Ψ (a t))
      (fun t => c (a t)) (fun t => K (a t)) hA' hS hSc hSs hT hTc hTs ?_ ?_
      (fun _ _ z _ => h3pos_hom _ _ z) (fun _ ht => hmap _ (ham ht))
      (fun _ ht => hsheaf _ (ham ht)) (fun l => coord.1 a A' A T 0
        (fun ν => K ν (f1ZCoordY l)) hA' ha ham (hcoord l))
    · intro t ht z hz
      obtain ⟨G, r, hG, hg, _, hr, hΦ, hΨ, hc, hn, hform, hl, hr'⟩ :=
        hcontact (a t) (ham ht) z hz
      let g := fun x : H1PassiveParameterV1 n × P9Pt => (a x.1, x.2)
      have hg' (x : H1PassiveParameterV1 n × P9Pt) (hx : x.1 ∈ A') :
          AnalyticAt ℂ g x := ((ha x.1 hx).comp analyticAt_fst).prod analyticAt_snd
      exact ⟨A' ∩ a ⁻¹' G, r, ha.continuousOn.isOpen_inter_preimage hA' hG,
        ⟨ht,hg⟩, inter_subset_left, hr,
        fun x hx => (hΦ (g x) ⟨hx.1.2,hx.2⟩).comp (f := g) (hg' x hx.1.1),
        fun x hx => (hΨ (g x) ⟨hx.1.2,hx.2⟩).comp (f := g) (hg' x hx.1.1),
        fun x hx => (hc (g x) ⟨hx.1.2,hx.2⟩).comp (f := g) (hg' x hx.1.1), hn,
        fun u hu => hform (a u) hu.2,
        (hg' (t,f1PhaseToContact z) ht).continuousAt.tendsto.eventually hl,
        (hg' (t,Φ (a t) (f1PhaseToContact z)) ht).continuousAt.tendsto.eventually hr'⟩
    · exact hf.comp (f := fun z : H1PassiveParameterV1 n × F1PhasePt => (a z.1, z.2))
        ((ha.continuousOn.comp continuousOn_fst (fun _ h => h.1)).prodMk continuousOn_snd)
        (fun _ h => ⟨ham h.1,h.2⟩)
  have hQ' := coord.1 a A' A S m Q hA' ha ham hQ
  have hK := hEdge.transport A' S T hA' Subset.rfl hS hSc Subset.rfl hT hTc Subset.rfl
    (fun _ ht => hmap _ (ham ht)) m _ hQ'
  have hz := coord.1 j A A' T m (fun t => K (a t) (Q (a t))) hA hj hm hK
  simp only [haj] at hz
  exact hz

/-- The inputs are exactly the original directed families in their
local parent domains. The two products used in a roundtrip are taken
on a common smaller product at the point in question. -/
theorem S_h_3_origin_back_v6_v1
    (inv : T_h_3_origin_inverse_v6)
    (model : T_f_1_local_model_v1)
    (base : T_h_4b2a_linear_and_sheaf_mod_v1)
    (liouv : T_9_7_contact_lift_liouville_v1)
    (coord : T_9_12_coordinate_to_family_transport_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (joint : T_h_4c2d_literal_roundtrip_unit_joint_v1)
    (norm : T_h_4c2d_old_transport_from_actual_f8_normalization_v1) :
    T_h_3_origin_back_v6 := by
  intro E ι _ _ _ s S A Ω oΩ sub hS ha hparent O ho back
  let Φ := fun i j p => (O p).phiY i j
  let c := fun i j p => (O p).cY i j
  let g := fun i j p => f1ContactSymplect (Φ i j p) (c i j p)
  let K := fun i j p => (A p).phiOp i j
  let C := fun i j p => f1ZProd 0 0 ((A p).COp j i j) ((A p).COp j j j)
  have gEq (i j) (p) (hp : p ∈ Ω) :
      g i j p = f1ContactSymplect ((S p).phi i j) ((S p).c i j) := by
    dsimp only [g,Φ,c]
    rw [(ho p hp).2.1,(ho p hp).2.2.1]
  have sect (i j) (p) (hp : p ∈ Ω) : (A p).OOp i j ⊆ f1ConicSector :=
    ((ha p hp).1.2.1 i j).2.2.trans ((ha p hp).2.2.2.2.1 i).1
  have loc (i j) (p) (hp : p ∈ Ω) :
      f1IsSheafLocalOpMap ((A p).OOp j i) ((A p).OOp i j) (K i j p) (g i j p) := by
    rw [gEq i j p hp]
    exact s34c_SL_mono ((ha p hp).2.1 i j) ((ha p hp).1.2.1 j i).2.2 Subset.rfl
  have locBack (i j) (p) (hp : p ∈ Ω) :
      f1IsSheafLocalOpMap ((A p).OOp i j) ((A p).OOp j i) (back p i j) (g j i p) := by
    rw [gEq j i p hp]
    exact (inv (A p) (ha p hp) i j).2.2.1
  have maps (i j) (p) (hp : p ∈ Ω) :
      MapsTo (g i j p) ((A p).OOp i j) ((A p).OOp j i) := by
    rw [gEq i j p hp]
    exact ((ha p hp).2.2.2.2.2.1 i j).2
  have rev (i j) (p) (hp : p ∈ Ω) : LeftInvOn (g j i p) (g i j p) ((A p).OOp i j) := by
    rw [gEq i j p hp,gEq j i p hp]
    exact (inv (A p) (ha p hp) i j).1
  let Y := fun i j => {t : E × P9Pt | t.1 ∈ Ω ∧ t.2 ∈ (S t.1).O i j}
  have Yo (i j) : IsOpen (Y i j) := by
    have e : Y i j = (Ω ×ˢ (univ : Set P9Pt)) ∩
        {t : E × P9Pt | t.1 ∈ s.V ∧ t.2 ∈ s.O t.1 i j} := by
      ext t
      exact ⟨fun h => ⟨⟨h.1,mem_univ _⟩,sub h.1,by rw [← (hS _ h.1).1]; exact h.2⟩,
        fun h => ⟨h.1.1,by rw [(hS _ h.1.1).1]; exact h.2.2⟩⟩
    rw [e]
    exact (oΩ.prod isOpen_univ).inter (s.overlap i j)
  have contact (i j) (t : E × P9Pt) (h : t ∈ Y i j) :
      AnalyticAt ℂ (fun z : E × P9Pt => Φ i j z.1 z.2) t ∧
      AnalyticAt ℂ (fun z : E × P9Pt => c i j z.1 z.2) t ∧
      c i j t.1 t.2 ≠ 0 ∧ Φ j i t.1 (Φ i j t.1 t.2) = t.2 ∧
      ∀ v, p81ContactForm (Φ i j t.1 t.2) (fderiv ℂ (Φ i j t.1) t.2 v) =
        c i j t.1 t.2 * p81ContactForm t.2 v := by
    have ht : t.1 ∈ s.V ∧ t.2 ∈ s.O t.1 i j :=
      ⟨sub h.1, by rw [← (hS _ h.1).1]; exact h.2⟩
    refine ⟨(s.transition i j t ht).congr ?_, (s.multiplier i j t ht).congr ?_, ?_⟩
    · filter_upwards [(Yo i j).mem_nhds h] with z hz
      dsimp only [Φ]
      rw [(ho z.1 hz.1).2.1,(hS z.1 hz.1).2.1]
    · filter_upwards [(Yo i j).mem_nhds h] with z hz
      dsimp only [c]
      rw [(ho z.1 hz.1).2.2.1,(hS z.1 hz.1).2.2]
    dsimp only [Φ,c]
    rw [(ho t.1 h.1).2.1,(ho t.1 h.1).2.2.1]
    have u := ((S t.1).atlas.2.1 i j).2 h.2
    have m := (S t.1).atlas.2.2.2.2.1 i j h.2
    have v := ((S t.1).atlas.2.1 j i).2 m
    refine ⟨?_, (S t.1).atlas.2.2.2.2.2.1 i j t.2 h.2, ?_⟩
    · have e := ((S t.1).contact.1.2.2 i j i t.2 h.2 m).trans
        ((S t.1).contact.1.2.1 i t.2 u)
      intro z
      rw [z,mul_zero] at e
      exact zero_ne_one e
    · intro w
      have d : ∀ k, ∀ x ∈ (S t.1).U k, ∀ w,
          (S t.1).alpha k x w = p81ContactForm x w := (ha t.1 h.1).2.2.2.1
      rw [← d j _ v, ← d i _ u]
      exact (S t.1).contact.2.2.2.2 i j t.2 h.2 w
  have ymem (i j) (p) (hp : p ∈ Ω) (q) (hq : q ∈ (A p).OOp i j) :
      (p,f1PhaseToContact q) ∈ Y i j := ⟨hp, ((ha p hp).2.2.2.2.2.1 i j).1 hq⟩
  have geom (i j) (Δ : Set E) (o : IsOpen Δ) (p) (hp : p ∈ Ω) (hp' : p ∈ Δ)
      (q) (hq : q ∈ (A p).OOp i j) :=
    let hy := ymem i j p hp q hq
    let hr : (p,Φ i j p (f1PhaseToContact q)) ∈ Y j i := by
      refine ⟨hp, ?_⟩
      dsimp only [Φ]
      rw [(ho p hp).2.1]
      exact (S p).atlas.2.2.2.2.1 i j hy.2
    h3ng_ball (Φ := Φ i j) (Ψ := Φ j i) (c := c i j) (y := f1PhaseToContact q)
      o hp' ⟨eventually_of_mem ((Yo i j).mem_nhds hy) (contact i j),
        eventually_of_mem ((Yo j i).mem_nhds hr) fun t ht =>
          ⟨(contact j i t ht).1, (contact j i t ht).2.2.2.1⟩⟩
  have ana (i j) (p) (hp : p ∈ Ω) (q) (hq : q ∈ (A p).OOp i j) :
      AnalyticAt ℂ (fun t : E × F1PhasePt => g i j t.1 t.2) (p,q) := by
    have h := contact i j _ (ymem i j p hp q hq)
    exact phaseJoint (Φ i j) (c i j) p q (sect i j p hp hq) h.1 h.2.1 h.2.2.1
  have liou (i j) (p) (hp : p ∈ Ω) (q) (hq : q ∈ (A p).OOp i j) :
      ∀ v : F1PhasePt, ∑ a : Fin 3, (g i j p q).2 a * (fderiv ℂ (g i j p) q v).1 a =
        ∑ a : Fin 3, q.2 a * v.1 a := by
    have h := contact i j _ (ymem i j p hp q hq)
    refine liouv (Φ i j p) (c i j p) q (sect i j p hp hq) ?_ ?_ h.2.2.1 h.2.2.2.2
    · exact (h.1.comp (f := fun y : P9Pt => (p,y)) (x := f1PhaseToContact q)
        (analyticAt_const.prod analyticAt_id)).differentiableAt
    · exact ((ana i j p hp q hq).comp (f := fun z : F1PhasePt => (p,z)) (x := q)
        (analyticAt_const.prod analyticAt_id)).differentiableAt

  -- The two directed tests give compatible outer domains. Only one
  -- phase map has to carry its test domain inside the other here.
  have box (i j) (p) (hp : p ∈ Ω) (q) (hq : q ∈ (A p).OOp i j) :
      ∃ (Δ : Set E) (U V : Set F1PhasePt),
        IsOpen Δ ∧ p ∈ Δ ∧ Δ ⊆ Ω ∧
        IsOpen U ∧ f1IsConic U ∧ g i j p q ∈ U ∧
        IsOpen V ∧ f1IsConic V ∧ q ∈ V ∧
        (∀ b ∈ Δ, U ⊆ (A b).OOp j i) ∧ (∀ b ∈ Δ, V ⊆ (A b).OOp i j) ∧
        (∀ b ∈ Δ, MapsTo (g i j b) V U) ∧
        (∀ l : Fin 3, f4FamilyIsAnalytic 0 Δ U (fun b => K j i b (f1ZCoordY l))) ∧
        (∀ l : Fin 3, f4FamilyIsAnalytic 0 Δ V (fun b => K i j b (f1ZCoordY l))) := by
    obtain ⟨D,X,hpD,hD,hqX,hX,hK⟩ := hparent p hp i j q hq
    obtain ⟨F,U,hpF,hF,hqU,hU,hJ⟩ := hparent p hp j i _ (maps i j p hp hq)
    obtain ⟨oD,oX,cX,_⟩ := (hK 0).1
    obtain ⟨oF,oU,cU,_⟩ := (hJ 0).1
    have hcont : ContinuousOn (fun z : E × F1PhasePt => g i j z.1 z.2) ((D ∩ F) ×ˢ X) :=
      fun z hz => (ana i j z.1 (hD hz.1.1) z.2 (hX _ hz.1.1 hz.2)).continuousAt.continuousWithinAt
    obtain ⟨Δ,V,oΔ,hpΔ,sΔ,oV,cV,hqV,sV,m⟩ :=
      rect (D ∩ F) X U (g i j) (oD.inter oF) oX cX oU cU hcont
        (fun _ _ z _ => h3pos_hom _ _ z) p ⟨hpD,hpF⟩ q hqX hqU
    refine ⟨Δ,U,V,oΔ,hpΔ,(sΔ.trans inter_subset_left).trans hD,oU,cU,hqU,oV,cV,hqV,
      fun b hb => hU b (sΔ hb).2,fun b hb => sV.trans (hX b (sΔ hb).1),m,?_,?_⟩
    · intro l
      exact coord.1 id Δ F U 0 _ oΔ (fun _ _ => analyticAt_id) (fun _ hb => (sΔ hb).2) (hJ l)
    · intro l
      exact h3pos_restrict oV cV sV
        (coord.1 id Δ D X 0 _ oΔ (fun _ _ => analyticAt_id) (fun _ hb => (sΔ hb).1) (hK l))
  have germ (i j) (p) (hp : p ∈ Ω) (q) (hq : q ∈ (A p).OOp i j) :
      H3LocalOperatorGermV5 p q (g i j p q) (fun b => (O b).phiOp i j) ∧
      H3LocalOperatorGermV5 p q (g i j p q) (fun b => back b j i) := by
    obtain ⟨Δ,U,V,oΔ,hpΔ,sΔ,oU,cU,_,oV,cV,hqV,sU,sV,m,hJ,hK⟩ := box i j p hp q hq
    have eU := (sU p hpΔ).trans (sect j i p hp)
    have eV := (sV p hpΔ).trans (sect i j p hp)
    have sh (b) (hb : b ∈ Δ) := s34c_SL_mono (loc i j b (sΔ hb)) (sU b hb) (sV b hb)
    have localGeom := fun b hb z hz => geom i j Δ oΔ b (sΔ hb) hb z (sV b hb hz)
    constructor
    · refine ⟨Δ,U,V,Φ i j,Φ j i,c i j,oΔ,hpΔ,oU,cU,eU,oV,cV,eV,hqV,rfl,m,?_,?_,localGeom⟩
      · intro b hb
        change f1IsSheafLocalOpMap U V ((O b).phiOp i j) (g i j b)
        rw [(ho b (sΔ hb)).2.2.2]
        exact sh b hb
      · intro l
        refine literalRoundtrip_family_congr (hK l) ?_
        intro b hb d x _
        simp only [K,(ho b (sΔ hb)).2.2.2]
    refine ⟨Δ,U,V,Φ i j,Φ j i,c i j,oΔ,hpΔ,oU,cU,eU,oV,cV,eV,hqV,rfl,m,
      fun b hb => s34c_SL_mono (locBack j i b (sΔ hb)) (sU b hb) (sV b hb),?_,localGeom⟩
    have cy (X) (oX : IsOpen X) (cX : f1IsConic X) (l : Fin 3) :
        f1ZIsAnalytic 0 X (f1ZCoordY l) := (base.2.2.2.2.2.2.2.2.2.2.2.2.1 X oX cX).2.1 l
    have hcont : ContinuousOn (fun t : E × F1PhasePt => g i j t.1 t.2) (Δ ×ˢ V) :=
      fun t ht => (ana i j t.1 (sΔ ht.1) t.2 (sV _ ht.1 ht.2)).continuousAt.continuousWithinAt
    have transport := allOrders coord Δ U V (Φ i j) (Φ j i) (c i j) (K i j)
      oΔ oU cU eU oV cV eV hcont m sh hK localGeom
    let ψ := fun b => K i j b ∘ K j i b
    have fold (b) (hb : b ∈ Δ) :=
      (inv (A b) (ha b (sΔ hb)) j i).2.2.2 V oV cV (sV b hb)
    have raw : f4FamilyIsAnalytic 0 Δ V (C j i) ∧
        f4FamilyIsAnalytic 0 Δ V (fun b => f1ZAdjoint 0 (C j i b)) := by
      refine joint E Δ V ψ (C j i) oΔ oV cV eV ?_ (fun l => transport 0 _ (hJ l)) ?_
      · intro b hb W sW oW cW
        have subW := sW.trans (sV b hb)
        exact (inv (A b) (ha b (sΔ hb)) j i).2.1 W W oW cW subW oW cW subW (fun _ h => h)
      · intro b hb
        have h := fold b hb
        exact ⟨h.1.1,h.1.2.1,h.1.2.2.1,fun l => h.2.1 0 _ (cy V oV cV l)⟩
    have tt : H4JointAnalyticOpTransportV1 Δ U V (fun b => back b j i) := by
      refine norm Δ U V (K i j) _ (fun b => f1ZAdjoint 0 (C j i b)) transport raw.2 ?_ ?_
      · exact literalRoundtrip_family_congr raw.1 fun b hb d x hx =>
          (adjoint_invol_zero model (fold b hb).1.1 d x hx).symm
      · intro b hb
        have map := m b hb
        rw [gEq i j b (sΔ hb)] at map
        exact ((fold b hb).2.2.2 U oU cU (sU b hb) map).1
    exact fun l => tt 0 _ (h3ng_const oΔ (cy U oU cU l))
  intro b hb i j y hy
  rw [(ho b hb).1] at hy
  obtain ⟨Δ,U,V,oΔ,hbΔ,sΔ,oU,cU,hyU,oV,cV,hyV,sU,sV,_,_,_⟩ := box i j b hb y hy
  refine ⟨Δ,V,U,hbΔ,sΔ,hyV,hyU,?_,oΔ,oV,oU,cV,cU,?_,?_,
    fun _ _ z _ => h3pos_hom _ _ z,fun _ _ z _ => h3pos_hom _ _ z,?_,?_,?_,?_,?_⟩
  · intro p hp
    rw [(ho p (sΔ hp)).1]
    exact ⟨sV p hp,sU p hp⟩
  · exact fun t ht => ana i j t.1 (sΔ ht.1) t.2 (sV _ ht.1 ht.2)
  · exact fun t ht => ana j i t.1 (sΔ ht.1) t.2 (sU _ ht.1 ht.2)
  · intro p hp z hz _
    have h := sV p hp hz
    exact ⟨rev i j p (sΔ hp) h,(germ i j p (sΔ hp) z h).1,liou i j p (sΔ hp) z h⟩
  · intro p hp z hz _
    have h := sU p hp hz
    exact ⟨rev j i p (sΔ hp) h,(germ j i p (sΔ hp) z h).2,liou j i p (sΔ hp) z h⟩
  · intro p hp
    rw [(ho p (sΔ hp)).2.2.2]
    exact s34c_SL_mono (loc i j p (sΔ hp)) (sU p hp) (sV p hp)
  · exact fun p hp => s34c_SL_mono (locBack i j p (sΔ hp)) (sV p hp) (sU p hp)
  · intro p hp X Z oX cX sX oZ cZ sZ m n
    have h := (inv (A p) (ha p (sΔ hp)) i j).2.2.2 X oX cX (sX.trans (sU p hp))
    rw [(ho p (sΔ hp)).2.2.2]
    change MapsTo (g i j p) Z X at m
    change MapsTo (g j i p) X Z at n
    rw [gEq i j p (sΔ hp)] at m
    rw [gEq j i p (sΔ hp)] at n
    exact ⟨h.2.2.1,(h.2.2.2 Z oZ cZ (sZ.trans (sV p hp)) n).2 m⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
