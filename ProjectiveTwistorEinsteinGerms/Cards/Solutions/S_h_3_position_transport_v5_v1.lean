module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_position_transport_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

private theorem h3pos_hom (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) (t : ℂ) (ht : t ≠ 0) :
    f1ContactSymplect Φ c (q.1, t • q.2) =
      ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2) := by
  have hp : f1PhaseToContact (q.1, t • q.2) = f1PhaseToContact q := by
    funext i
    fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]
  refine Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, hp]) (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, hp, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem h3pos_cont {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Φ : F → P9Pt → P9Pt) (c : F → P9Pt → ℂ)
    (p : F) (q : F1PhasePt) (hq : q ∈ f1ConicSector)
    (hΦ : AnalyticAt ℂ (fun z : F × P9Pt => Φ z.1 z.2) (p, f1PhaseToContact q))
    (hc : AnalyticAt ℂ (fun z : F × P9Pt => c z.1 z.2) (p, f1PhaseToContact q))
    (hn : c p (f1PhaseToContact q) ≠ 0) :
    ContinuousAt (fun z : F × F1PhasePt => f1ContactSymplect (Φ z.1) (c z.1) z.2) (p, q) := by
  have hpc : ContinuousAt f1PhaseToContact q := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact ((continuous_apply 0).comp continuous_fst).continuousAt
    · exact ((continuous_apply 1).comp continuous_fst).continuousAt
    · exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
        ((continuous_apply 0).comp continuous_snd).continuousAt hq
    · exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
        ((continuous_apply 0).comp continuous_snd).continuousAt hq
    · exact ((continuous_apply 2).comp continuous_fst).continuousAt
  have hg : ContinuousAt (fun z : F × F1PhasePt => (z.1, f1PhaseToContact z.2)) (p,q) :=
    continuousAt_fst.prodMk (hpc.comp (f := fun z : F × F1PhasePt => z.2) (x := (p,q)) continuousAt_snd)
  have ht : Continuous (fun z : P9Pt × ℂ => f1ContactToPhase z.1 z.2) :=
    Continuous.prodMk (continuous_pi fun i => by fin_cases i <;> fun_prop)
      (continuous_pi fun i => by fin_cases i <;> fun_prop)
  exact ht.continuousAt.comp ((hΦ.continuousAt.comp_of_eq hg rfl).prodMk
    (((hc.continuousAt.comp_of_eq hg rfl).inv₀ hn).mul
      ((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).continuousAt))

private theorem h3pos_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {A : Set E} {U W : Set F1PhasePt} {Q : E → F1ZSym}
    (ho : IsOpen W) (hc : f1IsConic W) (hs : W ⊆ U)
    (h : h2FamilyIsAnalytic m A U Q) : h2FamilyIsAnalytic m A W Q :=
  ⟨⟨h.1.1, ho, hc, fun p hp d hd q hq => h.1.2.2.2.1 p hp d hd q (hs hq),
    fun r => ⟨(h.1.2.2.2.2 r).1.mono (Set.prod_mono Subset.rfl hs),
      fun p hp q hq => (h.1.2.2.2.2 r).2 p hp q (hs hq)⟩⟩,
    fun S K hSc hS hKc hK => h.2 S K hSc hS hKc (hK.trans hs)⟩

-- The inverse contact germ and its multiplier are used by the
-- coordinate comparison. Only the old operator sees the old parameter.
theorem S_h_3_position_transport_v5_v1
    (coord : T_9_12_coordinate_to_family_transport_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1) :
    T_h_3_position_transport_v5 := by
  delta T_h_3_position_transport_v5
  intro Germ E D _ _ _ _ _ π Ω Us Ut phase R φ L hπ hchain
  -- A common rectangle can be restricted further in the parameter
  -- without imposing any bound on the new family before this restriction.
  have step : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
      (σ : E → F) (K : F → F1ZSym → F1ZSym)
      (B : Set E) (U V : Set F1PhasePt) (p : E) (q q' : F1PhasePt),
      IsOpen B → p ∈ B → AnalyticOnNhd ℂ σ B →
      IsOpen U → f1IsConic U → q' ∈ U →
      IsOpen V → f1IsConic V → q ∈ V →
      Germ (σ p) q q' K →
      ∃ (C : Set E) (W : Set F1PhasePt),
        IsOpen C ∧ p ∈ C ∧ C ⊆ B ∧ IsOpen W ∧ f1IsConic W ∧ q ∈ W ∧ W ⊆ V ∧
        ∀ A, IsOpen A → A ⊆ C → ∀ m Q, h2FamilyIsAnalytic m A U Q →
          h2FamilyIsAnalytic m A W (fun s => K (σ s) (Q s)) := by
    intro F _ _ σ K B U V p q q' hB hp hσ hU hUc hq' hV hVc hq H
    obtain ⟨Δ, S, T, Φ, Ψ, c, hΔ, hpΔ, hS, hSc, hSs, hT, hTc, hTs, hqT,
      heq, hmap, hsheaf, hcoord, hcontact⟩ := H
    let f := fun ν => f1ContactSymplect (Φ ν) (c ν)
    change f (σ p) q = q' at heq
    have hf : ContinuousOn (fun z : F × F1PhasePt => f z.1 z.2) (Δ ×ˢ T) := by
      intro z hz
      obtain ⟨G, r, _, hg, _, hr, hΦ, _, hc, hn, _⟩ := hcontact z.1 hz.1 z.2 hz.2
      exact (h3pos_cont Φ c z.1 z.2 (hTs hz.2)
        (hΦ _ ⟨hg, Metric.mem_ball_self hr⟩) (hc _ ⟨hg, Metric.mem_ball_self hr⟩)
        hn).continuousWithinAt
    let B₀ := B ∩ σ ⁻¹' Δ
    have hB₀ : IsOpen B₀ := hσ.continuousOn.isOpen_inter_preimage hB hΔ
    have hσ₀ : AnalyticOnNhd ℂ σ B₀ := hσ.mono inter_subset_left
    have hf₀ : ContinuousOn (fun z : E × F1PhasePt => f (σ z.1) z.2) (B₀ ×ˢ (V ∩ T)) :=
      hf.comp (f := fun z : E × F1PhasePt => (σ z.1, z.2))
        ((hσ₀.continuousOn.comp continuousOn_fst (fun _ h => h.1)).prodMk continuousOn_snd)
        (fun _ h => ⟨h.1.2, h.2.2⟩)
    have hX : IsOpen (U ∩ S) := hU.inter hS
    have hXc : f1IsConic (U ∩ S) :=
      fun z hz t ht => ⟨hUc z hz.1 t ht, hSc z hz.2 t ht⟩
    obtain ⟨C,W,hC,hpC,hCB,hW,hWc,hqW,hWV,hCW⟩ :=
      rect B₀ (V ∩ T) (U ∩ S) (fun s => f (σ s)) hB₀ (hV.inter hT)
        (fun z hz t ht => ⟨hVc z hz.1 t ht, hTc z hz.2 t ht⟩) hX hXc hf₀
        (fun _ _ z _ => h3pos_hom _ _ z) p ⟨hp,hpΔ⟩ q ⟨hq,hqT⟩
        ⟨heq.symm ▸ hq', hmap _ hpΔ hqT⟩
    refine ⟨C,W,hC,hpC,hCB.trans inter_subset_left,hW,hWc,hqW,
      hWV.trans inter_subset_left, ?_⟩
    intro A hA hAC m Q hQ
    -- The coordinate comparison is stated in the passive model
    -- (Fin n → ℂ) × ℂ. Project from it and use its zero section at the end.
    let n := Module.finrank ℂ E
    let e : E ≃L[ℂ] (Fin n → ℂ) :=
      ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm
    let b := fun t : H1PassiveParameterV1 n => e.symm t.1
    let j := fun u : E => ((e u, (0 : ℂ)) : H1PassiveParameterV1 n)
    have hb : AnalyticOnNhd ℂ b Set.univ := fun _ _ =>
      (e.symm.analyticAt _).comp analyticAt_fst
    have hj : AnalyticOnNhd ℂ j A := fun u _ => (e.analyticAt u).prod analyticAt_const
    have hbj (u : E) : b (j u) = u := e.symm_apply_apply u
    let A' := b ⁻¹' A
    have hA' : IsOpen A' := hA.preimage (e.symm.continuous.comp continuous_fst)
    have hm : MapsTo j A A' := fun u hu => show b (j u) ∈ A by rwa [hbj]
    let a := fun t => σ (b t)
    have ha : AnalyticOnNhd ℂ a A' := fun t ht =>
      (hσ₀ _ (hCB (hAC ht))).comp (hb t (mem_univ t))
    have ham : MapsTo a A' Δ := fun _ ht => (hCB (hAC ht)).2
    have hEdge : h912ForwardEdgeV1 A' S T (fun t => f (a t)) (fun t => K (a t)) := by
      refine coord.2.1 A' S T (fun t => Φ (a t)) (fun t => Ψ (a t))
        (fun t => c (a t)) (fun t => K (a t)) hA' hS hSc hSs hT hTc hTs ?_ ?_
        (fun _ _ z _ => h3pos_hom _ _ z) (fun _ ht => hmap _ (ham ht))
        (fun _ ht => hsheaf _ (ham ht)) (fun l => coord.1 a A' Δ T 0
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
    have hQ' := coord.1 b A' A (U ∩ S) m Q hA' (hb.mono (subset_univ _))
      (fun _ ht => ht) (h3pos_restrict hX hXc inter_subset_left hQ)
    have hK := hEdge.transport A' (U ∩ S) W hA' Subset.rfl hX hXc inter_subset_right
      hW hWc (hWV.trans inter_subset_right) (fun t ht => hCW (b t) (hAC ht)) m _ hQ'
    have hz := coord.1 j A A' W m (fun t => K (a t) (Q (b t))) hA hj hm hK
    simp only [a, hbj] at hz
    exact hz
  intro B hB hBΩ U V m hU hUc hUs hV hVc hVt hm p hp q hq
  obtain ⟨y,x,hL,hφ,hR⟩ := hchain p (hBΩ hp) q (hVt hq) (hUs (hm p hp hq))
  have ho : IsOpen (Set.univ : Set F1PhasePt) := isOpen_univ
  have hc : f1IsConic Set.univ := fun _ _ _ _ => mem_univ _
  obtain ⟨C,X,hC,hpC,hCB,hX,hXc,hx,_,hRX⟩ := step id R B U Set.univ p x
    (phase p q) hB hp (fun _ _ => analyticAt_id) hU hUc (hm p hp hq) ho hc (mem_univ _) hR
  obtain ⟨D',Y,hD,hpD,hDC,hY,hYc,hy,_,hφY⟩ := step π φ C X Set.univ p y x
    hC hpC (hπ.mono (hCB.trans hBΩ)) hX hXc hx ho hc (mem_univ _) hφ
  obtain ⟨A,W,hA,hpA,hAD,_,_,hqW,hWV,hLW⟩ := step id L D' Y V p q y
    hD hpD (fun _ _ => analyticAt_id) hY hYc hy hV hVc hq hL
  exact ⟨A,X,Y,W,hA,hpA,hAD.trans (hDC.trans hCB),hqW,hWV,
    hRX A hA (hAD.trans hDC) m, hφY A hA hAD m, hLW A hA Subset.rfl m⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
