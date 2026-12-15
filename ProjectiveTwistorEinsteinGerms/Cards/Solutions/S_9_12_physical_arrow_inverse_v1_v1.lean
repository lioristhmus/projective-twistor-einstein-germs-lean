module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_physical_arrow_inverse_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_coordinate_to_family_transport_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_reparameterized_edges_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_contact_lift_liouville_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

section Contact
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]

-- Pointwise form of the hypothesis in coordinate-to-family transport.
private def oiContact (Ω : Set P) (Φ Ψ : P → P9Pt → P9Pt)
    (m : P → P9Pt → ℂ) (p : P) (y : P9Pt) : Prop :=
  ∃ (H : Set P) (δ : ℝ), IsOpen H ∧ p ∈ H ∧ H ⊆ Ω ∧ 0 < δ ∧
    AnalyticOnNhd ℂ (fun u : P × P9Pt => Φ u.1 u.2) (H ×ˢ Metric.ball y δ) ∧
    AnalyticOnNhd ℂ (fun u : P × P9Pt => Ψ u.1 u.2) (H ×ˢ Metric.ball (Φ p y) δ) ∧
    AnalyticOnNhd ℂ (fun u : P × P9Pt => m u.1 u.2) (H ×ˢ Metric.ball y δ) ∧
    m p y ≠ 0 ∧
    (∀ ν ∈ H, ∀ v ∈ Metric.ball y δ, ∀ l : P9Pt,
      p81ContactForm (Φ ν v) (fderiv ℂ (Φ ν) v l) = m ν v * p81ContactForm v l) ∧
    (∀ᶠ u : P × P9Pt in 𝓝 (p,y), Ψ u.1 (Φ u.1 u.2) = u.2) ∧
    (∀ᶠ u : P × P9Pt in 𝓝 (p,Φ p y), Φ u.1 (Ψ u.1 u.2) = u.2)

variable {Ω : Set P} {Φ Ψ : P → P9Pt → P9Pt} {m d : P → P9Pt → ℂ}
    {p : P} {y : P9Pt}

private lemma oiRestrict {Δ : Set P} (a : oiContact Ω Φ Ψ m p y)
    (ho : IsOpen Δ) (hp : p ∈ Δ) : oiContact Δ Φ Ψ m p y := by
  obtain ⟨H,r,o,h,_,hr,af,ag,am,n,cf,l,r'⟩ := a
  refine ⟨H ∩ Δ,r,o.inter ho,⟨h,hp⟩,inter_subset_right,hr,
    af.mono (fun _ u => ⟨u.1.1,u.2⟩), ag.mono (fun _ u => ⟨u.1.1,u.2⟩),
    am.mono (fun _ u => ⟨u.1.1,u.2⟩),n,fun t ht => cf t ht.1,l,r'⟩

-- Apply the differential of the forward contact map to the actual
-- inverse differential. This fixes the direction of the multiplier.
private lemma oiReverseForm (f g : P9Pt → P9Pt) (z : P9Pt) (b : ℂ)
    (af : AnalyticAt ℂ f (g z)) (ag : AnalyticAt ℂ g z) (hb : b ≠ 0)
    (inv : f ∘ g =ᶠ[𝓝 z] id)
    (cf : ∀ v, p81ContactForm (f (g z)) (fderiv ℂ f (g z) v) =
      b⁻¹ * p81ContactForm (g z) v) (v : P9Pt) :
    p81ContactForm (g z) (fderiv ℂ g z v) = b * p81ContactForm z v := by
  have der := af.differentiableAt.hasFDerivAt.comp z ag.differentiableAt.hasFDerivAt
  have eq : fderiv ℂ f (g z) (fderiv ℂ g z v) = v :=
    congrArg (fun M : P9Pt →L[ℂ] P9Pt => M v)
      (der.fderiv.symm.trans (inv.fderiv_eq.trans (fderiv_id (𝕜 := ℂ))))
  have e := cf (fderiv ℂ g z v)
  rw [eq, show f (g z) = z from inv.self_of_nhds] at e
  rw [e, mul_inv_cancel_left₀ hb]

-- The given local inverse of the contact comparison automatically
-- supplies the reverse coordinate hypothesis on a whole neighbourhood.
private lemma oiReverse (a : oiContact Ω Φ Ψ (fun p y => (d p (Φ p y))⁻¹) p y) :
    ∀ᶠ u : P × P9Pt in 𝓝 (p,Φ p y), oiContact Ω Ψ Φ d u.1 u.2 := by
  obtain ⟨H,r,o,h,sub,hr,af,ag,am,n,cf,l,r'⟩ := a
  let G := fun u : P × P9Pt => (u.1,Ψ u.1 u.2)
  let z := (p,Φ p y)
  have hg : G z = (p,y) := Prod.ext rfl l.self_of_nhds
  have gc : ContinuousAt G z :=
    continuousAt_fst.prodMk (ag z ⟨h,Metric.mem_ball_self hr⟩).continuousAt
  obtain ⟨L,hL,oL,hl⟩ := mem_nhds_iff.mp
    (inter_mem ((o.prod Metric.isOpen_ball).mem_nhds
      (show (p,y) ∈ H ×ˢ Metric.ball y r from ⟨h,Metric.mem_ball_self hr⟩)) l)
  have hd : ∀ᶠ u : P × P9Pt in 𝓝 (p,y), (d u.1 (Φ u.1 u.2))⁻¹ ≠ 0 :=
    (am (p,y) ⟨h,Metric.mem_ball_self hr⟩).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds n)
  have hG : ∀ᶠ u : P × P9Pt in 𝓝 (G z), u ∈ L ∧ (d u.1 (Φ u.1 u.2))⁻¹ ≠ 0 := by
    rw [hg]
    exact inter_mem (oL.mem_nhds hl) hd
  have gL := gc.tendsto.eventually hG
  obtain ⟨N,hN,oN,hn⟩ := mem_nhds_iff.mp
    (inter_mem ((o.prod Metric.isOpen_ball).mem_nhds
      (show z ∈ H ×ˢ Metric.ball (Φ p y) r from ⟨h,Metric.mem_ball_self hr⟩))
      (inter_mem r' gL))
  have inv (u : P × P9Pt) (hu : u ∈ N) : Φ u.1 (Ψ u.1 u.2) = u.2 := (hN hu).2.1
  have nn (u : P × P9Pt) (hu : u ∈ N) : d u.1 u.2 ≠ 0 := by
    have ne : (d u.1 (Φ u.1 (Ψ u.1 u.2)))⁻¹ ≠ 0 := (hN hu).2.2.2
    rw [inv u hu] at ne
    intro eq
    exact ne (by rw [eq,inv_zero])
  have gm : MapsTo G N L := fun _ hu => (hN hu).2.2.1
  have an : AnalyticOnNhd ℂ (fun u : P × P9Pt => d u.1 u.2) N := by
    intro u hu
    have ag' : AnalyticAt ℂ G u := analyticAt_fst.prod (ag u (hN hu).1)
    have ah := (am (G u) (hL (gm hu)).1).comp_of_eq ag' rfl
    have nz : (d (G u).1 (Φ (G u).1 (G u).2))⁻¹ ≠ 0 := (hN hu).2.2.2
    refine (ah.inv nz).congr ?_
    filter_upwards [oN.mem_nhds hu] with v hv
    change ((d v.1 (Φ v.1 (Ψ v.1 v.2)))⁻¹)⁻¹ = d v.1 v.2
    rw [inv_inv, inv v hv]
  apply eventually_of_mem (oN.mem_nhds hn)
  rintro ⟨ν,w⟩ hw
  obtain ⟨H₁,V₁,o₁,v₁,h₁,w₁,s₁⟩ := isOpen_prod_iff.mp oN ν w hw
  obtain ⟨H₂,V₂,o₂,v₂,h₂,w₂,s₂⟩ := isOpen_prod_iff.mp oL ν (Ψ ν w) (gm hw)
  obtain ⟨r₁,p₁,b₁⟩ := Metric.isOpen_iff.mp v₁ w w₁
  obtain ⟨r₂,p₂,b₂⟩ := Metric.isOpen_iff.mp v₂ (Ψ ν w) w₂
  have st : (H₁ ∩ H₂) ×ˢ Metric.ball w (min r₁ r₂) ⊆ N :=
    fun _ u => s₁ ⟨u.1.1,b₁ (Metric.ball_subset_ball (min_le_left _ _) u.2)⟩
  have ss : (H₁ ∩ H₂) ×ˢ Metric.ball (Ψ ν w) (min r₁ r₂) ⊆ L :=
    fun _ u => s₂ ⟨u.1.2,b₂ (Metric.ball_subset_ball (min_le_right _ _) u.2)⟩
  refine ⟨H₁ ∩ H₂, min r₁ r₂, o₁.inter o₂, ⟨h₁,h₂⟩,
    fun μ hμ => sub (hN (s₁ (show (μ,w) ∈ _ from ⟨hμ.1,w₁⟩))).1.1,lt_min p₁ p₂,
    ag.mono (fun _ h' => (hN (st h')).1), af.mono (fun _ h' => (hL (ss h')).1),
    an.mono st, nn _ hw, ?_, eventually_of_mem (oN.mem_nhds hw) inv,
    eventually_of_mem (oL.mem_nhds (gm hw)) (fun _ h' => (hL h').2)⟩
  intro μ hμ u hu
  have hN' : (μ,u) ∈ N := st ⟨hμ,hu⟩
  have hL' := (hL (gm hN')).1
  have fa : AnalyticAt ℂ (Φ μ) (Ψ μ u) :=
    (af (μ,Ψ μ u) hL').comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have ga : AnalyticAt ℂ (Ψ μ) u :=
    (ag (μ,u) (hN hN').1).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  refine oiReverseForm (Φ μ) (Ψ μ) u (d μ u) fa ga (nn _ hN') ?_ ?_
  · exact eventually_of_mem ((oN.preimage ((continuous_const (y := μ)).prodMk (continuous_id : Continuous (id : P9Pt → P9Pt)))).mem_nhds hN')
      (fun z hz => inv (μ,z) hz)
  · have e := cf μ hL'.1 (Ψ μ u) hL'.2
    have e' : Φ μ (Ψ μ u) = u := inv _ hN'
    exact fun v => (e v).trans (congrArg (fun z => (d μ z)⁻¹ * p81ContactForm (Ψ μ u) v) e')

end Contact

private theorem oiLift (u : P9Pt × ℂ) :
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

private theorem oiProject (q : F1PhasePt) (hq : q.2 0 ≠ 0) :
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

private theorem oiHomog (Φ : P9Pt → P9Pt) (c : P9Pt → ℂ)
    (q : F1PhasePt) {t : ℂ} (ht : t ≠ 0) :
    f1ContactSymplect Φ c (q.1, t • q.2) = ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2) := by
  have hpc : f1PhaseToContact (q.1, t • q.2) = f1PhaseToContact q := by
    funext i; fin_cases i <;> simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]
  refine Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, hpc]) (funext fun i => ?_)
  fin_cases i <;> simp [f1ContactSymplect, f1ContactToPhase, hpc, Pi.smul_apply, smul_eq_mul] <;> ring

private lemma oiRay {t : ℂ} (ht : t ≠ 0) (y : P9Pt) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact,f1ContactToPhase,mul_div_cancel_left₀ _ ht]

private lemma oiPhase {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {Φ Ψ : E → P9Pt → P9Pt} {m : E → P9Pt → ℂ}
    {u : E × F1PhasePt} (hq : u.2 ∈ f1ConicSector)
    (a : oiContact Ω Φ Ψ m u.1 (f1PhaseToContact u.2)) :
    AnalyticAt ℂ (fun v : E × F1PhasePt => f1ContactSymplect (Φ v.1) (m v.1) v.2) u := by
  obtain ⟨H,r,_,h,_,hr,af,_,am,n,_⟩ := a
  let Y := fun v : E × F1PhasePt => (v.1,f1PhaseToContact v.2)
  have ay : AnalyticAt ℂ Y u := analyticAt_fst.prod ((oiProject _ hq).comp analyticAt_snd)
  have hy : Y u ∈ H ×ˢ Metric.ball (f1PhaseToContact u.2) r := ⟨h,Metric.mem_ball_self hr⟩
  have at₀ : AnalyticAt ℂ (fun v : E × F1PhasePt => v.2.2 0) u :=
    (((ContinuousLinearMap.proj 0 : F1Coord →L[ℂ] ℂ).comp
      (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).comp
      (ContinuousLinearMap.snd ℂ E F1PhasePt)).analyticAt u
  exact (oiLift _).comp (((af _ hy).comp ay).prod ((((am _ hy).comp ay).inv n).mul at₀))

private lemma oiLiouville (liouville : T_9_7_contact_lift_liouville_v1)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {Φ Ψ : E → P9Pt → P9Pt} {m : E → P9Pt → ℂ}
    {p : E} {U : Set F1PhasePt} (hu : U ⊆ f1ConicSector)
    (a : ∀ q ∈ U, oiContact Ω Φ Ψ m p (f1PhaseToContact q)) :
    h1ChosenStraighteningLiouvilleV1 (f1ContactSymplect (Φ p) (m p)) U := by
  intro q hq
  have phase : AnalyticAt ℂ (f1ContactSymplect (Φ p) (m p)) q :=
    (oiPhase (u := (p,q)) (hu hq) (a q hq)).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨H,r,_,h,_,hr,af,_,_,n,cf,_⟩ := a q hq
  have base : AnalyticAt ℂ (Φ p) (f1PhaseToContact q) :=
    (af (p,_) ⟨h,Metric.mem_ball_self hr⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  refine liouville _ _ q (hu hq) base.differentiableAt phase.differentiableAt n ?_
  intro v
  have alpha (x w : P9Pt) : k5AlphaCLM x w = p81ContactForm x w := by
    simp [k5AlphaCLM,p81ContactForm,smul_eq_mul]
  rw [alpha,alpha]
  exact cf p h _ (Metric.mem_ball_self hr) v

private lemma oiCoordRestrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω Δ : Set E} {T U : Set F1PhasePt} {A : E → F1ZSym}
    (a : f4FamilyIsAnalytic 0 Ω T A) (ho : IsOpen Δ) (hs : Δ ⊆ Ω)
    (uo : IsOpen U) (uc : f1IsConic U) (us : U ⊆ T) :
    f4FamilyIsAnalytic 0 Δ U A := by
  obtain ⟨⟨_,_,_,fil,an⟩,bound⟩ := a
  exact ⟨⟨ho,uo,uc,fun p hp m hm q hq => fil p (hs hp) m hm q (us hq),
    fun r => ⟨(an r).1.mono (fun _ h => ⟨hs h.1,us h.2⟩),
      fun p hp q hq => (an r).2 p (hs hp) q (us hq)⟩⟩,
    fun L W hL l hW w => bound L W hL (l.trans hs) hW (w.trans us)⟩

-- Add all four coordinates of the moving point before returning to
-- the actual product. Input operators can depend on all these variables.
private lemma oiPull (pack : T_9_12_reparameterized_edges_v1)
    {k : ℕ} {Ω : Set (H1PassiveParameterV1 k)}
    {Φ Ψ : H1PassiveParameterV1 k → P9Pt → P9Pt}
    {m d : H1PassiveParameterV1 k → P9Pt → ℂ}
    {A R : H1PassiveParameterV1 k → F1ZSym → F1ZSym} {S U V W : Set F1PhasePt}
    (hS : S ⊆ f1ConicSector) (hU : U ⊆ f1ConicSector)
    (fwd : ∀ p ∈ Ω, ∀ q ∈ U, oiContact Ω Φ Ψ m p (f1PhaseToContact q))
    (rev : ∀ p ∈ Ω, ∀ q ∈ V, oiContact Ω Ψ Φ d p (f1PhaseToContact q))
    (H : h912InverseEdgeV1 Ω S U V W (fun p => f1ContactSymplect (Φ p) (m p))
      (fun p => f1ContactSymplect (Ψ p) (d p)) A R)
    (σ : H1PassivePointV1 k → H1PassiveParameterV1 k) (D : Set (H1PassivePointV1 k))
    (ho : IsOpen D) (ha : AnalyticOnNhd ℂ σ D) (hm : MapsTo σ D Ω) :
    h912InverseEdgeV1 D S U V W (fun t => f1ContactSymplect (Φ (σ t)) (m (σ t)))
      (fun t => f1ContactSymplect (Ψ (σ t)) (d (σ t))) (fun t => A (σ t)) (fun t => R (σ t)) := by
  let e := thm912UnpackPointV1 k
  have he : IsOpen (e ⁻¹' D) := ho.preimage e.continuous
  have an : AnalyticOnNhd ℂ (fun x => σ (e x)) (e ⁻¹' D) :=
    fun x hx => (ha (e x) hx).comp (e.toContinuousLinearMap.analyticAt x)
  have add := pack.2.2 (fun x => σ (e x)) (e ⁻¹' D) Ω S U V W Φ Ψ Ψ Φ m d A R
    he an (fun _ h => hm h) hS hU fwd rev H
  have sub : D ⊆ e.symm ⁻¹' (e ⁻¹' D) := by
    intro x hx
    change e (e.symm x) ∈ D
    rwa [e.apply_symm_apply]
  simpa only [e.apply_symm_apply] using pack.2.1 e.symm _ _ _ _ _ _ _ _ _ _ ho sub add

section ReversePatch
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {Ω : Set P} {Φ Ψ : P → P9Pt → P9Pt} {d : P → P9Pt → ℂ}
    {p : P} {q : F1PhasePt}

-- The same scale is recovered on the actual nonzero sector.
private lemma oiReturn (hq : q ∈ f1ConicSector)
    (a : oiContact Ω Φ Ψ (fun p y => (d p (Φ p y))⁻¹) p (f1PhaseToContact q)) :
    let y := f1PhaseToContact q
    let z := f1ContactToPhase (Φ p y) (d p (Φ p y) * q.2 0)
    f1PhaseToContact z = Φ p y ∧ f1ContactSymplect (Ψ p) (d p) z = q := by
  intro y z
  obtain ⟨_,_,_,_,_,_,_,_,_,ne,_,hl,_⟩ := a
  have n : d p (Φ p y) ≠ 0 := by
    change (d p (Φ p y))⁻¹ ≠ 0 at ne
    intro eq
    exact ne (by rw [eq,inv_zero])
  have pr : f1PhaseToContact z = Φ p y := oiRay (mul_ne_zero n hq) _
  have l : Ψ p (Φ p y) = y := hl.self_of_nhds
  have ht : z.2 0 = d p (Φ p y) * q.2 0 := rfl
  have hq' : q.2 0 ≠ 0 := hq
  refine ⟨pr,?_⟩
  rw [f1ContactSymplect,pr,l,ht,inv_mul_cancel_left₀ n]
  exact Prod.ext (funext fun i => by fin_cases i <;> simp [y,f1ContactToPhase,f1PhaseToContact])
    (funext fun i => by fin_cases i <;> simp [y,f1ContactToPhase,f1PhaseToContact,mul_div_cancel₀ _ hq'])

private lemma oiPatch {V₀ : Set F1PhasePt} (ho : IsOpen Ω)
    (ov : IsOpen V₀) (cv : f1IsConic V₀) (sv : V₀ ⊆ f1ConicSector)
    (hp : p ∈ Ω) (hq : q ∈ V₀)
    (a : ∀ᶠ u : P × P9Pt in 𝓝 (p,f1PhaseToContact q), oiContact Ω Ψ Φ d u.1 u.2) :
    ∃ (D : Set P) (V : Set F1PhasePt), IsOpen D ∧ p ∈ D ∧ D ⊆ Ω ∧
      IsOpen V ∧ f1IsConic V ∧ q ∈ V ∧ V ⊆ V₀ ∧
      ∀ ν ∈ D, ∀ z ∈ V, oiContact Ω Ψ Φ d ν (f1PhaseToContact z) := by
  obtain ⟨N,sub,o,h⟩ := mem_nhds_iff.mp a
  obtain ⟨D,Y,od,oy,hd,hy,s⟩ := isOpen_prod_iff.mp o p (f1PhaseToContact q) h
  have c : ContinuousOn f1PhaseToContact V₀ :=
    fun z hz => (oiProject z (sv hz)).continuousAt.continuousWithinAt
  refine ⟨Ω ∩ D,V₀ ∩ f1PhaseToContact ⁻¹' Y,ho.inter od,⟨hp,hd⟩,inter_subset_left,
    c.isOpen_inter_preimage ov oy,?_,⟨hq,hy⟩,inter_subset_left,
    fun ν hν z hz => sub (s (show (ν,f1PhaseToContact z) ∈ _ from ⟨hν.2,hz.2⟩))⟩
  intro z hz t ht
  have he : f1PhaseToContact (z.1,t • z.2) = f1PhaseToContact z := by
    funext i
    fin_cases i <;> simp [f1PhaseToContact,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ ht]
  exact ⟨cv _ hz.1 _ ht,show f1PhaseToContact (z.1,t • z.2) ∈ Y by rw [he]; exact hz.2⟩

end ReversePatch

/-- The reindexing changes only the point fields. Take the sheaf map
from the actual comparison at an incidence above each parameter.
First fit U into the old source, then V into U, and finally W into V.
All restrictions and pullbacks use the same cancelling pair. -/
theorem S_9_12_physical_arrow_inverse_v1_v1
    (pull : T_9_12_coordinate_to_family_transport_v1)
    (pack : T_9_12_reparameterized_edges_v1)
    (liouville : T_9_7_contact_lift_liouville_v1)
    (rect : T_h_4c2d_joint_conic_rectangle_v1) :
    T_9_12_physical_arrow_inverse_v1 := by
  intro k ι ι' α α' _ _ Q Q' i j s z₀ h K R B S T V₀ P X Ω Φ Ψ d m f g φ
    P₁ P₂ R₂ A₀ Uop tr₀ O₁ O₂ h' Src Tgt cs ct rooted hB hs
    oS cS sS oT cT sT hz oV₀ cV₀ sV₀ hv dom contact coords revCoords revSheaf src tgt
  have oΩ : IsOpen Ω := isOpenMap_fst B hB
  have hp : s.1 ∈ Ω := ⟨s,hs,rfl⟩
  have lift : f = fun p => f1ContactSymplect (Φ p) (m p) := by
    funext p z
    simp only [f,opCompPhaseMap,f1ContactSymplect,m,d,Φ,inv_inv]
  have sheaf : ∀ p ∈ Ω, f1IsSheafLocalOpMap S T (φ p) (f p) := by
    rintro _ ⟨t,ht,rfl⟩ Y Z oy cy sy oz cz sz
    obtain ⟨_,_,_,_,a⟩ := rooted t ht
    have b := dom t.1 (show t.1 ∈ Ω from ⟨t,ht,rfl⟩)
    exact a.2.2.2.2.1 j i Y Z oy cy (sy.trans b.1) oz cz (sz.trans b.2)
  have fw : ∀ p ∈ Ω, ∀ z ∈ T, oiContact Ω Φ Ψ m p (f1PhaseToContact z) := contact
  have left (p : P) (hp' : p ∈ Ω) (z : F1PhasePt) (hz' : z ∈ T) :
      f1PhaseToContact (f p z) = Φ p (f1PhaseToContact z) ∧ g p (f p z) = z :=
    oiReturn (d := d) (sT hz') (fw p hp' z hz')
  have atSource : ∀ᶠ u : P × P9Pt in 𝓝 (s.1,f1PhaseToContact (f s.1 z₀)),
      oiContact Ω Ψ Φ d u.1 u.2 := by
    rw [(left s.1 hp z₀ hz).1]
    exact oiReverse (d := d) (fw s.1 hp z₀ hz)
  obtain ⟨D,Y,od,hd,sd,oy,cy,hy,sy,back⟩ :=
    oiPatch oΩ oV₀ cV₀ (sV₀.trans sS) hp hv atSource
  have af : AnalyticOnNhd ℂ (fun u : P × F1PhasePt => f u.1 u.2) (Ω ×ˢ T) := by
    rw [lift]
    exact fun u hu => oiPhase (u := u) (sT hu.2) (fw _ hu.1 _ hu.2)
  have ag : AnalyticOnNhd ℂ (fun u : P × F1PhasePt => g u.1 u.2) (D ×ˢ Y) :=
    fun u hu => oiPhase (u := u) (sS (sV₀ (sy hu.2))) (back _ hu.1 _ hu.2)
  have hf (p : P) (z : F1PhasePt) (a : ℂ) (ha : a ≠ 0) :
      f p (z.1,a • z.2) = ((f p z).1,a • (f p z).2) := by
    rw [lift]
    exact oiHomog _ _ _ ha
  obtain ⟨D₁,U,o₁,h₁,s₁,ou,cu,hu,su,fU⟩ :=
    rect D T S f od oT cT oS cS (af.continuousOn.mono (fun _ h => ⟨sd h.1,h.2⟩))
      (fun p _ z _ => hf p z) s.1 hd z₀ hz (sV₀ hv)
  have hg : g s.1 (f s.1 z₀) ∈ U := by rw [(left _ hp _ hz).2]; exact hu
  obtain ⟨D₂,V,o₂,h₂,s₂,ov,cv,hv',sv,gV⟩ :=
    rect D₁ Y U g o₁ oy cy ou cu (ag.continuousOn.mono (fun _ h => ⟨s₁ h.1,h.2⟩))
      (fun _ _ z _ _ ht => oiHomog _ _ z ht) s.1 h₁ _ hy hg
  have sv₀ : V ⊆ V₀ := sv.trans sy
  have af' : AnalyticOnNhd ℂ (fun u : P × F1PhasePt => f u.1 u.2) (D₂ ×ˢ U) :=
    af.mono (fun _ h => ⟨sd (s₁ (s₂ h.1)),su h.2⟩)
  obtain ⟨Δ,W,oΔ,hΔ,sΔ,ow,cw,hw,sw,fW⟩ :=
    rect D₂ U V f o₂ ou cu ov cv af'.continuousOn
      (fun p _ z _ => hf p z) s.1 h₂ z₀ hu hv'
  have ds : Δ ⊆ D := (sΔ.trans s₂).trans s₁
  have sub : Δ ⊆ Ω := ds.trans sd
  have fc : ∀ p ∈ Δ, ∀ z ∈ U, oiContact Δ Φ Ψ m p (f1PhaseToContact z) :=
    fun p h₀ z hz' => oiRestrict (fw p (sub h₀) z (su hz')) oΔ h₀
  have gc : ∀ p ∈ Δ, ∀ z ∈ V, oiContact Δ Ψ Φ d p (f1PhaseToContact z) :=
    fun p h₀ z hz' => oiRestrict (back p (ds h₀) z (sv hz')) oΔ h₀
  have fwd : h912ForwardEdgeV1 Δ S U f φ := by
    have cf : ContinuousOn (fun u : P × F1PhasePt => f u.1 u.2) (Δ ×ˢ U) :=
      af'.continuousOn.mono (fun _ h => ⟨sΔ h.1,h.2⟩)
    have mf : ∀ p ∈ Δ, MapsTo (f p) U S := fun p h₀ => fU p (s₂ (sΔ h₀))
    have sf : ∀ p ∈ Δ, f1IsSheafLocalOpMap S U (φ p) (f p) :=
      fun p h₀ X Y ox cx sx oy cy sy => sheaf p (sub h₀) X Y ox cx sx oy cy (sy.trans su)
    rw [lift] at cf mf sf ⊢
    exact pull.2.1 Δ S U Φ Ψ m φ oΔ oS cS sS ou cu (su.trans sT) fc cf
      (fun _ _ z _ _ ht => oiHomog _ _ z ht) mf sf
      (fun l => oiCoordRestrict (coords l) oΔ sub ou cu su)
  have rev : h912ForwardEdgeV1 Δ U V g R := by
    refine pull.2.1 Δ U V Ψ Φ d R oΔ ou cu (su.trans sT) ov cv (sv₀.trans (sV₀.trans sS))
      gc (ag.continuousOn.mono (fun _ h => ⟨ds h.1,sv h.2⟩))
      (fun _ _ z _ _ ht => oiHomog _ _ z ht) (fun p h₀ => gV p (sΔ h₀)) ?_
      (fun l => oiCoordRestrict (revCoords l) oΔ sub ov cv sv₀)
    exact fun p h₀ X Y ox cx sx oy cy sy =>
      revSheaf p (sub h₀) X Y ox cx (sx.trans su) oy cy (sy.trans sv₀)
  have edge : h912InverseEdgeV1 Δ S U V W f g φ R := by
    refine ⟨fwd,rev,sv₀.trans sV₀,ow,cw,sw,fW,
      fun p h₀ z hz' => (left _ (sub h₀) _ (su hz')).2,?_,?_⟩
    · intro p h₀ X Y Z ox cx sx oy cy sy oz cz sz
      exact src p (sub h₀) X Y Z ox cx sx oy cy (sy.trans su) oz cz (sz.trans sv₀)
    · intro p h₀ Y Z I oy cy sy oz cz sz oi ci _
      exact tgt p (sub h₀) Y Z I oy cy (sy.trans su) oz cz (sz.trans sv₀) oi ci
  have changeBase : ∀ (σ : X → P) (L : Set X), IsOpen L → AnalyticOnNhd ℂ σ L →
      MapsTo σ L Δ → h912InverseEdgeV1 L S U V W (fun t => f (σ t)) (fun t => g (σ t))
        (fun t => φ (σ t)) (fun t => R (σ t)) := by
    rw [lift] at edge ⊢
    exact oiPull pack sS (su.trans sT) fc gc edge
  let B₀ := B ∩ Prod.fst ⁻¹' Δ
  have ob : IsOpen B₀ := hB.inter (oΔ.preimage continuous_fst)
  refine ⟨Δ,B₀,U,V,W,oΔ,hΔ,sub,ob,⟨hs,hΔ⟩,inter_subset_left,rfl,su,sv₀,hw,cw _ hw,
    edge,changeBase Prod.fst B₀ ob (fun _ _ => analyticAt_fst) (fun _ h => h.2),
    ?_,?_,?_,fun t ht => su.trans (dom t.1 ⟨t,ht,rfl⟩).2,changeBase⟩
  · intro u hu'
    exact (af (u.1.1,u.2) ⟨sub hu'.1.2,su hu'.2⟩).comp_of_eq
      ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl
  · intro u hu'
    exact (ag (u.1.1,u.2) ⟨ds hu'.1.2,sv hu'.2⟩).comp_of_eq
      ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl
  · intro t ht
    change h1ChosenStraighteningLiouvilleV1 (f t.1) U
    rw [lift]
    exact oiLiouville liouville (su.trans sT) (fc _ ht.2)

end ProjectiveTwistorEinsteinGerms.Cards
end
