module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_enriched_pair_native_uncenter_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_2_contact_factor_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

private lemma h4s_analyticAt_prod {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : E → F} {g : E → G} {a : E} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a) :
    AnalyticAt ℂ (fun x => (f x, g x)) a :=
  hf.prod hg

private lemma h4s_analyticAt_fin3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f0 f1 f2 : E → ℂ} {a : E} (h0 : AnalyticAt ℂ f0 a) (h1 : AnalyticAt ℂ f1 a)
    (h2 : AnalyticAt ℂ f2 a) :
    AnalyticAt ℂ (fun x => (![f0 x, f1 x, f2 x] : Fin 3 → ℂ)) a := by
  have heq : (fun x => (![f0 x, f1 x, f2 x] : Fin 3 → ℂ)) =
      fun x => (f0 x • Pi.single (0 : Fin 3) (1 : ℂ) + f1 x • Pi.single (1 : Fin 3) (1 : ℂ)) +
        f2 x • Pi.single (2 : Fin 3) (1 : ℂ) := by
    funext x i; fin_cases i <;> simp
  rw [heq]; exact ((h0.smul analyticAt_const).add (h1.smul analyticAt_const)).add (h2.smul analyticAt_const)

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

private lemma h4s_contactTransPhase_ana_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {b : E → H2ContactPt} {q : E → F1PhasePt} {a : E}
    (hb : AnalyticAt ℂ b a) (hq : AnalyticAt ℂ q a) :
    AnalyticAt ℂ (fun x => h2ContactTransPhase (b x) (q x)) a := by
  obtain ⟨b1, bq0, bq1, bp0, bp1⟩ := h4s_contactPt_coords_ana hb
  have hy : ∀ i : Fin 3, AnalyticAt ℂ (fun x => (q x).1 i) a := fun i =>
    (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.fst ℂ F1Coord F1Coord)).analyticAt _).comp hq
  have hp : ∀ i : Fin 3, AnalyticAt ℂ (fun x => (q x).2 i) a := fun i =>
    (((ContinuousLinearMap.proj (R := ℂ) i).comp (ContinuousLinearMap.snd ℂ F1Coord F1Coord)).analyticAt _).comp hq
  exact h4s_analyticAt_prod
    (h4s_analyticAt_fin3 (((hy 0).add b1).sub ((bp0.mul (hy 1)).add (bp1.mul (hy 2))))
      ((hy 1).add bq0) ((hy 2).add bq1))
    (h4s_analyticAt_fin3 (hp 0) ((hp 1).add (bp0.mul (hp 0))) ((hp 2).add (bp1.mul (hp 0))))

private lemma h4s_transOp_fam {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω' : Set E} {U_in U_out : Set F1PhasePt} {m : ℤ} {b : E → H2ContactPt} {P : E → F1ZSym}
    (hOΩ' : IsOpen Ω') (hb : AnalyticOnNhd ℂ b Ω') (hOout : IsOpen U_out) (hCout : f1IsConic U_out)
    (hmaps : ∀ μ ∈ Ω', ∀ q ∈ U_out, h2ContactTransPhase (b μ) q ∈ U_in) (hP : h2FamilyIsAnalytic m Ω' U_in P) :
    h2FamilyIsAnalytic m Ω' U_out (fun μ => h2ContactTransOpLift (b μ) (P μ)) := by
  have hphase_ana : AnalyticOnNhd ℂ (fun p : E × F1PhasePt => h2ContactTransPhase (b p.1) p.2) (Ω' ×ˢ U_out) :=
    fun p hp => h4s_contactTransPhase_ana_at ((hb p.1 hp.1).comp analyticAt_fst) analyticAt_snd
  refine ⟨⟨hOΩ', hOout, hCout, fun μ hμ d hd q hq => hP.1.2.2.2.1 μ hμ d hd _ (hmaps μ hμ q hq),
    fun r => ⟨fun p hp => AnalyticAt.comp (f := fun z : E × F1PhasePt => (z.1, h2ContactTransPhase (b z.1) z.2))
        ((hP.1.2.2.2.2 r).1 (p.1, h2ContactTransPhase (b p.1) p.2) ⟨hp.1, hmaps p.1 hp.1 p.2 hp.2⟩)
        (h4s_analyticAt_prod analyticAt_fst (hphase_ana p hp)),
      fun μ hμ q hq c hc => by
        have hscale : h2ContactTransPhase (b μ) (q.1, c • q.2) = ((h2ContactTransPhase (b μ) q).1, c • (h2ContactTransPhase (b μ) q).2) :=
          Prod.ext rfl (funext fun i => by fin_cases i <;> simp [h2ContactTransPhase] <;> ring)
        simp only [f1ZPiece, h2ContactTransOpLift, hscale]; exact (hP.1.2.2.2.2 r).2 μ hμ _ (hmaps μ hμ q hq) c hc⟩⟩,
    fun S K hS hSsub hK hKsub => ?_⟩
  let K' : Set F1PhasePt := (fun p : E × F1PhasePt => h2ContactTransPhase (b p.1) p.2) '' (S ×ˢ K)
  obtain ⟨M, A, hM, hA, hG⟩ := hP.2 S K' hS hSsub
    ((hS.prod hK).image_of_continuousOn (hphase_ana.continuousOn.mono (Set.prod_mono hSsub hKsub)))
    (by rintro _ ⟨⟨μ, q⟩, ⟨hμ, hq⟩, rfl⟩; exact hmaps μ (hSsub hμ) q (hKsub hq))
  exact ⟨M, A, hM, hA, fun μ hμ => ⟨hM, hA, fun r q hq => (hG μ hμ).2.2 r (h2ContactTransPhase (b μ) q) ⟨(μ, q), ⟨hμ, hq⟩, rfl⟩⟩⟩

private lemma h4s_f1ZIsAnalytic_mono {m : ℤ} {U V : Set F1PhasePt} {P : F1ZSym}
    (hOV : IsOpen V) (hCV : f1IsConic V) (hsub : V ⊆ U) (hP : f1ZIsAnalytic m U P) :
    f1ZIsAnalytic m V P :=
  ⟨fun d hd q hq => hP.1 d hd q (hsub hq), hOV, hCV,
   fun r => ⟨(hP.2.2.2.1 r).1.mono hsub, fun q hq c hc => (hP.2.2.2.1 r).2 q (hsub hq) c hc⟩,
   fun K hK hKV => hP.2.2.2.2 K hK (hKV.trans hsub)⟩

private lemma s32a1_h2ContactTransPhase_homog (a : H2ContactPt) (q : F1PhasePt) (c : ℂ) :
    h2ContactTransPhase a (q.1, c • q.2) = ((h2ContactTransPhase a q).1, c • (h2ContactTransPhase a q).2) :=
  Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [h2ContactTransPhase, Pi.smul_apply, smul_eq_mul] <;> ring)
private lemma s32a1_h2ContactTransPhase_cont (a : H2ContactPt) : Continuous (h2ContactTransPhase a) := by
  unfold h2ContactTransPhase h2ContactTransBase
  exact Continuous.prodMk (continuous_pi fun i => by fin_cases i <;> fun_prop)
    (continuous_pi fun i => by fin_cases i <;> fun_prop)

private lemma s32a1_localOpMap_comp {V1 V2 V3 : Set F1PhasePt}
    {φ1 φ2 : F1ZSym → F1ZSym} {Φ1 Φ2 Φ12 : F1PhasePt → F1PhasePt}
    (hMap2 : Set.MapsTo Φ2 V3 V2) (hComp : ∀ q ∈ V3, Φ1 (Φ2 q) = Φ12 q)
    (h1 : f1IsLocalOpMap V1 V2 φ1 (fun f q => f (Φ1 q)))
    (h2 : f1IsLocalOpMap V2 V3 φ2 (fun f q => f (Φ2 q))) :
    f1IsLocalOpMap V1 V3 (fun P => φ2 (φ1 P)) (fun f q => f (Φ12 q)) :=
  ⟨fun P Q hPQ => h2.1 _ _ (h1.1 P Q hPQ),
   fun d q hq => (h2.1 _ _ h1.2.1 d q hq).trans (h2.2.1 d q hq),
   fun P Q d q hq => (h2.1 _ _ (h1.2.2.1 P Q) d q hq).trans (h2.2.2.1 _ _ d q hq),
   fun c P d q hq => (h2.1 _ _ (h1.2.2.2.1 c P) d q hq).trans (h2.2.2.2.1 c _ d q hq),
   fun m P hP =>
     let a1 := h1.2.2.2.2.1 m P hP
     let a2 := h2.2.2.2.2.1 m _ a1.1
     ⟨a2.1, fun q hq => by dsimp only; rw [a2.2 q hq]; dsimp only; rw [a1.2 _ (hMap2 hq)]; dsimp only; rw [hComp q hq]⟩,
   fun m n P Q hP hQ d q hq =>
     (h2.1 _ _ (h1.2.2.2.2.2.1 m n P Q hP hQ) d q hq).trans
       (h2.2.2.2.2.2.1 m n _ _ (h1.2.2.2.2.1 m P hP).1 (h1.2.2.2.2.1 n Q hQ).1 d q hq),
   fun m P hP d q hq =>
     (h2.1 _ _ (h1.2.2.2.2.2.2 m P hP) d q hq).trans
       (h2.2.2.2.2.2.2 m _ (h1.2.2.2.2.1 m P hP).1 d q hq)⟩

private lemma s32a1_h2ContactTrans_sheafLocal (hH2 : T_h_2_contact_factor_v1)
    (a : H2ContactPt) (U V : Set F1PhasePt) (hUs : U ⊆ f1ConicSector)
    (_hMap : Set.MapsTo (h2ContactTransPhase a) V U) :
    f1IsSheafLocalOpMap U V (h2ContactTransOpLift a) (h2ContactTransPhase a) := by
  intro V_src V_tgt hVso hVsc hVs hVto hVtc _ hMv
  have hLoc := ((hH2.1 a).2.2.2.2.2 V_src hVso hVsc (hVs.trans hUs)).2.2.2.1
  have hSub : V_tgt ⊆ h2ContactTransPhase a ⁻¹' V_src := fun _ h => hMv h
  have hMono : ∀ m P, f1ZIsAnalytic m (h2ContactTransPhase a ⁻¹' V_src) P → f1ZIsAnalytic m V_tgt P :=
    fun m P hP => h4s_f1ZIsAnalytic_mono hVto hVtc hSub hP
  have hEqM : ∀ {P Q}, f1ZEqOn (h2ContactTransPhase a ⁻¹' V_src) P Q → f1ZEqOn V_tgt P Q :=
    fun h d q hq => h d q (hSub hq)
  exact ⟨fun P Q hPQ => hEqM (hLoc.1 P Q hPQ), hEqM hLoc.2.1,
    fun P Q => hEqM (hLoc.2.2.1 P Q), fun c P => hEqM (hLoc.2.2.2.1 c P),
    fun m P hP => ⟨hMono m _ (hLoc.2.2.2.2.1 m P hP).1, fun q hq => (hLoc.2.2.2.2.1 m P hP).2 q (hSub hq)⟩,
    fun m n P Q hP hQ => hEqM (hLoc.2.2.2.2.2.1 m n P Q hP hQ),
    fun m P hP => hEqM (hLoc.2.2.2.2.2.2 m P hP)⟩


/-- Change the output coordinate of the selected native pair back to the
same actual old chart. Both actions are translations of the SAME k/kInv.
The named phase expressions are the literal compositions, not new maps. -/
private theorem uncenterActualChosenSheafPair (hH2 : T_h_2_contact_factor_v1)
    (a₀ : H2ContactPt) (Us U0 Ur : Set F1PhasePt)
    (P Pinv : F1PhasePt → F1PhasePt) (k kInv : F1ZSym → F1ZSym)
    (hU0 : U0 ⊆ f1ConicSector)
    (hK : f1IsSheafLocalOpMap Us U0 k P)
    (hKi : f1IsSheafLocalOpMap U0 Ur kInv Pinv) :
    let aInv : H2ContactPt :=
      (-a₀.1 - (a₀.2.2 0 * a₀.2.1 0 + a₀.2.2 1 * a₀.2.1 1), fun i => -a₀.2.1 i, fun i => -a₀.2.2 i)
    let Ut := h2ContactTransPhase aInv ⁻¹' U0
    f1IsSheafLocalOpMap Us Ut (fun M => h2ContactTransOpLift aInv (k M))
      (fun q => P (h2ContactTransPhase aInv q)) ∧
    f1IsSheafLocalOpMap Ut Ur (fun M => kInv (h2ContactTransOpLift a₀ M))
      (fun q => h2ContactTransPhase a₀ (Pinv q)) := by
  intro aInv Ut
  have hT := hH2.1 a₀
  have hLR (q : F1PhasePt) : h2ContactTransPhase aInv (h2ContactTransPhase a₀ q) = q :=
    (hT.2.2.2.2.1 q).1
  have hRL (q : F1PhasePt) : h2ContactTransPhase a₀ (h2ContactTransPhase aInv q) = q :=
    (hT.2.2.2.2.1 q).2.1
  have hUt : Ut ⊆ f1ConicSector := by
    intro q hq
    have hz := hU0 hq
    change (h2ContactTransPhase aInv q).2 0 ≠ 0 at hz
    change q.2 0 ≠ 0
    rwa [(hH2.1 aInv).2.2.2.2.1 q |>.2.2] at hz
  have hPull (N : Set F1PhasePt) (hNo : IsOpen N) (hNc : f1IsConic N) (hN : N ⊆ Ut) :
      let N0 := h2ContactTransPhase a₀ ⁻¹' N
      IsOpen N0 ∧ f1IsConic N0 ∧ N0 ⊆ U0 ∧
        MapsTo (h2ContactTransPhase aInv) N N0 ∧ MapsTo (h2ContactTransPhase a₀) N0 N := by
    intro N0
    refine ⟨hNo.preimage (s32a1_h2ContactTransPhase_cont a₀),?_,?_,?_,fun q hq => hq⟩
    · intro q hq t ht
      change h2ContactTransPhase a₀ (q.1,t • q.2) ∈ N
      rw [s32a1_h2ContactTransPhase_homog]
      exact hNc _ hq t ht
    · intro q hq
      have h := hN hq
      change h2ContactTransPhase aInv (h2ContactTransPhase a₀ q) ∈ U0 at h
      rwa [hLR] at h
    · intro q hq
      change h2ContactTransPhase a₀ (h2ContactTransPhase aInv q) ∈ N
      rwa [hRL]
  constructor
  · intro Ms Mt hMso hMsc hMs hMto hMtc hMt hM
    let Mt0 := h2ContactTransPhase a₀ ⁻¹' Mt
    obtain ⟨hM0o,hM0c,hM0,hMap,_⟩ := hPull Mt hMto hMtc hMt
    have hP0 : MapsTo P Mt0 Ms := by
      intro q hq
      have h := hM hq
      change P (h2ContactTransPhase aInv (h2ContactTransPhase a₀ q)) ∈ Ms at h
      rwa [hLR] at h
    exact s32a1_localOpMap_comp hMap (fun _ _ => rfl)
      (hK Ms Mt0 hMso hMsc hMs hM0o hM0c hM0 hP0)
      (s32a1_h2ContactTrans_sheafLocal hH2 aInv U0 Ut hU0
        (fun _ h => h) Mt0 Mt hM0o hM0c hM0 hMto hMtc hMt hMap)
  · intro Mt Mr hMto hMtc hMt hMro hMrc hMr hM
    let Mt0 := h2ContactTransPhase a₀ ⁻¹' Mt
    obtain ⟨hM0o,hM0c,hM0,_,hMap⟩ := hPull Mt hMto hMtc hMt
    have hP0 : MapsTo Pinv Mr Mt0 := fun q hq => hM hq
    exact s32a1_localOpMap_comp hP0 (fun _ _ => rfl)
      (s32a1_h2ContactTrans_sheafLocal hH2 a₀ Ut U0 hUt
        (fun q hq => by change h2ContactTransPhase aInv (h2ContactTransPhase a₀ q) ∈ U0; rwa [hLR])
        Mt Mt0 hMto hMtc hMt hM0o hM0c hM0 hMap)
      (hKi Mt0 Mr hM0o hM0c hM0 hMro hMrc hMr hP0)

private theorem s3NativeWindowPull
    (a aInv : H2ContactPt) (U0 : Set F1PhasePt)
    (hLR : ∀ q, h2ContactTransPhase aInv (h2ContactTransPhase a q) = q)
    (hRL : ∀ q, h2ContactTransPhase a (h2ContactTransPhase aInv q) = q)
    (N : Set F1PhasePt) (hNo : IsOpen N) (hNc : f1IsConic N)
    (hN : N ⊆ h2ContactTransPhase aInv ⁻¹' U0) :
    let N0 := h2ContactTransPhase a ⁻¹' N
    IsOpen N0 ∧ f1IsConic N0 ∧ N0 ⊆ U0 ∧
      MapsTo (h2ContactTransPhase aInv) N N0 ∧ MapsTo (h2ContactTransPhase a) N0 N := by
  intro N0
  refine ⟨hNo.preimage (s32a1_h2ContactTransPhase_cont a),?_,?_,?_,fun _ h => h⟩
  · intro q hq t ht
    change h2ContactTransPhase a (q.1,t • q.2) ∈ N
    rw [s32a1_h2ContactTransPhase_homog]
    exact hNc _ hq t ht
  · intro q hq
    have h := hN hq
    change h2ContactTransPhase aInv (h2ContactTransPhase a q) ∈ U0 at h
    rwa [hLR] at h
  · intro q hq
    change h2ContactTransPhase a (h2ContactTransPhase aInv q) ∈ N
    rwa [hRL]

/-- Same source-center choice, unchanged k/kInv. Upgrade the known
uncentering of the local sheaf maps by retaining the corresponding
restricted analytic families on those exact same phase windows. -/
theorem S_h_4c2d_enriched_pair_native_uncenter_family_v1_v1 (hH2 : T_h_2_contact_factor_v1) : T_h_4c2d_enriched_pair_native_uncenter_family_v1 := by
  intro E _ _ Ω₀ a Us U0 Ur k kInv P Pinv hU0 hK hKi aInv Ut
  have hT := hH2.1 a
  have hLR (q : F1PhasePt) : h2ContactTransPhase aInv (h2ContactTransPhase a q) = q :=
    (hT.2.2.2.2.1 q).1
  have hRL (q : F1PhasePt) : h2ContactTransPhase a (h2ContactTransPhase aInv q) = q :=
    (hT.2.2.2.2.1 q).2.1
  constructor
  · constructor
    · intro p hp
      exact (uncenterActualChosenSheafPair hH2 a Us U0 Ur (P p) (Pinv p) (k p) (kInv p)
        hU0 (hK.sheaf p hp) (hKi.sheaf p hp)).1
    · intro Ω N W m X hΩ hΩ₀ hNo hNc hN hWo hWc hW hPhase hX
      let W0 := h2ContactTransPhase a ⁻¹' W
      obtain ⟨hW0o,hW0c,hW0sub,hBack,_⟩ := s3NativeWindowPull a aInv U0 hLR hRL W hWo hWc hW
      have hP0 : ∀ p ∈ Ω, MapsTo (P p) W0 N := by
        intro p hp q hq
        have hqW : h2ContactTransPhase a q ∈ W := hq
        have hm : P p (h2ContactTransPhase aInv (h2ContactTransPhase a q)) ∈ N :=
          hPhase p hp hqW
        rwa [hLR] at hm
      have hKX := hK.family Ω N W0 m X hΩ hΩ₀ hNo hNc hN hW0o hW0c hW0sub hP0 hX
      exact h4s_transOp_fam (b := fun _ => aInv) hΩ analyticOnNhd_const hWo hWc
        (fun _ _ _ hq => hBack hq) hKX
  · constructor
    · intro p hp
      exact (uncenterActualChosenSheafPair hH2 a Us U0 Ur (P p) (Pinv p) (k p) (kInv p)
        hU0 (hK.sheaf p hp) (hKi.sheaf p hp)).2
    · intro Ω N W m X hΩ hΩ₀ hNo hNc hN hWo hWc hW hPhase hX
      let N0 := h2ContactTransPhase a ⁻¹' N
      obtain ⟨hN0o,hN0c,hN0sub,_,hFwd⟩ := s3NativeWindowPull a aInv U0 hLR hRL N hNo hNc hN
      have hX0 := h4s_transOp_fam (b := fun _ => a) hΩ analyticOnNhd_const hN0o hN0c
        (fun _ _ _ hq => hFwd hq) hX
      have hPi0 : ∀ p ∈ Ω, MapsTo (Pinv p) W N0 := fun p hp _ hq => hPhase p hp hq
      exact hKi.family Ω N0 W m _ hΩ hΩ₀ hN0o hN0c hN0sub hWo hWc hW hPi0 hX0

end ProjectiveTwistorEinsteinGerms.Cards
end
