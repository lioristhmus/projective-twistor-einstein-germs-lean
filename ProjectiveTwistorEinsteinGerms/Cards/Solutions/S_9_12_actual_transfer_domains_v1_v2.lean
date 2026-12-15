module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_actual_transfer_domains_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- Atlas and phase lemmas from the solution of the actual roundtrip phase parents.
private lemma ar_atlasCoord_overlap {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : ι × (Fin 5 → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have hback : atlasCoord φ p i ∈ O i p.1 := hAt.2.2.2.2.1 p.1 i hi
  have hinv : φ i p.1 (atlasCoord φ p i) = p.2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have htr := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord φ p i) hback (by rw [hinv]; exact hj)
  exact ⟨htr.1, by rw [← htr.2, hinv]; rfl⟩

private lemma ar_atlasHolAt_inChart {ι : Type} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {g : E → ι × (Fin 5 → ℂ)} {x₀ : E} {k i : ι}
    (hk : IsAtlasHolAt O φ g x₀ k) (hi : AtlasInChart O (g x₀) i) :
    IsAtlasHolAt O φ g x₀ i := by
  have hki := ar_atlasCoord_overlap hAt hk.1.self_of_nhds hi
  have hevO : ∀ᶠ x in 𝓝 x₀, atlasCoord φ (g x) k ∈ O k i :=
    hk.2.continuousAt.preimage_mem_nhds ((hAt.2.1 k i).1.mem_nhds hki.1)
  refine ⟨?_, ?_⟩
  · filter_upwards [hk.1, hevO] with x h1 h2
    exact (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 h1 h2).1
  · have hEq : (fun x => atlasCoord φ (g x) i) =ᶠ[𝓝 x₀] fun x => φ k i (atlasCoord φ (g x) k) := by
      filter_upwards [hk.1, hevO] with x h1 h2
      exact (hAt.2.2.2.2.2.2.1 (g x).1 k i (g x).2 h1 h2).2.symm
    have hComp : DifferentiableAt ℂ (fun x => φ k i (atlasCoord φ (g x) k)) x₀ := by
      simpa only [Function.comp_def] using
        (((hAt.2.2.2.1 k i) _ hki.1).differentiableAt ((hAt.2.1 k i).1.mem_nhds hki.1)).comp x₀ hk.2
    exact hComp.congr_of_eventuallyEq hEq

private lemma h4c2_f1PhaseToContact_smul_roundtrip (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
  funext i; fin_cases i <;>
    simp [f1PhaseToContact, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]

private theorem h4c2_f1ContactToPhase_smul_roundtrip (y : P9Pt) (t c : ℂ) :
    ((f1ContactToPhase y t).1, c • (f1ContactToPhase y t).2) = f1ContactToPhase y (c * t) := by
  refine Prod.ext rfl (funext fun i => by
    fin_cases i <;> simp [f1ContactToPhase, Pi.smul_apply, smul_eq_mul, mul_assoc])

private lemma h4c2_continuousOn_f1PhaseToContact_roundtrip :
    ContinuousOn f1PhaseToContact f1ConicSector := by
  intro q hq
  refine (continuousAt_pi.mpr fun i => ?_).continuousWithinAt
  fin_cases i
  · change ContinuousAt (fun x : F1PhasePt => x.1 0) q
    exact ((continuous_apply 0).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.1 1) q
    exact ((continuous_apply 1).comp continuous_fst).continuousAt
  · change ContinuousAt (fun x : F1PhasePt => x.2 1 / x.2 0) q
    exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.2 2 / x.2 0) q
    exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
      ((continuous_apply 0).comp continuous_snd).continuousAt hq
  · change ContinuousAt (fun x : F1PhasePt => x.1 2) q
    exact ((continuous_apply 2).comp continuous_fst).continuousAt

private lemma h4c2_continuous_f1ContactToPhase_roundtrip :
    Continuous (fun p : P9Pt × ℂ => f1ContactToPhase p.1 p.2) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.1 0); exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 1); exact (continuous_apply 1).comp continuous_fst
    · change Continuous (fun p : P9Pt × ℂ => p.1 4); exact (continuous_apply 4).comp continuous_fst
  · fin_cases i
    · change Continuous (fun p : P9Pt × ℂ => p.2); exact continuous_snd
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 2)
      exact continuous_snd.mul ((continuous_apply 2).comp continuous_fst)
    · change Continuous (fun p : P9Pt × ℂ => p.2 * p.1 3)
      exact continuous_snd.mul ((continuous_apply 3).comp continuous_fst)

private theorem phase_contact_map_smul {ι κ : Type} {O : IndependentOperatorTuple ι}
    {h : CalibratedAffineHom ι κ} {i : ι} {j : κ} (q : F1PhasePt) {c : ℂ} (hc : c ≠ 0) :
    opCompPhaseMap O h i j (q.1,c • q.2) =
      ((opCompPhaseMap O h i j q).1,c • (opCompPhaseMap O h i j q).2) := by
  simp only [opCompPhaseMap,h4c2_f1PhaseToContact_smul_roundtrip _ hc,
    h4c2_f1ContactToPhase_smul_roundtrip,Pi.smul_apply,smul_eq_mul]
  congr 1
  ring

-- The same angular charts as in the solution of the actual module pair.
private theorem angle_eta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q := by
  funext i
  fin_cases i <;> rfl

private def transferAngle (σ τ : P1P1Chart) (q : H3ModQ) : H3ModQ :=
  let r := p1p1Coord σ τ (q 0, q 1)
  ![r.1, r.2]

private def angleDomain (σ τ : P1P1Chart) : Set H3ModQ :=
  {q | (σ.1 ≠ τ.1 → q 0 ≠ 0) ∧ (σ.2 ≠ τ.2 → q 1 ≠ 0)}

private theorem angle_open (σ τ : P1P1Chart) : IsOpen (angleDomain σ τ) := by
  have h (a b : Bool) (i : Fin 2) : IsOpen {q : H3ModQ | a ≠ b → q i ≠ 0} := by
    by_cases he : a = b
    · simp [he]
    · simpa [he] using (isOpen_ne.preimage (continuous_apply i) :
        IsOpen {q : H3ModQ | q i ≠ 0})
  exact (h σ.1 τ.1 0).inter (h σ.2 τ.2 1)

private theorem angle_an (σ τ : P1P1Chart) :
    AnalyticOnNhd ℂ (transferAngle σ τ) (angleDomain σ τ) := by
  intro q hq
  have h (a b : Bool) (i : Fin 2) (hi : a ≠ b → q i ≠ 0) :
      AnalyticAt ℂ (fun v : H3ModQ => p1FactorCoord a b (v i)) q := by
    have hp : AnalyticAt ℂ (fun v : H3ModQ => v i) q :=
      (ContinuousLinearMap.proj (R := ℂ) i).analyticAt q
    by_cases he : a = b
    · simp only [p1FactorCoord, ite_eq_left he]
      exact hp
    · simp only [p1FactorCoord, ite_eq_right he]
      exact hp.inv (hi he)
  apply analyticAt_pi_iff.mpr
  intro l
  fin_cases l
  · exact h _ _ 0 hq.1
  · exact h _ _ 1 hq.2

private theorem angle_cancel (σ τ : P1P1Chart) (q : H3ModQ) :
    transferAngle τ σ (transferAngle σ τ q) = q := by
  have e (a b : Bool) (z : ℂ) : p1FactorCoord b a (p1FactorCoord a b z) = z := by
    by_cases h : a = b
    · simp [p1FactorCoord, h]
    · simp [p1FactorCoord, h, Ne.symm h]
  funext i
  fin_cases i
  · exact e _ _ _
  · exact e _ _ _
private theorem openCone {W : Set H3ModQ} (h : IsOpen W) : IsOpen (h1SymbolCone W) :=
  (h.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private theorem coneOverlap {ι : Type} {Q : IndependentOperatorTuple ι} {x : MPt}
    {i j : ι} {σ τ : P1P1Chart} {U U' : Set F1PhasePt} {W Z : Set H3ModQ}
    (hAt : IsHoloAtlas 5 Q.UY Q.OY Q.phiY)
    (hSky : IsSkyAt Q.OY Q.phiY Q.alphaY Q.cY Q.Q x)
    (hi : Q.modPatch i = σ) (hj : Q.modPatch j = τ)
    (hL : OpModDomLiftsInto Q x i U (h1SymbolCone W))
    (hR : OpModDomLiftsInto Q x j U' (h1SymbolCone Z))
    (hU : U ⊆ Q.OOp i j)
    (hd : W ⊆ angleDomain σ τ) (hm : MapsTo (transferAngle σ τ) W Z) :
    h1SymbolCone W ⊆ opModDomOv Q x i j ∧
    ∀ p ∈ h1SymbolCone W, (p1p1Coord (Q.modPatch i) (Q.modPatch j) p.1,p.2) ∈ h1SymbolCone Z := by
  subst σ τ
  have hmap : ∀ p ∈ h1SymbolCone W,
      (p1p1Coord (Q.modPatch i) (Q.modPatch j) p.1,p.2) ∈ h1SymbolCone Z :=
    fun p hp => ⟨hm hp.1,hp.2⟩
  refine ⟨?_,hmap⟩
  intro p hp
  let σ := Q.modPatch i
  let τ := Q.modPatch j
  let v := p1p1Coord σ τ p.1
  have hD := hd hp.1
  have hSame : P1P1Same σ.1 σ.2 p.1 τ.1 τ.2 v := by
    constructor
    · by_cases h : σ.1 = τ.1
      · exact Or.inl ⟨h, by simp [v, p1p1Coord, p1FactorCoord, h]⟩
      · exact Or.inr ⟨h, hD.1 h, by simp [v, p1p1Coord, p1FactorCoord, h]⟩
    · by_cases h : σ.2 = τ.2
      · exact Or.inl ⟨h, by simp [v, p1p1Coord, p1FactorCoord, h]⟩
      · exact Or.inr ⟨h, hD.2 h, by simp [v, p1p1Coord, p1FactorCoord, h]⟩
  have hEq := hSky.1 _ _ _ _ _ _ hSame
  have hj' := (hR.2.2.2.2.2.2 _ (hmap p hp)).1
  have hl := hL.2.2.2.2.2.2 p hp
  refine ⟨hL.2.2.2.2.2.1 hp,hD.1,hD.2,hl.1,?_,hU hl.2,hR.2.2.2.2.2.1 (hmap p hp)⟩
  exact (hAt.2.2.2.2.2.2.1 _ _ j _ hEq.1 (by rw [hEq.2]; exact hj')).1


private lemma h2b_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (h2b_cal hO).1.1
private lemma h2b_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private lemma h2b_mod0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι} (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleAtV2 O 0 := let ⟨_, hWn, _, hMod, _⟩ := h2b_locMod hO; hMod 0 (mem_of_mem_nhds hWn)

private theorem oldPhase {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) (l i : ι) :
    let θ := f1ContactSymplect (O.phiY l i) (O.cY l i)
    ContinuousOn θ (O.OOp l i) ∧
    (∀ q : F1PhasePt, ∀ t : ℂ, t ≠ 0 → θ (q.1,t • q.2) = ((θ q).1,t • (θ q).2)) := by
  intro θ
  have atO := h2b_at hO
  have lin : IsHoloLineBundle O.UY O.OY O.phiY O.cY := (h2b_cal hO).1.2.1.1
  have nz : ∀ x ∈ O.OY l i, O.cY l i x ≠ 0 := by
    intro x hx
    have e := lin.2.2 l i l x hx (atO.2.2.2.2.1 _ _ hx)
    rw [lin.2.1 _ _ ((atO.2.1 _ _).2 hx)] at e
    exact right_ne_zero_of_mul (e.symm ▸ one_ne_zero)
  have pr := h4c2_continuousOn_f1PhaseToContact_roundtrip.mono
    (((hO.1.2.1 l i).2.2).trans (hO.2.2.2.2.1 l).1)
  have ma := (hO.2.2.2.2.2.1 l i).1
  have ca := (atO.2.2.2.1 l i).continuousOn.comp pr ma
  have cb := (lin.1 l i).continuousOn.comp pr ma
  constructor
  · exact h4c2_continuous_f1ContactToPhase_roundtrip.comp_continuousOn
      (ca.prodMk ((cb.inv₀ (fun _ h => nz _ (ma h))).mul
        ((continuous_apply 0).comp continuous_snd).continuousOn))
  · intro q t ht
    simp only [θ,f1ContactSymplect,h4c2_f1PhaseToContact_smul_roundtrip _ ht,
      h4c2_f1ContactToPhase_smul_roundtrip,Pi.smul_apply,smul_eq_mul]
    congr 1
    ring

private theorem phaseScales {U : Set F1PhasePt} {x : P9Pt} (hc : f1IsConic U)
    (hx : f1ContactToPhase x 1 ∈ U) (t : ℂ) (ht : t ≠ 0) : f1ContactToPhase x t ∈ U := by
  simpa only [h4c2_f1ContactToPhase_smul_roundtrip, mul_one] using hc _ hx t ht

-- Test the normalized lift at height one and use conicity for every other lift.
private theorem angleParent {ι : Type} {Λ : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) (i : ι) (u : ℂ × ℂ)
    {Y : Set F1PhasePt} (yo : IsOpen Y) (yc : f1IsConic Y) (ys : Y ⊆ O.UOp i)
    (hu : (u,1) ∈ O.modDom 0 i) (hy : f1ContactToPhase (h912LegCoordV1 O i u) 1 ∈ Y) :
    ∃ X ∈ 𝓝 (![u.1,u.2] : H3ModQ), ∀ X' : Set H3ModQ, IsOpen X' → X' ⊆ X →
      OpModDomLiftsInto O 0 i Y (h1SymbolCone X') := by
  let σ := O.modPatch i
  have law := h2b_mod0 hO
  have hchart := ((law.2.1 i u 1).mp hu).2
  obtain ⟨D,hD,hQ⟩ := (h2b_cal hO).1.2.2.1
  obtain ⟨j,hj⟩ := hQ σ.1 σ.2 (0,u) ⟨mem_of_mem_nhds hD,mem_univ _⟩
  have hol := ar_atlasHolAt_inChart (h2b_at hO) hj hchart
  let z := (![u.1,u.2] : H3ModQ)
  have cq : Continuous (fun q : H3ModQ => (q 0,q 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have cY : ContinuousAt (fun q : H3ModQ => h912LegCoordV1 O i (q 0,q 1)) z :=
    ContinuousAt.comp (f := fun q : H3ModQ => ((0 : MPt),q 0,q 1)) (x := z)
      hol.2.continuousAt (continuous_const.prodMk cq).continuousAt
  have cL : ContinuousAt (fun q : H3ModQ =>
      f1ContactToPhase (h912LegCoordV1 O i (q 0,q 1)) 1) z :=
    h4c2_continuous_f1ContactToPhase_roundtrip.continuousAt.comp (cY.prodMk continuousAt_const)
  let X := {q : H3ModQ | ((q 0,q 1),1) ∈ O.modDom 0 i} ∩
    {q : H3ModQ | f1ContactToPhase (h912LegCoordV1 O i (q 0,q 1)) 1 ∈ Y}
  have hx : X ∈ 𝓝 z :=
    inter_mem ((cq.prodMk continuous_const).continuousAt.preimage_mem_nhds
      ((law.1 i).1.mem_nhds hu)) (cL.preimage_mem_nhds (yo.mem_nhds hy))
  refine ⟨X,hx,?_⟩
  intro X' ho hs
  have chart : ∀ p ∈ h1SymbolCone X',
      AtlasInChart O.OY (O.Q 0 σ.1 σ.2 p.1) i :=
    fun p h => ((law.2.1 i p.1 1).mp (hs h.1).1).2
  refine ⟨yo,yc,ys,openCone ho,fun _ h => ⟨h.2,fun _ ht => ⟨h.1,mul_ne_zero ht h.2⟩⟩,
    fun p h => (law.2.1 i _ _).mpr ⟨h.2,chart p h⟩,?_⟩
  exact fun p h => ⟨chart p h,phaseScales yc (hs h.1).2 p.2 h.2⟩

-- The actual graph in the rooted window restricts in both directions.
private theorem pairRestrict {ι κ : Type} {O : IndependentOperatorTuple ι}
    {I : IndependentOperatorTuple κ} {h : CalibratedAffineHom ι κ}
    {k : ι → κ → F1ZSym → F1ZSym} (P : H4FinitePhysicalParentV1 O I h k)
    {L K : Set H3ModQ} (lo : IsOpen L) (ko : IsOpen K)
    (ls : L ⊆ P.source) (ks : K ⊆ P.target)
    (lk : MapsTo P.angleInv L K) (kl : MapsTo P.angle K L) :
    OpCompModBiPair O I h P.i P.j (h1SymbolCone L) (h1SymbolCone K) := by
  have sc {V : Set H3ModQ} : ∀ pt ∈ h1SymbolCone V, pt.2 ≠ 0 ∧
      ∀ t : ℂ, t ≠ 0 → (pt.1,t * pt.2) ∈ h1SymbolCone V :=
    fun _ hp => ⟨hp.2,fun _ ht => ⟨hp.1,mul_ne_zero ht hp.2⟩⟩
  refine ⟨⟨openCone lo,sc,fun _ hp => P.spec.2.2.2.1 ⟨ls hp.1,hp.2⟩,
    openCone ko,sc,fun _ hp => P.spec.2.2.2.2.1 ⟨ks hp.1,hp.2⟩,?_⟩,?_⟩
  · intro p hp
    let q := (![p.1.1,p.1.2] : H3ModQ)
    exact ⟨(P.angle q 0,P.angle q 1),⟨by rw [angle_eta]; exact kl hp.1,hp.2⟩,
      (P.spec.2.2.2.2.2.2.2.1 q (ks hp.1)).2.2⟩
  · intro p hp
    let q := (![p.1.1,p.1.2] : H3ModQ)
    let w := P.angleInv q
    have hw : w ∈ K := lk hp.1
    have he := (P.spec.2.2.2.2.2.2.2.2.1 q (ls hp.1)).2
    refine ⟨(w 0,w 1),⟨by rw [angle_eta]; exact hw,hp.2⟩,?_⟩
    have hed := (P.spec.2.2.2.2.2.2.2.1 w (ks hw)).2.2
    simpa [w,he,q] using hed

private theorem memAtEq {α : Type} {x y : α} {D : Set α} (e : x = y) (h : y ∈ D) : x ∈ D :=
  e.symm ▸ h

set_option maxHeartbeats 2000000 in
/-- Cut the phase cones first. Work in the common middle angular chart
and pull the resulting open set back by each actual inverse angle. -/
theorem S_9_12_actual_transfer_domains_v1_v2 : T_9_12_actual_transfer_domains_v1 := by
  intro E ι κ δ α β _ _ _ _ _ Λ O J I r c d rs rt Cs Ct W Z i a b u v w B S U V D p G H A k
    hO hJ hI ref h0 label phase ar edge hp hu M₀ T₀ oM₀ cM₀ mM₀ oT₀ cT₀ mT₀ X₀ hX₀ L₀ hL₀ K₀ hK₀
    l θ Φ Ψ Source Target
  obtain ⟨R,ia,ib,cent,ang,marks,Vs,Vt,os,ot,vs,wt,ss,st,_,_,pair⟩ := ar
  obtain ⟨_,_,un,_,_,F,F',fo,fc,fd,fu,go,gc,gd,gu,ci,co,_,_,lf,rg,sc⟩ := phase
  obtain ⟨_,_,uv,vu,_,_,e,_,_,_,_,hsc⟩ := label
  let x := h912LegCoordV1 O i u
  let y := h912LegCoordV1 J a v
  let z := h912LegCoordV1 I b w
  let Y := D ∩ O.OOp i l
  let N := V ∩ H p ⁻¹' Y
  let M := (F ∩ M₀ ∩ O.OOp l i) ∩ θ ⁻¹' Y
  let T := (F' ∩ T₀) ∩ Φ ⁻¹' M
  have yo : IsOpen Y := edge.innerOpen.inter (hO.1.2.1 i l).1
  have yc : f1IsConic Y := fun q h t ht =>
    ⟨edge.innerConic q h.1 t ht,(hO.1.2.1 i l).2.1 q h.2 t ht⟩
  have ym (t : ℂ) (ht : t ≠ 0) : f1ContactToPhase x t ∈ Y :=
    ⟨phaseScales edge.innerConic hu t ht,(hsc t ht).2.2.2.2.1⟩
  have hH : ContinuousOn (H p) V :=
    edge.rev.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ h => ⟨hp,h⟩)
  have no : IsOpen N := hH.isOpen_inter_preimage edge.rev.tgtOpen yo
  have nc : f1IsConic N := by
    intro q h t ht
    refine ⟨edge.rev.tgtConic q h.1 t ht,?_⟩
    change H p (q.1,t • q.2) ∈ Y
    rw [edge.rev.homog p hp q h.1 t ht]
    exact yc _ h.2 t ht
  have yn : MapsTo (G p) Y N := by
    intro q h
    refine ⟨edge.innerMaps p hp h.1,?_⟩
    change H p (G p q) ∈ Y
    rw [edge.left p hp q (edge.innerSub h.1)]
    exact h
  obtain ⟨ct,ht⟩ := oldPhase hO l i
  have mo : IsOpen M := (ct.mono inter_subset_right).isOpen_inter_preimage
    ((fo.inter oM₀).inter (hO.1.2.1 l i).1) yo
  have mc : f1IsConic M := by
    intro q h t hne
    refine ⟨⟨⟨fc _ h.1.1.1 t hne,cM₀ _ h.1.1.2 t hne⟩,(hO.1.2.1 l i).2.1 _ h.1.2 t hne⟩,?_⟩
    change θ (q.1,t • q.2) ∈ Y
    rw [show θ (q.1,t • q.2) = _ from ht q t hne]
    exact yc _ h.2 t hne
  have mm (t : ℂ) (hne : t ≠ 0) : f1ContactToPhase y t ∈ M := by
    obtain ⟨_,_,_,_,_,hl,he,_⟩ := hsc t hne
    refine ⟨⟨⟨(sc t hne).1,phaseScales cM₀ mM₀ t hne⟩,hl⟩,?_⟩
    change θ (f1ContactToPhase y t) ∈ Y
    change θ (f1ContactToPhase y t) = f1ContactToPhase x ((O.cY l i y)⁻¹ * t) at he
    have hx := (hO.2.2.2.2.1 i).1 ((hO.1.2.1 i l).2.2 ((hO.2.2.2.2.2.1 l i).2 hl))
    change θ (f1ContactToPhase y t) ∈ f1ConicSector at hx
    rw [he] at hx ⊢
    exact ym _ hx
  have to' : IsOpen T := (co.mono inter_subset_left).isOpen_inter_preimage (go.inter oT₀) mo
  have tc : f1IsConic T := by
    intro q h t hne
    refine ⟨⟨gc _ h.1.1 t hne,cT₀ _ h.1.2 t hne⟩,?_⟩
    change opCompPhaseMap J c.affHom a b (q.1,t • q.2) ∈ M
    rw [phase_contact_map_smul q hne]
    exact mc _ h.2 t hne
  have aux (s : ℂ) (hs : s ≠ 0) :
      f1ContactToPhase z ((c.affHom.unit a b y)⁻¹ * s) ∈ T := by
    obtain ⟨_,hf,hf',_⟩ := sc s hs
    refine ⟨⟨hf,phaseScales cT₀ mT₀ _ (mul_ne_zero (inv_ne_zero un) hs)⟩,?_⟩
    exact (by have hm := memAtEq hf' (mm s hs); exact hm)
  have tm (t : ℂ) (hne : t ≠ 0) : f1ContactToPhase z t ∈ T := by
    have he := aux (c.affHom.unit a b y * t) (mul_ne_zero un hne)
    rwa [inv_mul_cancel_left₀ un] at he
  -- The target restriction must also be imposed on the intermediate
  -- side, to retain both directions of the roundtrip.
  let M' := M ∩ Ψ ⁻¹' T
  have mf : M ⊆ F := fun _ h => h.1.1.1
  have mo' : IsOpen M' := (ci.mono mf).isOpen_inter_preimage mo to'
  have mc' : f1IsConic M' := by
    intro q h t hne
    refine ⟨mc _ h.1 t hne,?_⟩
    change opCompPhaseMap I d.affHom b a (q.1,t • q.2) ∈ T
    rw [phase_contact_map_smul q hne]
    exact tc _ h.2 t hne
  have mm' (t : ℂ) (hne : t ≠ 0) : f1ContactToPhase y t ∈ M' := by
    refine ⟨mm t hne,?_⟩
    have he : Ψ (f1ContactToPhase y t) = f1ContactToPhase z ((c.affHom.unit a b y)⁻¹ * t) :=
      (sc t hne).2.2.2
    exact (by have hm := memAtEq he (aux t hne); exact hm)
  have tM : MapsTo Φ T M' := by
    intro q hq
    refine ⟨hq.2,?_⟩
    change Ψ (Φ q) ∈ T
    rw [show Ψ (Φ q) = q from rg q hq.1.1]
    exact hq
  have mj : M' ⊆ J.UOp a := fun _ h => (fd (mf h.1)).1
  have ti : T ⊆ I.UOp b := fun _ h => (gd h.1.1).1
  obtain ⟨ov,ov',mv,_⟩ := hsc 1 one_ne_zero
  have mw : (w,1) ∈ I.modDom 0 b := by
    rw [← h0]
    exact (pair.1.2.2.2.2.2.1 (show (w,(1 : ℂ)) ∈ h1SymbolCone Vt from ⟨wt,one_ne_zero⟩)).1.1
  obtain ⟨Xi,hXi,si⟩ := angleParent hO i u yo yc
    (fun _ h => (hO.1.2.1 i l).2.2 h.2) ov.1 (ym 1 one_ne_zero)
  obtain ⟨Xl,hXl,sl⟩ := angleParent hO l v mo' mc' (mj.trans (ref.1 a).2.2)
    ov'.1 (by rw [show h912LegCoordV1 O l v = y from e]; exact mm' 1 one_ne_zero)
  obtain ⟨Xj,hXj,sj⟩ := angleParent hJ a v mo' mc' mj mv (mm' 1 one_ne_zero)
  obtain ⟨Xt,hXt,sk⟩ := angleParent hI b w to' tc ti mw (tm 1 one_ne_zero)
  let σ := O.modPatch i
  let τ := O.modPatch l
  let χ := transferAngle σ τ
  let ψ := transferAngle τ σ
  let u' := (![u.1,u.2] : H3ModQ)
  let v' := (![v.1,v.2] : H3ModQ)
  let w' := (![w.1,w.2] : H3ModQ)
  have ux : u' ∈ angleDomain σ τ := ⟨ov.2.1,ov.2.2.1⟩
  have vx : v' ∈ angleDomain τ σ := ⟨ov'.2.1,ov'.2.2.1⟩
  have ch : χ u' = v' := congrArg (fun u : ℂ × ℂ => (![u.1,u.2] : H3ModQ)) uv
  have ps : ψ v' = u' := congrArg (fun u : ℂ × ℂ => (![u.1,u.2] : H3ModQ)) vu
  have an : R.P.angle w' = v' := (congrArg R.P.angle cent).symm.trans ang
  have ai : R.P.angleInv v' = w' :=
    an ▸ (R.P.spec.2.2.2.2.2.2.2.1 w' (R.in_parent (st wt))).2.1
  obtain ⟨X₁,xs,xo,xm⟩ := mem_nhds_iff.mp
    (inter_mem (inter_mem hX₀ hXi) ((angle_open σ τ).mem_nhds ux))
  obtain ⟨L₁,ls,lo,lm⟩ := mem_nhds_iff.mp (inter_mem
    (inter_mem (inter_mem hL₀ hXl) (inter_mem hXj (os.mem_nhds vs))) ((angle_open τ σ).mem_nhds vx))
  obtain ⟨K₁,ks,ko,km⟩ := mem_nhds_iff.mp (inter_mem (inter_mem hK₀ hXt) (ot.mem_nhds wt))
  have ls' : L₁ ⊆ R.P.source := fun _ h => (ss (ls h).1.2.2).1
  have ks' : K₁ ⊆ R.P.target := fun _ h => R.in_parent (st (ks h).2)
  let L := (L₁ ∩ ψ ⁻¹' X₁) ∩ R.P.angleInv ⁻¹' K₁
  have olo : IsOpen L := (R.P.spec.2.2.2.2.2.2.1.continuousOn.mono
    (inter_subset_left.trans ls')).isOpen_inter_preimage
      (((angle_an τ σ).continuousOn.mono (fun _ h => (ls h).2)).isOpen_inter_preimage lo xo) ko
  have ml : v' ∈ L := ⟨⟨lm,(by have hm := memAtEq ps xm; exact hm)⟩,(by have hm := memAtEq ai km; exact hm)⟩
  let X := X₁ ∩ χ ⁻¹' L
  let K := K₁ ∩ R.P.angle ⁻¹' L
  have ox : IsOpen X :=
    ((angle_an σ τ).continuousOn.mono (fun _ h => (xs h).2)).isOpen_inter_preimage xo olo
  have ok : IsOpen K := (R.P.spec.2.2.2.2.2.1.continuousOn.mono ks').isOpen_inter_preimage ko olo
  have xl : MapsTo χ X L := fun _ h => h.2
  have lx : MapsTo ψ L X :=
    fun q h => ⟨h.1.2,by have hm := memAtEq (angle_cancel τ σ q) h; exact hm⟩
  have kl : MapsTo R.P.angle K L := fun _ h => h.2
  have lk : MapsTo R.P.angleInv L K := by
    intro q h
    refine ⟨h.2,?_⟩
    change R.P.angle (R.P.angleInv q) ∈ L
    rw [(R.P.spec.2.2.2.2.2.2.2.2.1 q (ls' h.1.1)).2]
    exact h
  have li := si X ox (fun _ h => (xs h.1).1.2)
  have ll := sl L olo (fun _ h => (ls h.1.1).1.1.2)
  have lj := sj L olo (fun _ h => (ls h.1.1).1.2.1)
  have lt := sk K ok (fun _ h => (ks h.1).1.2)
  have sky := (h2b_cal hO).1.2.2.2.self_of_nhds
  have sub : M' ⊆ O.OOp l i := fun _ h => h.1.1.2
  have p₁ := coneOverlap (h2b_at hO) sky rfl rfl li ll inter_subset_right (fun _ h => (xs h.1).2) xl
  have p₂ := coneOverlap (h2b_at hO) sky rfl rfl ll li sub (fun _ h => (ls h.1.1).2) lx
  have pair' := pairRestrict R.P olo ok (fun _ h => ls' h.1.1) (fun _ h => ks' h.1) lk kl
  rw [ia,ib] at pair'
  refine ⟨Y,N,M',T,X,L,K,R,fun t hn => ⟨ym t hn,yn (ym t hn),mm' t hn,tm t hn⟩,
    inter_subset_left,inter_subset_right,no,nc,inter_subset_left,yn,fun _ h => h.2,
    fun _ h => h.1.1.1.2,sub,fun _ h => h.1.2,
    fun _ h => fd (mf h.1),fun _ h => gd h.1.1,fun _ h => fu (mf h.1),fun _ h => gu h.1.1,
    fun _ h => h.1.2,tM,fun _ h => h.2,fun _ h => lf _ (mf h.1),fun _ h => rg _ h.1.1,
    ct.mono sub,fun q _ t hn => ht q t hn,
    ⟨xm,(by have hm := memAtEq ch ml; exact hm)⟩,ml,⟨km,(by have hm := memAtEq an ml; exact hm)⟩,ox,olo,ok,
    fun _ h => (xs h.1).1.1,fun _ h => (ls h.1.1).1.1.1,fun _ h => (ks h.1).1.1,
    li,ll,lj,lt,?_,?_,pair',ia,ib,cent,ang,
    fun _ h => ss (ls h.1.1).1.2.2,fun _ h => st (ks h.1).2,kl,lk,marks⟩
  · exact ⟨li.2.2.2.1,li.2.2.2.2.1,p₁.1,ll.2.2.2.1,ll.2.2.2.2.1,p₂.1,p₂.2⟩
  · exact ⟨ll.2.2.2.1,ll.2.2.2.2.1,p₂.1,li.2.2.2.1,li.2.2.2.2.1,p₁.1,p₁.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
