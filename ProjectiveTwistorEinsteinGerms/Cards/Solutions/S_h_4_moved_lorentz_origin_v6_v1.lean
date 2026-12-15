module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_moved_lorentz_origin_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_paired_lorentz_origin_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_joint_reindex_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_paired_origin_square_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_mod_unitary_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4b2a_linear_and_sheaf_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_origin_action_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_origin_change_v6
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical



set_option maxRecDepth 10000
set_option maxHeartbeats 7200000

-- Restriction and reflection on actual conic products.
private lemma conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v := funext fun l => star_star (v l)
private lemma conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) : h4ConjParamV1 (h4ConjParamV1 p) = p := Prod.ext (conjVec_invol p.1) (star_star p.2)
private lemma conjPhaseSet_invol (U : Set F1PhasePt) : f1ConjPhaseSet (f1ConjPhaseSet U) = U := by
  ext q; simp only [f1ConjPhaseSet, Set.mem_ofPred_eq, conjVec_invol]

private lemma restrictJoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℤ} {Ω Ω' : Set E} {U U' : Set F1PhasePt} {P : E → F1ZSym}
    (hΩ' : IsOpen Ω') (hSubΩ : Ω' ⊆ Ω) (hU'o : IsOpen U') (hU'c : f1IsConic U') (hSubU : U' ⊆ U)
    (hP : f4FamilyIsAnalytic m Ω U P) : f4FamilyIsAnalytic m Ω' U' P :=
  ⟨⟨hΩ', hU'o, hU'c, fun p hp d hd q hq => hP.1.2.2.2.1 p (hSubΩ hp) d hd q (hSubU hq),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono hSubΩ hSubU),
      fun p hp q hq c hc => (hP.1.2.2.2.2 r).2 p (hSubΩ hp) q (hSubU hq) c hc⟩⟩,
   fun S K hSc hSsub hKc hKsub => hP.2 S K hSc (hSsub.trans hSubΩ) hKc (hKsub.trans hSubU)⟩

private lemma coneOpen {V : Set H3ModQ} (hV : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (hV.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma coneStable (V : Set H3ModQ) :
    ∀ p ∈ h1SymbolCone V, p.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (p.1, c * p.2) ∈ h1SymbolCone V :=
  fun _ hp => ⟨hp.2, fun _ hc => ⟨hp.1, mul_ne_zero hc hp.2⟩⟩

private lemma moduleGen (hB : T_h_4b2a_linear_and_sheaf_mod_v1)
    {V : Set H3ModQ} (hV : IsOpen V) : opModIsAnalytic 0 (h1SymbolCone V) opModGen0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hGen⟩ := hB.2.2.2.2
  exact hGen _ (coneOpen hV) (coneStable V)

private lemma tube_mono {V1 V2 : Set H3ModQ} {rZ1 rZ2 rTh1 rTh2 : ℝ}
    (hV : V1 ⊆ V2) (hZ : rZ1 ≤ rZ2) (hTh : rTh1 ≤ rTh2) :
    h3Tube V1 rZ1 rTh1 ⊆ h3Tube V2 rZ2 rTh2 :=
  fun _ h => ⟨h.1, hV h.2.1, h.2.2.1.trans_le hZ, h.2.2.2.1.trans_le hTh, h.2.2.2.2.trans_le hTh⟩

private lemma opModAdd_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {m1 m2 : OpModSec}
    (h1 : opModIsAnalytic d W m1) (h2 : opModIsAnalytic d W m2) :
    opModIsAnalytic d W (opModAdd m1 m2) := by
  refine ⟨fun k hk pt hpt => by simp [opModAdd, h1.1 k hk pt hpt, h2.1 k hk pt hpt],
    h1.2.1, h1.2.2.1, h1.2.2.2.1,
    fun r => ⟨fun qt hqt => ((h1.2.2.2.2.1 r).1 qt hqt).add ((h2.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        change h3ModPiece (opModToH3Form d m1) r (qt.1, c * qt.2) +
          h3ModPiece (opModToH3Form d m2) r (qt.1, c * qt.2) =
          c ^ (d - (r : ℤ)) * (h3ModPiece (opModToH3Form d m1) r qt + h3ModPiece (opModToH3Form d m2) r qt)
        rw [(h1.2.2.2.2.1 r).2 qt hqt c hc, (h2.2.2.2.2.1 r).2 qt hqt c hc, mul_add]⟩,
    fun K hKc hK => ?_⟩
  obtain ⟨M1, A1, hM1, hA1, hG1⟩ := h1.2.2.2.2.2 K hKc hK
  obtain ⟨M2, A2, hM2, hA2, hG2⟩ := h2.2.2.2.2.2 K hKc hK
  refine ⟨M1 + M2, max A1 A2, add_nonneg hM1 hM2, lt_of_lt_of_le hA1 (le_max_left _ _),
    fun r qt hqt => ?_⟩
  calc ‖opModToH3Form d (opModAdd m1 m2) r qt.1 qt.2‖
      ≤ ‖opModToH3Form d m1 r qt.1 qt.2‖ + ‖opModToH3Form d m2 r qt.1 qt.2‖ := norm_add_le _ _
    _ ≤ M1 * A1 ^ r * r.factorial + M2 * A2 ^ r * r.factorial := add_le_add (hG1 r qt hqt) (hG2 r qt hqt)
    _ ≤ M1 * (max A1 A2) ^ r * r.factorial + M2 * (max A1 A2) ^ r * r.factorial :=
        add_le_add
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hA1) (le_max_left _ _) r) hM1) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hA2) (le_max_right _ _) r) hM2) (Nat.cast_nonneg _))
    _ = (M1 + M2) * (max A1 A2) ^ r * r.factorial := by ring

private lemma opModSmul_analytic {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} (a0 : ℂ) {u : OpModSec}
    (hu : opModIsAnalytic d W u) :
    opModIsAnalytic d W (opModSmul a0 u) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hu.1 k hk pt hpt], hu.2.1, hu.2.2.1, hu.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hu.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt c hc => by
        change a0 * h3ModPiece (opModToH3Form d u) r (qt.1, c * qt.2) =
          c ^ (d - (r : ℤ)) * (a0 * h3ModPiece (opModToH3Form d u) r qt)
        rw [(hu.2.2.2.2.1 r).2 qt hqt c hc]; ring⟩,
    fun K hKc hK => ?_⟩
  obtain ⟨M, A, hM, hA, hG⟩ := hu.2.2.2.2.2 K hKc hK
  refine ⟨‖a0‖ * M, A, mul_nonneg (norm_nonneg _) hM, hA, fun r qt hqt => ?_⟩
  change ‖a0 * opModToH3Form d u r qt.1 qt.2‖ ≤ ‖a0‖ * M * A ^ r * r.factorial
  rw [norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hG r qt hqt) (norm_nonneg _)

-- On a reverse window Y mapping into X, restrict X to points mapping
-- into Y before invoking the genuine inverse. The opposite lift then
-- differs from this inverse precisely by Ad of the reflected square.
private lemma reverseInner {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {Δ : Set D} {A B X Y : Set F1PhasePt} {g s : D → F1PhasePt → F1PhasePt}
    {k back : D → F1ZSym → F1ZSym} {p : D} {r : F1ZSym → F1ZSym} {Z : F1ZSym}
    (lin : T_h_4b2a_linear_and_sheaf_mod_v1)
    (pair : H3ConicPairV5 Δ A B g s k back) (hp : p ∈ Δ)
    (orv : f1IsSheafLocalOpMap A B r (s p))
    (sq : ∀ m Q, f1ZIsAnalytic m Y Q → f1ZEqOn Y (r (k p Q)) (g5Ad Z m Q))
    (ox : IsOpen X) (cx : f1IsConic X) (ix : X ⊆ A)
    (oy : IsOpen Y) (cy : f1IsConic Y) (iy : Y ⊆ B) (into : MapsTo (s p) Y X)
    (m : ℤ) (P : F1ZSym) (hP : f1ZIsAnalytic m X P) :
    f1ZEqOn Y (r P) (g5Ad Z m (back p P)) := by
  let W := X ∩ g p ⁻¹' Y
  have cont : ContinuousOn (g p) X := by
    intro x hx
    exact ((pair.analytic (p,x) ⟨hp,ix hx⟩).continuousAt.comp
      (f := fun t => (p,t)) (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have ow : IsOpen W := cont.isOpen_inter_preimage ox oy
  have cw : f1IsConic W := by
    intro x hx c hc
    refine ⟨cx x hx.1 c hc,?_⟩
    change g p (x.1, c • x.2) ∈ Y
    rw [pair.scales p hp x (ix hx.1) c hc]
    exact cy _ hx.2 c hc
  have sw : MapsTo (s p) Y W := by
    intro y hy
    refine ⟨into hy,?_⟩
    change g p (s p y) ∈ Y
    rwa [(pair.regular' p hp y (iy hy) (ix (into hy))).1]
  have iw : W ⊆ A := inter_subset_left.trans ix
  have rst := (pair.cancel p hp Y W oy cy iy ow cw iw (fun _ h => h.2) sw).2 m P
    (lin.2.2.2.2.2.2.2.2.2.2.1 m X W _ ow cw inter_subset_left hP)
  have e := (orv W Y ow cw iw oy cy iy sw).1 _ _ rst
  have f := sq m _ (((pair.localize' p hp X Y ox cx ix oy cy iy into).2.2.2.2.1 m P hP).1)
  exact fun d x hx => (e d x hx).symm.trans (f d x hx)

private lemma chainSec {V : Set ((ℂ × ℂ) × ℂ)} {a b c : OpModSec}
    (e : opModEqOn V a b) (f : opModEqOn V b c) :
    opModEqOn V a c := fun l x hx => (e l x hx).trans (f l x hx)

-- Correct the inverse module map by left multiplication. The action
-- laws refer to the original operators on the images of these tubes.
private lemma corrected {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {a b : H3JointVertexV5 D} {p : D} {P St : Set H3ModQ} {d z t : ℝ}
    {s : F1PhasePt → F1PhasePt} {back r : F1ZSym → F1ZSym} {G : OpModSec → OpModSec}
    {Z : F1ZSym}
    (chg : T_h_4_origin_change_v6) (lin : T_h_4b2a_linear_and_sheaf_mod_v1)
    (aa : H3OriginActionLawsV6 a) (ba : H3OriginActionLawsV6 b)
    (ma : p ∈ a.W) (mb : p ∈ b.W)
    (op : IsOpen P) (ot : IsOpen St) (pd : 0 < d) (pz : 0 < z) (pt : 0 < t)
    (st : h3Tube St z t ⊆ h3Tube a.V a.z a.θ)
    (sp : h3Tube P d d ⊆ h3Tube b.V b.z b.θ)
    (rev : H3OriginSemilinearV6 b p a p P St d d z t s back G)
    (R : f1IsLocalOpMap (a.f p '' h3Tube St z t) (b.f p '' h3Tube P d d) r
      (fun f x => f (s x)))
    (unit : g5IsNormalizedUnitary (b.f p '' h3Tube P d d) Z)
    (eq : ∀ m Q, f1ZIsAnalytic m (a.f p '' h3Tube St z t) Q →
      f1ZEqOn (b.f p '' h3Tube P d d) (r Q) (g5Ad Z m (back Q))) :
    H3OriginSemilinearV6 b p a p P St d d z t s r
      (fun v => h3OriginActionV6 b p Z (G v)) := by
  obtain ⟨oy,cy,iy,ox,cx,ix,maps,backMap,co,add,sm,an,sem⟩ := rev
  refine ⟨oy,cy,iy,ox,cx,ix,maps,R,?_⟩
  let Y := b.f p '' h3Tube P d d
  let X := a.f p '' h3Tube St z t
  have ty : MapsTo (b.f p) (h3Tube P d d) Y := fun x h => ⟨x,h,rfl⟩
  have tx : MapsTo (a.f p) (h3Tube St z t) X := fun x h => ⟨x,h,rfl⟩
  obtain ⟨con,fil,_,_,_,_,sum,scale,_⟩ := (ba P d d Y op pd pd sp oy cy iy).1 p mb ty
  have fil' := ((aa St z t X ot pz pt st ox cx ix).1 p ma tx).2.1
  have ac := (chg b a p P St d d z t Y X Z ba aa mb ma op pd pd sp ot pz pt st
    oy cy iy ty ox cx ix tx unit).1 Z unit
  have fg (l v) (hv : opModIsAnalytic l (h1SymbolCone St) v) := (ac.1 l _ (an l v hv)).1
  refine ⟨?_,?_,?_,fg,?_⟩
  · intro l u v hu hv e
    exact con 0 l _ _ _ _ unit.1 unit.1 (an l u hu) (an l v hv) (fun _ _ _ => rfl)
      (co l u v hu hv e)
  · intro l u v hu hv
    exact chainSec (con 0 l _ _ _ _ unit.1 unit.1 (an l _ (opModAdd_analytic hu hv))
      (opModAdd_analytic (an l u hu) (an l v hv)) (fun _ _ _ => rfl) (add l u v hu hv))
      (sum 0 l _ _ _ unit.1 (an l u hu) (an l v hv))
  · intro l c u hu
    exact chainSec (con 0 l _ _ _ _ unit.1 unit.1 (an l _ (opModSmul_analytic c hu))
      (opModSmul_analytic c (an l u hu)) (fun _ _ _ => rfl) (sm l c u hu))
      (scale 0 l c _ _ unit.1 (an l u hu))
  intro m l Q v hQ hv
  have hb := (backMap.2.2.2.2.1 m Q hQ).1
  have hr := (R.2.2.2.2.1 m Q hQ).1
  have ha := lin.2.2.2.2.2.2.2.2.2.2.2.1 m Y _ _ hr (eq m Q hQ)
  refine chainSec (con 0 (m+l) _ _ _ _ unit.1 unit.1
    (an _ _ (fil' m l _ _ hQ hv)) (fil m l _ _ hb (an l v hv))
    (fun _ _ _ => rfl) (sem m l Q v hQ hv)) ?_
  exact chainSec ((ac.1 l _ (an l v hv)).2.2.2.2 m _ hb)
    (con m l _ _ _ _ ha hr (fg l v hv) (fg l v hv)
      (fun n x hx => (eq m Q hQ n x hx).symm) (fun _ _ _ => rfl))

-- Reuse the two actual operator squares. The original comparison
-- gives a common holomorphic representative of the marked-point germ.
theorem S_h_4_moved_lorentz_origin_v6_v1
    (pull : T_h_4_joint_reindex_v6)
    (paired : T_h_4_paired_lorentz_origin_v6)
    (moving : T_h_4_paired_origin_square_v6)
    (tools : T_h_4c2d_lorentz_family_mod_unitary_tools_v1)
    (lin : T_h_4b2a_linear_and_sheaf_mod_v1)
    (actions : T_h_3_origin_action_v6)
    (chg : T_h_4_origin_change_v6) : T_h_4_moved_lorentz_origin_v6 := by
  intro h ι V E U₀ C₀ α β _ _ _ _ _ _ _ a₀ Tin Rrad D₀ L₀ O₀ sites H₀ f₁ K₀ Ω₀ ε n
    C₁ C₂ side₁ side₂ i D j O' g s k k' Za Zb Λ f σ ψ
  obtain ⟨ji₀,fa,fb,units,_⟩ := paired H₀ f₁ K₀ Ω₀ ε C₁ C₂ side₁ side₂ i
  have ji : C₂.chartSwap j = i := ji₀
  obtain ⟨o,_,_,_,base,_,_,fine,_,sq₁,_⟩ := side₁.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,fine',_,sq₂,_,_,_,_,_,_,op₂,_⟩ := side₂.2.2.2.1
  have af : AnalyticOnNhd ℂ f Λ := base.2.2.1
  have oΛ : IsOpen Λ := o.prod isOpen_ball
  have bar (p : D) (hp : p ∈ Ω₀) : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω₀ := by
    change h4ConjParamV1 (h4ConjParamV1 p) ∈ Ω₀
    rwa [conjParam_invol]
  have da (p : D) (hp : p ∈ Ω₀) := (sq₁ j).2.2.2.2 p hp
  have db (p : D) (hp : p ∈ Ω₀) := (sq₂ i).2.2.2.2 _ (bar p hp)
  refine ⟨base.2.1,af,?_,ji,fa,fb,units,?_⟩
  · intro p hp
    have inv := base.2.2.2.1 p hp
    refine ⟨?_,inv.2.2.1,inv.2.2.2.1⟩
    have fromId := (fine p hp).2.2.2.2.2.1
    have toId := (fine' _ (bar p hp)).2.2.2.2.1
    have eq := (fine p hp).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have invol (x : MPt) : LorentzWavePair.sigma (LorentzWavePair.sigma x) = x := by
      funext l
      simp [LorentzWavePair.sigma]
    change (C₁.J_aff p).base =ᶠ[𝓝 (0 : MPt)] (fun x =>
      conjBaseMap (C₂.h_to (h4ConjParamV1 p)).base
        ((C₁.J_aff_orig p).base ((C₁.h_from p).base x))) at eq
    simpa only [conjBaseMap,fromId,toId,id_eq,invol] using eq
  have rv (p : D) (hp : p ∈ Ω₀) :
      f1IsSheafLocalOpMap (C₁.U_sq j) (f1ConjPhaseSet (C₂.U_sq i)) (k' p) (s p) := by
    have f := ((op₂ _ (bar p hp)).1 j).1
    simp only [ji,conjParam_invol] at f
    have e := lin.2.2.2.2.2.2.1 _ _ _ _ f
    change f1IsSheafLocalOpMap (f1ConjPhaseSet (f1ConjPhaseSet ((C₁.R p).UOp j))) _ _ _ at e
    rw [conjPhaseSet_invol] at e
    intro X Y ox cx ix oy cy iy m
    apply e X Y ox cx _ oy cy _ m
    · exact fun x hx => (interior_subset (da p hp (ix hx))).1.1
    · intro y hy
      have hy' := (interior_subset (db p hp (iy hy))).1
      simp only [conjParam_invol] at hy'
      exact hy'
  intro a b Δ A B back p v χ χInv J ct cs L M ax w Φ Ψ K H lam gain read std sd sa sb av bv pair
    pa rad pb pd va wb ga gb ch ph jh atp asp nt ns lp mp root
  let Oσ := fun t => h4ReindexPointV1 (O' t) (fun x => f (t,x))
  let bσ : H3JointVertexV5 (D × MPt) :=
    ⟨Λ ∩ σ ⁻¹' b.W,b.V,b.z,b.θ,b.old,b.f ∘ σ,b.r ∘ σ,b.up ∘ σ,b.down ∘ σ⟩
  obtain ⟨_,rfl,bv',laws,_,_⟩ := pull O' i b Λ f bv oΛ af
  have pb' : p ∈ bσ.W := ⟨⟨sd pd,rad⟩,pb⟩
  have za := restrictJoint pair.base sd pair.first pair.cone sa fa
  have zb := restrictJoint pair.base sd pair.second pair.cone' sb fb
  obtain ⟨Ω,St,R,Ss,z,t,r,F,G,oΩ,m,ot,pt,vt,orr,pr,os,ws,lμ,lq,pz,pt',pr',tu,ts,
    af,ag,ac,ac',al,aj,ar,fr,gr,rel,loc,fib⟩ :=
    moving C₁.R Oσ j i a bσ Δ A B g s k back p v χ χInv J ct cs L M av bv' pair pa pb' pd va wb
      ga gb ch ph jh atp asp nt ns lp mp root
  refine ⟨Ω,St,R,Ss,z,t,r,F,G,oΩ,m,ot,pt,vt,orr,pr,os,ws,lμ,lq,pz,pt',pr',tu,ts,
    af,ag,ac,ac',al,aj,ar,fr,gr,rel,?_,fib⟩
  intro μ hμ q hq
  obtain ⟨C,N,P,u,d,oc,mc,sc,on',qn,nt',op,qp,rp,hu,uz,ut,hd,dr,maps,applySq⟩ := loc μ hμ q hq
  have ua (q) (hq : q ∈ Ω₀) := (units q hq).1
  have ub' (q) (hq : q ∈ Ω₀) := (units q hq).2.1
  have eu (q) (hq : q ∈ Ω₀) := (units q hq).2.2.1
  have sr (q) (hq : q ∈ Ω₀) := (units q hq).2.2.2.2.2
  have unit (l) (hl : l ∈ Δ) := And.intro
    (tools.1.1 _ _ _ pair.first pair.cone sa (ua l (sd hl)))
    (And.intro (tools.1.1 _ _ _ pair.second pair.cone' sb (ub' l (sd hl)))
      (show ∀ x ∈ A, g l x ∈ B → ∀ m, k l (Zb l) m x.1 x.2 = Za l m x.1 x.2 from
        fun x hx _ m => eu l (sd hl) m x (sa hx)))
  have sq := applySq Za Zb za zb unit
  refine ⟨C,N,P,u,d,oc,mc,sc,on',qn,nt',op,qp,rp,hu,uz,ut,hd,dr,maps,?_,sq⟩
  intro ν hν
  have fibre := fib ν (sc hν)
  have pd' := fibre.2.2.1
  have hp := sd pd'
  have rev := (maps ν hν).2.2.2
  let X := a.f ν '' h3Tube St z t
  let Y := b.f (σ ν) '' h3Tube P d d
  have ix : X ⊆ A := by
    rintro _ ⟨x,hx,rfl⟩
    exact (fibre.2.2.2.2.2.2.2.2.2.2.2.1 x hx).1
  have ha := tube_mono rp dr dr
  have iy : Y ⊆ B := by
    rintro _ ⟨y,hy,rfl⟩
    exact (fibre.2.2.2.2.2.2.2.2.2.2.2.2.1 y (ha hy)).1
  have ro : f1IsSheafLocalOpMap A B (k' ν.1) (s ν.1) :=
    fun _ _ ox cx i₁ oy cy i₂ => rv ν.1 hp _ _ ox cx (i₁.trans sa) oy cy (i₂.trans sb)
  have orv := ro X Y rev.2.2.2.1 rev.2.2.2.2.1 ix rev.1 rev.2.1 iy rev.2.2.2.2.2.2.1
  have eq := reverseInner lin pair pd' ro (sr ν.1 hp Y rev.1 rev.2.1 (iy.trans sb))
    rev.2.2.2.1 rev.2.2.2.2.1 ix rev.1 rev.2.1 iy rev.2.2.2.2.2.2.1
  have un := tools.1.1 _ _ _ rev.1 rev.2.1 iy (unit ν.1 pd').2.1
  have sem := corrected chg lin (actions C₁.R j a av).1 laws
    fibre.1 fibre.2.1 op ot hd pz pt' tu (ha.trans ts) rev orv un eq
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,fw,bw,_⟩ := fibre
  refine ⟨sem,eq,?_,?_⟩
  · have e : opModSecConj (opModSmul (star (cs ν)) opModGen0) = opModSmul (cs ν) opModGen0 := by
      funext l x t'
      by_cases hl : l = 0 <;> simp [opModSecConj,opModSmul,opModGen0,hl]
    change read (F ν (opModSecConj (opModSmul (star (cs ν)) opModGen0))) v 1 = ct ν
    rw [e]
    exact fw
  intro mv
  have y : ((χ ν v 0,χ ν v 1),(1 : ℂ)) ∈ h1SymbolCone P := by
    have eta : (![χ ν v 0,χ ν v 1] : H3ModQ) = χ ν v := by funext l; fin_cases l <;> rfl
    exact ⟨eta.symm ▸ mv,one_ne_zero⟩
  have frame := (sq.2.2 ν hν).2.2 _ (opModSmul_analytic (ct ν) (moduleGen lin ot)) _ y
  change star ((h3OriginActionV6 b (σ ν) (Zb ν.1) (G ν (opModSmul (ct ν) opModGen0)))
    0 (conjAngular (conjAngular (χ ν v 0,χ ν v 1))) (star (1 : ℂ))) = star (cs ν)
  have invol (x : ℂ × ℂ) : conjAngular (conjAngular x) = x := by simp [conjAngular]
  rw [star_one,invol]
  exact congrArg star (frame.trans bw)

end ProjectiveTwistorEinsteinGerms.Cards
end
