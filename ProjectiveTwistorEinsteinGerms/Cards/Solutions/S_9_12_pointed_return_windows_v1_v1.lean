module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_pointed_return_windows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_joint_conic_rectangle_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- Constant position coordinates and restriction, as in the H.4 inverse
-- and comparison proofs. Neither step depends on the passive dimension.
private lemma qw912_f4_coordY {Ω : Set E} {U : Set F1PhasePt}
    (hΩ : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (l : Fin 3) :
    f4FamilyIsAnalytic 0 Ω U (fun _ => f1ZCoordY l) := by
  refine ⟨⟨hΩ, hUo, hUc, fun _ _ d hd _ _ => by simp [f1ZCoordY, f1OfDrop, hd], fun r => ⟨?_, ?_⟩⟩, ?_⟩
  · cases r with
    | zero =>
      intro x _
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) l).comp
        ((ContinuousLinearMap.fst ℂ F1Coord F1Coord).comp
          (ContinuousLinearMap.snd ℂ E F1PhasePt))).analyticAt x
    | succ r => intro _ _; exact analyticAt_const
  · intro _ _ q _ c _
    cases r with
    | zero => simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]
    | succ r => simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]
  · intro S K _ _ hKc _
    obtain ⟨M, hM⟩ := hKc.isBounded.subset_closedBall (0 : F1PhasePt)
    refine ⟨max M 0, 1, le_max_right _ _, zero_lt_one, fun _ _ => ⟨le_max_right _ _, zero_lt_one, fun r q hq => ?_⟩⟩
    cases r with
    | zero =>
      have hqM : ‖q‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hq
      have h1 : ‖q.1 l‖ ≤ ‖q‖ := (norm_le_pi_norm q.1 l).trans (le_max_left ‖q.1‖ ‖q.2‖)
      have hle : ‖q.1 l‖ ≤ max M 0 := h1.trans (hqM.trans (le_max_left M 0))
      simp only [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, Nat.cast_zero, sub_zero, le_refl, ↓reduceIte,
        pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
      exact hle
    | succ r => simp [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0]; positivity

private lemma qw912_f4_at_param {m : ℤ} {Ω : Set E}
    {U : Set F1PhasePt} {A : E → F1ZSym}
    (hA : f4FamilyIsAnalytic m Ω U A) {p : E} (hp : p ∈ Ω) :
    f1ZIsAnalytic m U (A p) := by
  refine ⟨fun d hd q hq => hA.1.2.2.2.1 p hp d hd q hq,
    hA.1.2.1, hA.1.2.2.1, fun r => ⟨fun q hq => ?_, fun q hq c hc => (hA.1.2.2.2.2 r).2 p hp q hq c hc⟩,
    fun K hKc hK => ?_⟩
  · exact ((hA.1.2.2.2.2 r).1 (p, q) ⟨hp, hq⟩).comp (analyticAt_const.prod analyticAt_id)
  · obtain ⟨M, A_bd, hM, hA_pos, hBd⟩ := hA.2 {p} K isCompact_singleton (Set.singleton_subset_iff.mpr hp) hKc hK
    exact ⟨M, A_bd, hM, hA_pos, fun r q hq => (hBd p rfl).2.2 r q hq⟩

private theorem qw912_analytic_mono {m : ℤ} {V U : Set F1PhasePt} {A : F1ZSym}
    (hVo : IsOpen V) (hVc : f1IsConic V) (hVU : V ⊆ U)
    (hA : f1ZIsAnalytic m U A) : f1ZIsAnalytic m V A :=
  ⟨fun d hd q hq => hA.1 d hd q (hVU hq), hVo, hVc,
   fun r => ⟨(hA.2.2.2.1 r).1.mono hVU, fun q hq c hc => (hA.2.2.2.1 r).2 q (hVU hq) c hc⟩,
   fun K hKc hK => hA.2.2.2.2 K hKc (hK.trans hVU)⟩

private lemma qw912_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {S V : Set F1PhasePt} {m : ℤ} {X : E → F1ZSym}
    (hV : IsOpen V) (hVc : f1IsConic V) (hVS : V ⊆ S) (hX : f4FamilyIsAnalytic m Ω S X) :
    f4FamilyIsAnalytic m Ω V X :=
  ⟨⟨hX.1.1,hV,hVc,fun p hp d hd q hq => hX.1.2.2.2.1 p hp d hd q (hVS hq),
     fun r => ⟨(hX.1.2.2.2.2 r).1.mono (Set.prod_mono Set.Subset.rfl hVS),
       fun p hp q hq => (hX.1.2.2.2.2 r).2 p hp q (hVS hq)⟩⟩,
    fun K G hK hKΩ hG hGV => hX.2 K G hK hKΩ hG (hGV.trans hVS)⟩

private lemma qw912_identity (B : Set E) (S : Set F1PhasePt) (hB : IsOpen B)
    (hS : IsOpen S) (hSc : f1IsConic S) :
    h912InverseEdgeV1 B S S S S (fun _ => id) (fun _ => id) (fun _ => id) (fun _ => id) := by
  have hi : h912ForwardEdgeV1 B S S (fun _ => id) (fun _ => id) := by
    refine ⟨hB,hS,hSc,hS,hSc,continuous_snd.continuousOn,
      fun _ _ _ _ _ _ => rfl, fun _ _ _ hx => hx, ?_, ?_⟩
    · intro _ _ X Y _ _ _ hY hYc _ hM
      have hSub : Y ⊆ X := fun _ hz => hM hz
      exact ⟨fun _ _ hEq d q hq => hEq d q (hSub hq),
        fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
        fun _ _ hA => ⟨qw912_analytic_mono hY hYc hSub hA, fun _ _ => rfl⟩,
        fun _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
    · intro Δ X Y _ _ _ _ _ hY hYc _ hM m P hP
      by_cases hd : Δ.Nonempty
      · obtain ⟨p,hp⟩ := hd
        exact qw912_restrict hY hYc (fun _ hz => hM p hp hz) hP
      · have he : ∀ p, p ∈ Δ → False := fun p hp => hd ⟨p,hp⟩
        exact ⟨⟨hP.1.1,hY,hYc,fun p hp => (he p hp).elim,
          fun _ => ⟨fun x hx => (he x.1 hx.1).elim,fun p hp => (he p hp).elim⟩⟩,
          fun _ _ _ hK _ _ => ⟨0,1,le_rfl,zero_lt_one,fun p hp => (he p (hK hp)).elim⟩⟩
  refine ⟨hi,hi,Subset.rfl,hS,hSc,Subset.rfl,fun _ _ _ hx => hx,
    fun _ _ _ _ => rfl, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl

private lemma qw912_inter {X Y : Set F1PhasePt} (hx : f1IsConic X) (hy : f1IsConic Y) :
    f1IsConic (X ∩ Y) :=
  fun q hq c hc => ⟨hx q hq.1 c hc, hy q hq.2 c hc⟩

private lemma qw912_cut (rect : T_h_4c2d_joint_conic_rectangle_v1)
    {B : Set E} {X Y : Set F1PhasePt} {f : E → F1PhasePt → F1PhasePt}
    {A : E → F1ZSym → F1ZSym} (h : h912ForwardEdgeV1 B X Y f A)
    {p : E} (hp : p ∈ B) {q : F1PhasePt} (hq : q ∈ Y)
    {I J : Set F1PhasePt} (hi : IsOpen I) (hic : f1IsConic I) (hqi : q ∈ I)
    (hj : IsOpen J) (hjc : f1IsConic J) (hqj : f p q ∈ J) :
    ∃ (Δ : Set E) (D : Set F1PhasePt), IsOpen Δ ∧ p ∈ Δ ∧
      IsOpen D ∧ f1IsConic D ∧ q ∈ D ∧ D ⊆ Y ∧ D ⊆ I ∧
      ∀ a ∈ Δ, MapsTo (f a) D J := by
  obtain ⟨Δ,D,ho,hm,_,hDo,hDc,hDq,hDY,hMap⟩ :=
    rect B Y J f h.paramOpen h.tgtOpen h.tgtConic hj hjc h.cont h.homog p hp q hq hqj
  exact ⟨Δ,D ∩ I,ho,hm,hDo.inter hi,qw912_inter hDc hic,⟨hDq,hqi⟩,
    fun _ hz => hDY hz.1,inter_subset_right,fun a ha _ hz => hMap a ha hz.1⟩

private lemma qw912_cont {B : Set E} {X Y : Set F1PhasePt}
    {f : E → F1PhasePt → F1PhasePt} {A : E → F1ZSym → F1ZSym}
    (h : h912ForwardEdgeV1 B X Y f A) {p : E} (hp : p ∈ B)
    {V : Set F1PhasePt} (hV : V ⊆ Y) : ContinuousOn (f p) V :=
  h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hq => ⟨hp,hV hq⟩)

private lemma qw912_sheaf {X Y U V : Set F1PhasePt} {f : F1PhasePt → F1PhasePt}
    {A : F1ZSym → F1ZSym} (h : f1IsSheafLocalOpMap X Y A f)
    (hU : U ⊆ X) (hV : V ⊆ Y) : f1IsSheafLocalOpMap U V A f :=
  fun x y hxo hxc hx hyo hyc hy => h x y hxo hxc (hx.trans hU) hyo hyc (hy.trans hV)

private lemma qw912_word (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1)
    {B : Set E} {X Y Z W : Set F1PhasePt} {f g : E → F1PhasePt → F1PhasePt}
    {A C : E → F1ZSym → F1ZSym} (a : h912ForwardEdgeV1 B X Y f A)
    (b : h912ForwardEdgeV1 B Z W g C) {p : E} (hp : p ∈ B)
    {U M V : Set F1PhasePt} (hUX : U ⊆ X) (hM : IsOpen M) (hMc : f1IsConic M)
    (hMY : M ⊆ Y) (hMZ : M ⊆ Z) (hVW : V ⊆ W) (hmap : MapsTo (g p) V M)
    {k : F1PhasePt → F1PhasePt} (he : EqOn (fun q => f p (g p q)) k V) :
    f1IsSheafLocalOpMap U V (fun P => C p (A p P)) k :=
  word U M V (A p) (C p) (f p) (g p) k hM hMc (qw912_cont a hp hMY)
    (fun q hq => a.homog p hp q (hMY hq)) hmap he
    (qw912_sheaf (a.sheaf p hp) hUX hMY) (qw912_sheaf (b.sheaf p hp) hMZ hVW)

/-- Select two additional middle domains for the two cancellations.
The outer one A carries kj X and the inner one D carries the equality
kj (kjInv Y) = Y. In each direction locality transfers that equality
through the remaining operator. -/
theorem S_9_12_pointed_return_windows_v1_v1
    (rect : T_h_4c2d_joint_conic_rectangle_v1)
    (word : T_h_4c2d_real_identity_word_sheaf_on_fixed_overlap_v1) :
    T_9_12_pointed_return_windows_v1 := by
  intro E _ _
  refine ⟨qw912_identity, ?_⟩
  intro B Ss Us Si Ui S Uj Vj Wj St Ut Vt Wt s i j t j' t' φs ki kj φt kjInv φtInv
    hs hi hj ht G hGo hGc hGsec he p₀ hp q₀ hq hqi hqs hqt hqj
  have hqt' : q₀ ∈ Ut := ht.innerSub hqt
  have hqj' : t p₀ q₀ ∈ Uj := hj.innerSub hqj
  let A := Uj ∩ St
  have hAo : IsOpen A := hj.fwd.tgtOpen.inter ht.fwd.srcOpen
  have hAc : f1IsConic A := qw912_inter hj.fwd.tgtConic ht.fwd.srcConic
  have hqA : t p₀ q₀ ∈ A := ⟨hqj',ht.fwd.maps p₀ hp hqt'⟩
  obtain ⟨B₁,T,h₁,hp₁,hTo,hTc,hqT,hT,_,tTA⟩ :=
    qw912_cut rect ht.fwd hp hqt' ht.fwd.tgtOpen ht.fwd.tgtConic hqt' hAo hAc hqA
  obtain ⟨B₂,N,h₂,hp₂,hNo,hNc,hqN,hNV,hNA,tNT⟩ :=
    qw912_cut rect ht.rev hp (ht.innerMaps p₀ hp hqt) hAo hAc hqA hTo hTc
      (by rw [ht.left p₀ hp q₀ hqt']; exact hqT)
  have hqS : j p₀ (t p₀ q₀) ∈ Ss := by
    rw [← he p₀ hp q₀ hq]
    exact hs.maps p₀ hp hqs
  obtain ⟨B₃,V,h₃,hp₃,hVo,hVc,hqV,hVV,hVSs,jVN⟩ :=
    qw912_cut rect hj.rev hp (hj.innerMaps p₀ hp hqj) hs.srcOpen hs.srcConic hqS
      hNo hNc (by rw [hj.left p₀ hp _ hqj']; exact hqN)
  have hVS : V ⊆ S := hVV.trans hj.revSub
  obtain ⟨B₄,M,h₄,hp₄,hMo,hMc,hqM,hMUs,hMSi,sMV⟩ :=
    qw912_cut rect hs hp hqs hi.srcOpen hi.srcConic (hi.maps p₀ hp hqi)
      hVo hVc (by rw [he p₀ hp q₀ hq]; exact hqV)
  obtain ⟨B₅,D,h₅,hp₅,hDo,hDc,hqD,_,hDI,jDV⟩ :=
    qw912_cut rect hj.fwd hp hqj' (hj.innerOpen.inter hNo)
      (qw912_inter hj.innerConic hNc) ⟨hqj,hqN⟩ hVo hVc hqV
  have hDW : D ⊆ Wj := fun _ hz => (hDI hz).1
  have hDN : D ⊆ N := fun _ hz => (hDI hz).2
  obtain ⟨B₆,H,h₆,hp₆,hHo,hHc,hqH,_,hHI,tHD⟩ :=
    qw912_cut rect ht.fwd hp hqt' (ht.innerOpen.inter (hTo.inter hGo))
      (qw912_inter ht.innerConic (qw912_inter hTc hGc)) ⟨hqt,hqT,hq⟩ hDo hDc hqD
  obtain ⟨B₇,U,h₇,hp₇,hUo,hUc,hqU,hUi,hUH,iUM⟩ :=
    qw912_cut rect hi hp hqi hHo hHc hqH hMo hMc hqM
  have hUG : U ⊆ G := fun _ hz => (hHI (hUH hz)).2.2
  let Ω := B ∩ (B₁ ∩ (B₂ ∩ (B₃ ∩ (B₄ ∩ (B₅ ∩ (B₆ ∩ B₇))))))
  have hΩ : IsOpen Ω := hs.paramOpen.inter (h₁.inter (h₂.inter
    (h₃.inter (h₄.inter (h₅.inter (h₆.inter h₇))))))
  have hpΩ : p₀ ∈ Ω := ⟨hp,hp₁,hp₂,hp₃,hp₄,hp₅,hp₆,hp₇⟩
  refine ⟨Ω,U,hΩ,hpΩ,inter_subset_left,hUo,hUc,hqU,hUG,?_,?_⟩
  · rintro p ⟨_,_,_,_,_,h5,h6,h7⟩
    exact ⟨fun _ hz => hMUs (iUM p h7 hz), fun _ hz => hDW (tHD p h6 (hUH hz)),
      fun _ hz => hVS (jDV p h5 (tHD p h6 (hUH hz)))⟩
  intro Δ W hΔo hΔ hWo hWc hWU
  have hΔB : Δ ⊆ B := fun _ hz => (hΔ hz).1
  have hWG := hWU.trans hUG
  have hWWt : W ⊆ Wt := fun _ hz => (hHI (hUH (hWU hz))).1
  have hWT : W ⊆ T := fun _ hz => (hHI (hUH (hWU hz))).2.1
  have hWi := hWU.trans hUi
  have hNU : N ⊆ Uj := fun _ hz => (hNA hz).1
  have hDU := hDN.trans hNU
  have hDS : D ⊆ St := fun _ hz => (hNA (hDN hz)).2
  have hNT : ∀ p ∈ Δ, MapsTo (t' p) N T :=
    fun p hz => tNT p (hΔ hz).2.2.1
  have hVN : ∀ p ∈ Δ, MapsTo (j' p) V N :=
    fun p hz => jVN p (hΔ hz).2.2.2.1
  have hWD : ∀ p ∈ Δ, MapsTo (t p) W D :=
    fun p hz _ hx => tHD p (hΔ hz).2.2.2.2.2.2.1 (hUH (hWU hx))
  have hWM : ∀ p ∈ Δ, MapsTo (i p) W M :=
    fun p hz _ hx => iUM p (hΔ hz).2.2.2.2.2.2.2 (hWU hx)
  have hTN := ht.rev.transport Δ T N hΔo hΔB hTo hTc hT hNo hNc hNV hNT
  have hY (l : Fin 3) := qw912_f4_coordY hΔo hTo hTc l
  have hRY (l : Fin 3) := hTN 0 _ (hY l)
  refine ⟨hΔo,hj.fwd.srcOpen,hj.fwd.srcConic,hWo,hWc,hWG.trans hGsec,
    T,V,M,N,kjInv,φtInv,fun p q => t' p (j' p q),hVo,hVc,hVS,hWT,?_,?_,?_,hRY,
    hj.rev.transport Δ N V hΔo hΔB hNo hNc hNU hVo hVc hVV hVN,
    hs.transport Δ V M hΔo hΔB hVo hVc hVSs hMo hMc hMUs (fun p hz => sMV p (hΔ hz).2.2.2.2.1),
    hi.transport Δ M W hΔo hΔB hMo hMc hMSi hWo hWc hWi hWM⟩
  · intro p hz
    have hb := hΔB hz
    have hjd := jDV p (hΔ hz).2.2.2.2.2.1
    refine ⟨qw912_word word hs hi hb hVSs hMo hMc hMUs hMSi hWi (hWM p hz)
        (fun z hx => he p hb z (hWG hx)),
      qw912_word word hj.fwd ht.fwd hb hVS hDo hDc hDU hDS (hWT.trans hT) (hWD p hz)
        (fun _ _ => rfl),
      qw912_word word ht.rev hj.rev hb hT hNo hNc hNV hNU hVV (hVN p hz) (fun _ _ => rfl),
      fun _ hx => hjd (hWD p hz hx), ?_,
      (qw912_cont ht.rev hb hNV).comp (qw912_cont hj.rev hb hVV) (hVN p hz), ?_⟩
    · intro z hx
      change t' p (j' p (j p (t p z))) = z
      rw [hj.left p hb _ (hDU (hWD p hz hx)), ht.left p hb _ (hT (hWT hx))]
    · intro z hx c hc
      exact (congrArg (t' p) (hj.rev.homog p hb z (hVV hx) c hc)).trans
        (ht.rev.homog p hb _ (hNV (hVN p hz hx)) c hc)
  · intro p hz m X hX
    have hb := hΔB hz
    have hjA : MapsTo (j p) A S := fun _ hx => hj.fwd.maps p hb hx.1
    have hAV : MapsTo (j' p) V A := fun _ hx => hNA (hVN p hz hx)
    have hX' := ((hj.fwd.sheaf p hb S A hj.fwd.srcOpen hj.fwd.srcConic Subset.rfl
      hAo hAc inter_subset_left hjA).2.2.2.2.1 m X hX).1
    have htEq := ht.cancelSrc p hb A T N hAo hAc inter_subset_right hTo hTc hT
      hNo hNc hNV hNA (tTA p (hΔ hz).2.1) (hNT p hz) m _ hX'
    have hstep := (hj.rev.sheaf p hb N V hNo hNc hNU hVo hVc hVV (hVN p hz)).1 _ _ htEq
    have hjEq := hj.cancelSrc p hb S A V hj.fwd.srcOpen hj.fwd.srcConic Subset.rfl
      hAo hAc inter_subset_left hVo hVc hVV hVS hjA hAV m _ hX
    exact fun d q hx => (hstep d q hx).trans (hjEq d q hx)
  · intro p hz l
    have hb := hΔB hz
    have hjEq := hj.cancelTgt p hb N V D hNo hNc hNU hVo hVc hVV
      hDo hDc hDW hDN (hVN p hz) (jDV p (hΔ hz).2.2.2.2.2.1) 0 _
      (qw912_f4_at_param (hRY l) hz)
    have hstep := (ht.fwd.sheaf p hb D W hDo hDc hDS hWo hWc (hWT.trans hT)
      (hWD p hz)).1 _ _ hjEq
    have htEq := ht.cancelTgt p hb T N W hTo hTc hT hNo hNc hNV
      hWo hWc hWWt hWT (hNT p hz) (fun _ hx => hDN (hWD p hz hx)) 0 _
      (qw912_f4_at_param (hY l) hz)
    exact fun d q hx => (hstep d q hx).trans (htEq d q hx)

end ProjectiveTwistorEinsteinGerms.Cards
end
