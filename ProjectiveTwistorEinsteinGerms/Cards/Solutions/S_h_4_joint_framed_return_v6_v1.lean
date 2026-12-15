module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_joint_framed_return_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_framed_regenerated_family_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_joint_mixed_transition_v6
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private theorem local_smul {d : ℤ} {W : Set ((ℂ × ℂ) × ℂ)} {v : OpModSec} (c : ℂ)
    (hv : opModIsAnalytic d W v) : opModIsAnalytic d W (opModSmul c v) := by
  refine ⟨fun k hk pt hpt => by simp [opModSmul, hv.1 k hk pt hpt],
    hv.2.1, hv.2.2.1, hv.2.2.2.1,
    fun r => ⟨fun qt hqt => analyticAt_const.mul ((hv.2.2.2.2.1 r).1 qt hqt),
      fun qt hqt s hs => by
        change c * h3ModPiece (opModToH3Form d v) r (qt.1, s * qt.2) =
          s ^ (d - ↑r) * (c * h3ModPiece (opModToH3Form d v) r qt)
        rw [(hv.2.2.2.2.1 r).2 qt hqt s hs]
        ring⟩,
    fun K hKc hKW => by
      obtain ⟨M, A, hM, hA, hbd⟩ := hv.2.2.2.2.2 K hKc hKW
      refine ⟨‖c‖ * M, A, mul_nonneg (norm_nonneg c) hM, hA, fun r qt hqt => ?_⟩
      change ‖c * opModToH3Form d v r qt.1 qt.2‖ ≤ ‖c‖ * M * A ^ r * (r.factorial : ℝ)
      rw [norm_mul]
      calc ‖c‖ * ‖opModToH3Form d v r qt.1 qt.2‖
          ≤ ‖c‖ * (M * A ^ r * (r.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (hbd r qt hqt) (norm_nonneg c)
        _ = ‖c‖ * M * A ^ r * (r.factorial : ℝ) := by ring⟩

private theorem vec_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]


private lemma restrictJoint {Δ : Set E} {L V : Set H3ModQ} {d : ℤ}
    {u : E → OpModSec} (h : h4JointModuleFamilyV1 Δ V d u)
    (ol : IsOpen L) (sl : L ⊆ V) : h4JointModuleFamilyV1 Δ L d u := by
  have sub : h3ConeDom L ⊆ h3ConeDom V := fun _ h => ⟨sl h.1,h.2⟩
  refine ⟨?_,fun r => (h.2.1 r).mono (Set.prod_mono Subset.rfl sub),
    fun K W cK sK cW sW => h.2.2 K W cK sK cW (sW.trans sub)⟩
  intro a ma
  have u := h.1 a ma
  have c : h1SymbolCone L ⊆ h1SymbolCone V := fun _ h => ⟨sl h.1,h.2⟩
  have t : opModToH3Set (h1SymbolCone L) ⊆ opModToH3Set (h1SymbolCone V) := fun _ h => c h
  have eq : opModToH3Set (h1SymbolCone L) = h3ConeDom L := by
    ext z
    change ((![z.1 0,z.1 1] : H3ModQ) ∈ L ∧ z.2 ≠ 0) ↔ (z.1 ∈ L ∧ z.2 ≠ 0)
    rw [vec_eta]
  have ho : IsOpen (opModToH3Set (h1SymbolCone L)) := by
    rw [eq]
    exact (ol.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  exact ⟨fun k hk pt hp => u.1 k hk pt (c hp),ho,
    fun qt hqt b hb => ⟨hqt.1,mul_ne_zero hb hqt.2⟩,fun qt hqt => hqt.2,
    fun r => ⟨(u.2.2.2.2.1 r).1.mono t,fun qt hqt b hb => (u.2.2.2.2.1 r).2 qt (t hqt) b hb⟩,
    fun K hK sk => u.2.2.2.2.2 K hK (sk.trans t)⟩


private lemma h3tr_axis_mem {V : Set H3ModQ} {q : H3ModQ} {z θ : ℝ} {t : ℂ}
    (hq : q ∈ V) (hz : 0 < z) (hθ : 0 < θ) (ht : t ≠ 0) :
    ((![0,q 0,q 1], ![t,0,0]) : F1PhasePt) ∈ h3Tube V z θ :=
  ⟨ht, by simpa [h3BaseQ, show (![q 0,q 1] : H3ModQ) = q from funext fun i => by fin_cases i <;> rfl] using hq, by simpa using hz, by simpa using hθ, by simpa using hθ⟩



theorem S_h_4_joint_framed_return_v6_v1
    (framed : T_h_4_framed_regenerated_family_v6)
    (jets : T_h_4_joint_mixed_transition_v6) :
    T_h_4_joint_framed_return_v6 := by
  classical
  intro k κ V₀ E U₀ C α β _ _ _ _ _ _ _ a₀ Tin R Dg L₀ Y₀ sites H D ι _ _ _
    π O f h p β₀ E₀ A R₀ G B s η t Ω back Λ Z S T val active tri pB og frame hp hedge hal hπ
    patch zero hf near near' moving allow sel
  obtain ⟨n,r,L,c,V,all,ev,tail⟩ := framed H π O f h p A R₀ G B s η t Ω back Λ val active tri
    pB og frame hp hedge hal hπ patch zero hf near near' moving
  refine ⟨n,r,L,c,V,all,ev,?_⟩
  obtain ⟨S₀,δ₀,fin,d,Z₀,os,ps,sg,chart,cover,cross,coc,vec,solve⟩ := tail
  refine ⟨S₀,δ₀,fin,d,Z₀,?_⟩
  intro l u σ U q a label Y w ρ tilt ratio window root native vector solves
  refine ⟨os,ps,sg,chart,cover,cross,coc,vec,?_⟩
  intro va o z₀ ho
  obtain ⟨b,ab,gauge⟩ := solve va o z₀ ho
  refine ⟨b,ab,gauge,?_⟩
  intro μ m i j z hz
  obtain ⟨⟨e,ee⟩,⟨T',Δ,P,M,N,R,hm,mp,sq⟩,_⟩ := (gauge μ m).2.2.2.2.2 i j z hz
  refine ⟨e,T',Δ,P,M,N,R,?_⟩
  intro A₀ Q
  refine ⟨ee.1,ee.2.1,ee.2.2.2,sq,?_⟩
  intro X K V₁ ox xm xs ok km ov vm
  have ca (h₁) (hh : z ∈ U h₁) := (chart h₁).2.2.2.2 z hh
  have slot (h₁) (hh : z ∈ U h₁) (ν) (hn : ν ∈ S₀) := (ca h₁ hh).2.2.2.2.2.2 ν hn
  have est (h₁) (hh : z ∈ U h₁) : q h₁ z ∈ (l h₁).St :=
    (all (d h₁)).2.2 (ca h₁ hh).2.1
  have left : A.left e = a i := ee.1
  have right : A.right e = a j := ee.2.1
  have li : (l i).i = A.lab (A.left e) := by rw [left]; exact (all _).1.1
  have lj : (l j).i = A.lab (A.right e) := by rw [right]; exact (all _).1.1
  have ai : (l i).a = A.N (A.left e) := by rw [left]; exact (all _).1.2.1
  have aj : (l j).a = A.N (A.right e) := by rw [right]; exact (all _).1.2.1
  have ang (ν) (hn : ν ∈ S₀) :
      h3FibreMoveV5 (O ν.1) (l i).i (l j).i (q i z) = q j z :=
    ((cross i j z hz).2.2 ν hn).2.2.1
  have link (i) : (l i).valid O Z f h p := (all (d i)).1.2.2.2.1
  have fam := jets O Z f h p (l i) (l j) Δ P M N R T' (link _) (link _) sq
    A R₀ G B s η t val tri (u j) e li lj ai aj right μ
    ⟨(slot i hz.1 μ m).1,(slot j hz.2 μ m).1⟩ hm ee.2.2.1 (q i z) (est i hz.1)
  dsimp only at fam
  rw [ang μ m] at fam
  obtain ⟨W,L',V',ow,mw,sw,ol,ml,sl,ov',mv,sv,box,family⟩ :=
    fam ee.2.2.2 (est j hz.2) (slot j hz.2 μ m).2.1 mp X K V₁ ox xm xs ok km ov vm
  have inp : ∀ᶠ ν in 𝓝 μ, (l i).a.f ν (h1ChosenStraighteningAxisV1 (q i z) 1) ∈ P := by
    obtain ⟨_,_,_,_,_,_,gi,_⟩ := sq
    have av := (link i).1
    have aq : q i z ∈ (l i).a.V := by
      rw [ai,left]
      have core := (val.2.2.2.2.2.1 _).2 _ (slot i hz.1 μ m).2.1
      exact ((val.2.2.2.2.1 _).2.2.2.2 _ core.1).2.2.1
    have am : μ ∈ (l i).a.W := by
      rw [ai,left]
      have core := (val.2.2.2.2.2.1 _).2 _ (slot i hz.1 μ m).2.1
      exact ((val.2.2.2.2.1 _).2.2.2.2 _ core.1).2.1
    let pt := h1ChosenStraighteningAxisV1 (q i z) 1
    have c₀ : ContinuousAt (fun ν : D × MPt => (ν,pt)) μ :=
      continuousAt_id.prodMk continuousAt_const
    exact ((av.pair.analytic (μ,pt) ⟨am,h3tr_axis_mem aq av.pos av.slope one_ne_zero⟩).continuousAt.comp
      (f := fun ν : D × MPt => (ν,pt)) c₀).eventually (gi.tgtOpen.eventually_mem mp)
  obtain ⟨W₀,inside,op₀,in₀⟩ := _root_.mem_nhds_iff.mp (inp.and
    (show ∀ᶠ ν in 𝓝 μ, ν ∈ W ∩ S₀ from (ow.inter os).mem_nhds ⟨mw,m⟩))
  have sub : W₀ ⊆ W := fun _ hh => (inside hh).2.1
  have sub₀ : W₀ ⊆ S₀ := fun _ hh => (inside hh).2.2
  have stays (ν) (hn : ν ∈ W₀) : w ν j z ∈ X := by
    have a₁ := (box ν (sub hn)).2.2 mv
    change (l j).χ ν (h3FibreMoveV5 (O ν.1) (l i).i (l j).i (q i z)) ∈ X at a₁
    rw [ang ν (sub₀ hn)] at a₁
    exact a₁
  refine ⟨W₀,L',V',op₀,in₀,sub₀,ol,ml,sl,ov',mv,sv,?_,?_⟩
  · intro ν hn
    exact ⟨(box _ (sub hn)).1,(sw (sub hn)).2,(inside hn).1,
      (box _ (sub hn)).2.1 mv,stays ν hn⟩
  intro W' op' sub' k v hv
  have eq := family W' op' (sub'.trans sub) k v hv
  refine ⟨eq.1,eq.2,?_⟩
  intro ν hn I J g h' wi wj ei ej
  have νw := sub' hn
  have νs := sub₀ νw
  have nb : b ν j ≠ 0 := (gauge ν νs).1 j
  have nz := wj.2.1
  have pair := ((gauge ν νs).2.2.2.2.2 i j z hz).2.2 I J g h' wi wj ei ej e T'
    ⟨ee.1,ee.2.1,(sw (sub νw)).2,ee.2.2.2⟩
    ⟨Δ,P,M,N,R,(box ν (sub νw)).1,(inside νw).1,sq⟩
  obtain ⟨X',Y',ox',mx,sx,oy',my,sy,ij,ji,_,read⟩ :=
    pair L' X ol ((box _ (sub νw)).2.1 mv) ox (stays _ νw)
  refine ⟨X',Y',ox',mx,sx,oy',my,sy,ij,ji,?_⟩
  have v' := (restrictJoint hv oy' (sy.trans inter_subset_left)).1 ν hn
  have un : opModSmul (b ν j / h') (opModSmul (h' / b ν j) (v ν)) = v ν := by
    funext r x y
    change b ν j / h' * (h' / b ν j * v ν r x y) = v ν r x y
    rw [← mul_assoc,div_mul_div_cancel₀ nz,div_self nb,one_mul]
  have end₀ := read k _ (local_smul (h' / b ν j) v')
  rw [un] at end₀
  exact end₀

end ProjectiveTwistorEinsteinGerms.Cards
end
