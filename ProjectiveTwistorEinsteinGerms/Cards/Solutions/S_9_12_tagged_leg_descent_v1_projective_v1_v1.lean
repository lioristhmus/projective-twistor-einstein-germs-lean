module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_tagged_leg_descent_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_open_presentation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_leg_descent_v1
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

private theorem vec_eta (q : H3ModQ) : (![q 0, q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

private lemma cone_eq (V : Set H3ModQ) : opModToH3Set (h1SymbolCone V) = h3ConeDom V := by
  ext q
  change ((![q.1 0,q.1 1] : H3ModQ) ∈ V ∧ q.2 ≠ 0) ↔ q.1 ∈ V ∧ q.2 ≠ 0
  rw [vec_eta]

private theorem jsRestrict {X Y : Set H3ModQ} (ho : IsOpen X) (hs : X ⊆ Y)
    {d : ℤ} {v : OpModSec} (hv : opModIsAnalytic d (h1SymbolCone Y) v) :
    opModIsAnalytic d (h1SymbolCone X) v := by
  have h := hv.2
  rw [cone_eq] at h
  have hm : h3ConeDom X ⊆ h3ConeDom Y := fun _ hx => ⟨hs hx.1,hx.2⟩
  refine ⟨fun k hk p hp => hv.1 k hk p ⟨hs hp.1,hp.2⟩,?_⟩
  rw [cone_eq]
  exact ⟨ho.prod isOpen_ne, fun _ hp _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩, fun _ hp => hp.2,
    fun r => ⟨(h.2.2.2.1 r).1.mono hm,fun p hp => (h.2.2.2.1 r).2 p (hm hp)⟩,
    fun K hk hK => h.2.2.2.2 K hk (hK.trans hm)⟩

-- Take the joint test from the actual tagged edge, then cut only its output.
-- The given representative at p need not itself extend to the product.
private theorem onProduct {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {p : P} {Ωj : Set P} {Sj Ti Tj Xi Xj X₀ Y₀ : Set H3ModQ}
    {χi χj : P → H3ModQ → H3ModQ} {Bi Bj Cj std : P → OpModSec → OpModSec}
    {read : OpModSec → OpModSec}
    (chart : h912JoinedChartV1 Ωj Tj Sj χj Bj Cj) (hp : p ∈ Ωj)
    (sub : Xi ⊆ X₀) (ox : IsOpen Xj) (sx : Xj ⊆ Y₀ ∩ Sj)
    (oi : IsOpen (h912JoinedDomainV1 Ti χi Xi p))
    (oj : IsOpen (h912JoinedDomainV1 Tj χj Xj p))
    (onto : χj p '' h912JoinedDomainV1 Tj χj Xj p = Xj)
    (eq : ∀ d v, opModIsAnalytic d (h1SymbolCone (h912JoinedDomainV1 Tj χj Xj p)) v →
      opModEqOn (h1SymbolCone (h912JoinedDomainV1 Ti χi Xi p))
        (read v) (h912JoinedWordV1 Bi std Cj p v)) :
    let Yi := h912JoinedDomainV1 Ti χi Xi p
    let wide := h912JoinedDomainV1 Ti χi X₀
    let word := h912JoinedWordV1 Bi std Cj
    ∀ Ω₀ : Set P, p ∈ Ω₀ → h912JoinedOpenV1 Ω₀ Ti χi X₀ →
    h912JoinedEdgeV1 Ω₀ X₀ Y₀ Tj wide (h912JoinedDomainV1 Tj χj Y₀) χj Bi Bj Cj std →
    ∀ w ∈ Yi, ∃ Δ Z, IsOpen Δ ∧ p ∈ Δ ∧ Δ ⊆ Ω₀ ∧ IsOpen Z ∧ w ∈ Z ∧
      Z ⊆ Yi ∧ (∀ s ∈ Δ, Z ⊆ wide s) ∧
      ∀ d v, h4JointModuleFamilyV1 Δ Y₀ d v →
        let input := fun s => Bj s (v s)
        let right := fun s => Bi s (std s (v s))
        opModEqOn (h1SymbolCone Z) (read (input p)) (word p (input p)) ∧
        opModEqOn (h1SymbolCone Z) (read (input p)) (right p) ∧
        h912JoinedEquationV1 Δ Z d (fun s => word s (input s)) right := by
  intro Yi wide word Ω₀ h₀ opened edge w hw
  have inside : w ∈ wide p := ⟨hw.1,sub hw.2⟩
  obtain ⟨Δ,V,oΔ,pΔ,sΔ,ov,wv,sv⟩ := (opened.2 p h₀).2.2 w inside
  let Z := V ∩ Yi
  have oz : IsOpen Z := ov.inter oi
  have sz : ∀ s ∈ Δ, Z ⊆ wide s := fun s hs => inter_subset_left.trans (sv s hs)
  have filt := (chart.fibre p hp Xj _ ox (sx.trans inter_subset_right)
    oj inter_subset_left onto).1.1
  refine ⟨Δ,Z,oΔ,pΔ,sΔ,oz,⟨wv,hw⟩,inter_subset_right,sz,?_⟩
  intro d v hv input right
  have h := eq d _ (filt d _ (jsRestrict ox (sx.trans inter_subset_left) (hv.1 p pΔ)))
  have he := (edge.2.2 Δ Z oΔ sΔ oz sz).1 d v hv
  have er : opModEqOn (h1SymbolCone Z) (read (input p)) (word p (input p)) :=
    fun m t ht => h m t ⟨ht.1.2,ht.2⟩
  exact ⟨er,fun m t ht => (er m t ht).trans (he.1 p pΔ m t ht),he⟩

set_option maxHeartbeats 4800000 in
set_option maxRecDepth 7200 in
/-- Start with the second orientation of the chosen leg. Use a single
representative for the projective point before introducing the tags. -/
theorem S_9_12_tagged_leg_descent_v1_projective_v1_v1
    (charts : T_4_2_sky_open_presentation) (descent : T_9_12_leg_descent_v1) :
    T_9_12_tagged_leg_descent_v1_projective_v1 := by
  intro k ι V E U C α γ δ β _ _ _ _ _ _ _ _ a₁ Tin Rrad D₀' Λ O sites F p P Q z Lam
    Out h g₀ root R₀ leg hQ kept validLeg realized L
  obtain ⟨hi,hX,hV,_⟩ := kept
  obtain ⟨ht,hf,hlegs⟩ := realized.2.2.2.2.2
  obtain ⟨n,R,S,outer,mid,W,Z,P₁,P₂,UR,US,TR,TS,hdata⟩ := hlegs.2.2.2.2
  have hnb := hdata.2.2.2.2
  have hnorm := hnb.2.2.2
  have hlt := hnorm.2.2.2.2
  refine ⟨ht,hf,n,R,S,outer,mid,W,Z,P₁,P₂,UR,US,TR,TS,?_⟩
  intro cR cS
  refine ⟨hdata.1,hdata.2.1,hdata.2.2.1,hdata.2.2.2.1,hnb.2.2.1,hnorm.1,hnorm.2.1,?_⟩
  intro θ
  obtain ⟨a',b',u',rep⟩ := charts.2.2.1 θ
  obtain ⟨a₀,b₀,x,y,hsky⟩ := hlt.2.2 a' b' u'
  have hmod := hsky.2.2.2.2
  have roots := hmod.2.2.2.2.2.1
  refine ⟨a₀,b₀,x,y,?_⟩
  intro a l J I A₀ C₀ b
  refine ⟨((charts.1 _ _ _ _ _ _).mpr hsky.1).symm.trans rep,hsky.2.2.2.1,
    hmod.1,hmod.2.1,hmod.2.2.1,hmod.2.2.2.1,?_⟩
  intro Tag label s r B M ch Ω Tg Sg χ f g Δ D₀ D₁ D₂ D₃ G H₀ A K₀' idx old ray valid
    joined edges reading tr std word dom D KOp Fm fromStd
  have tagRead (t : Tag) (q : H3ModQ) (hq : valid t q) : reading t q := by
    have hx := (hX (label t) 0).mpr ((ch t).root hq.2.1)
    have hv : q ∈ R₀.atlas.V (label t) := by
      rw [hV (label t)]
      exact (ch t).angles hq.2.2.1
    have mark := roots (label t) q hx hv
    rw [hi (label t)] at mark
    have one := mark ((charts.1 _ _ _ _ _ _).mp (rep.trans hq.1.symm))
    exact ⟨one.1,one.2.2.2 (edges t) p hq.2.2.2.2.2.1 hq.2.2.2.2.2.2⟩
  have same (i j : Tag) (q r' : H3ModQ) (hq : valid i q) (hr : valid j r') :
      P1P1Same ((Q p).modPatch (idx i)).1 ((Q p).modPatch (idx i)).2 (q 0,q 1)
        ((Q p).modPatch (idx j)).1 ((Q p).modPatch (idx j)).2 (r' 0,r' 1) :=
    (charts.1 _ _ _ _ _ _).mp (hq.1.trans hr.1.symm)
  have atOne (t : Tag) (q : H3ModQ) (hq : valid t q) :
      ((q 0,q 1),1) ∈ (Q p).modDom 0 (idx t) :=
    ((ch t).chosen (z p) hq.2.1).2.2.2.2.2.1 q hq.2.2.1 1 one_ne_zero
  refine ⟨tagRead,?_⟩
  intro i j k' q r' u hq hr hu φ' C' act X₀ hx Y₀ hy L₀ hl K₀ hk
  have rd := tagRead i q hq
  have mi := hq.2.2.2
  have mj := hr.2.2.2
  have small := inter_mem hy ((joined j).source.mem_nhds mj.2.1)
  have run := descent hQ validLeg.1 validLeg.2.1 validLeg.2.2.1 hlegs.1 ht
    (idx i) (idx j) (idx k') a l (q 0,q 1) (r' 0,r' 1) (u 0,u 1) x y
    rd.1 hsky.2.2.2.1 hmod.1 (same i j q r' hq hr) (same i k' q u hq hu)
    (atOne j r' hr) (atOne k' u hu)
    (edges i) mi.2.2.1 mi.2.2.2 (edges j) mj.2.2.1 mj.2.2.2
    R S cR cS UR US a₀ b₀ (P₁ a l) (P₂ a l) rd.2
    ((ch i).chosen (z p) hq.2.1) ((ch j).chosen (z p) hr.2.1)
    (by simpa only [vec_eta] using hq.2.2.1) (by simpa only [vec_eta] using hr.2.2.1)
    (joined i) (joined j) mi.1 mj.1 (by simpa only [vec_eta] using mi.2.1)
    (by simpa only [vec_eta] using mj.2.1)
  obtain ⟨T,N,X,X',H,K,Xi,Ki,Rv,out⟩ := run X₀ (by simpa only [vec_eta] using hx)
    _ (by simpa only [vec_eta] using small) L₀ hl K₀ hk
  refine ⟨T,N,X,X',H,K,Xi,Ki,Rv,?_⟩
  intro Yi Yj toStd actual
  obtain ⟨ox,sx,ox',sx',oh,sh,ok,sk,oi,si,oki,ski,qi,rj,xh,yk,oyi,ontoI,oyj,ontoJ⟩ := out.1
  have units := out.2.2.2
  have ops := units.2.2.2.2
  have maps := ops.2.2.2.2.2
  have eq := maps.2.2.2.2.2
  refine ⟨⟨ox,sx,ox',sx'.trans inter_subset_left,oh,sh,ok,sk,oi,si,oki,ski,
      by simpa only [vec_eta] using qi,by simpa only [vec_eta] using rj,xh,yk,oyi,ontoI,oyj,ontoJ⟩,
    out.2.1,out.2.2.1,units.1,units.2.1,units.2.2.1,units.2.2.2.1,
    ops.1,ops.2.1,ops.2.2.1,ops.2.2.2.1,ops.2.2.2.2.1,
    maps.1,maps.2.1,maps.2.2.1,maps.2.2.2.1,maps.2.2.2.2.1,eq,?_⟩
  exact onProduct (Ti := Tg i) (χi := χ i) (Bi := f i) (std := std i j)
    (read := toStd ∘ actual) (joined j) mj.1 (si.trans sx) ox' sx' oyi oyj ontoJ
    (fun d v hv => (eq d v hv).2.2)

end ProjectiveTwistorEinsteinGerms.Cards
end
