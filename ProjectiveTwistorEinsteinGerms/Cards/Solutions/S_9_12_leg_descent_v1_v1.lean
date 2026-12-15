module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_leg_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_descent_germ_v1
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

-- Local cancellation on the three matched cones, as in the mixed leg reading.
private abbrev Dom := Set ((ℂ × ℂ) × ℂ)
private abbrev Arrow := OpModSec → OpModSec

-- Analyticity depends on the representative only through its values on the open cone.
private theorem analyticCongr {U : Dom} {j : ℤ} {p q : OpModSec}
    (hp : opModIsAnalytic j U p) (eq : opModEqOn U p q) : opModIsAnalytic j U q := by
  obtain ⟨hf,ho,hc,hn,ha,hg⟩ := hp
  have e (r : ℕ) (x : H3ModPt) (hx : x ∈ opModToH3Set U) :
      h3ModPiece (opModToH3Form j p) r x = h3ModPiece (opModToH3Form j q) r x :=
    eq (j - (r : ℤ)) ((x.1 0,x.1 1),x.2) hx
  refine ⟨fun k hk x hx => (eq k x hx).symm.trans (hf k hk x hx),ho,hc,hn,
    fun r => ⟨?_,?_⟩,?_⟩
  · intro x hx
    exact ((ha r).1 x hx).congr (Filter.eventually_of_mem (ho.mem_nhds hx) (e r))
  · intro x hx c hc'
    rw [← e r _ (hc x hx c hc'),← e r x hx]
    exact (ha r).2 x hx c hc'
  · intro K hk hs
    obtain ⟨M,A,hm,ha',hb⟩ := hg K hk hs
    refine ⟨M,A,hm,ha',fun r x hx => ?_⟩
    change ‖h3ModPiece (opModToH3Form j q) r x‖ ≤ _
    rw [← e r x (hs hx)]
    exact hb r x hx

private def carries (X Y : Dom) (f : Arrow) : Prop :=
  (∀ j p, opModIsAnalytic j X p → opModIsAnalytic j Y (f p)) ∧
  (∀ j p q, opModIsAnalytic j X p → opModIsAnalytic j X q → opModEqOn X p q →
    opModEqOn Y (f p) (f q))

private def cancels (X : Dom) (g f : Arrow) : Prop :=
  ∀ j p, opModIsAnalytic j X p → opModEqOn X (g (f p)) p

private theorem compose {X Y Z : Dom} {f g : Arrow}
    (gf : carries Y Z g) (ff : carries X Y f) : carries X Z (g ∘ f) :=
  ⟨fun j p hp => gf.1 j _ (ff.1 j p hp),
   fun j p q hp hq eq =>
     gf.2 j _ _ (ff.1 j p hp) (ff.1 j q hq) (ff.2 j p q hp hq eq)⟩

private theorem chain {X : Dom} {p q r : OpModSec}
    (a : opModEqOn X p q) (b : opModEqOn X q r) : opModEqOn X p r :=
  fun k x hx => (a k x hx).trans (b k x hx)

private theorem reverseEq {X : Dom} {p q : OpModSec}
    (a : opModEqOn X p q) : opModEqOn X q p :=
  fun k x hx => (a k x hx).symm

-- Compare the exact H.1 domain with the punctured cone, including all scales.
private theorem oldChart {ι : Type} {O : IndependentOperatorTuple ι} {i : ι}
    {p₀ : ℂ × ℂ} {V X : Set H3ModQ} {z t : ℝ}
    {phase : F1PhasePt → F1PhasePt} {straight : F1ZSym → F1ZSym} {e eInv : Arrow}
    (hO : OpIsLocallyStandardModuleAtV2 O 0)
    (hc : H1ChosenStraighteningV1 O 0 i p₀ V z t phase straight e eInv)
    (ho : IsOpen X) (hs : X ⊆ V) :
    let S := h1SymbolCone X
    carries S S e ∧ carries S S eInv ∧ cancels S eInv e ∧ cancels S e eInv := by
  have hl := hc.2.2.2.2.2.2.2.2.2.2.2.2 X ho hs
  have hw : {p ∈ O.modDom 0 i | (![p.1.1,p.1.2] : H3ModQ) ∈ X} = h1SymbolCone X := by
    ext p
    constructor
    · rintro ⟨hm,hv⟩
      exact ⟨hv,((hO.1 i).2 p hm).1⟩
    · rintro ⟨hv,hn⟩
      exact ⟨by simpa using hc.2.2.2.2.2.1 ![p.1.1,p.1.2] (hs hv) p.2 hn,hv⟩
  rw [hw] at hl
  have ha := hl.2.2.2.1
  have hi := hl.2.2.2.2.1
  exact ⟨⟨fun j p hp => (ha j p hp).1,fun j p q hp hq eq => (hl.1 j p q hp hq eq).1⟩,
    ⟨fun j p hp => (ha j p hp).2,fun j p q hp hq eq => (hl.1 j p q hp hq eq).2⟩,
    fun j p hp => (hi j p hp).1,fun j p hp => (hi j p hp).2⟩

-- A single calculation on all three matched cones. Each cancellation is passed
-- through the next map only after establishing analyticity on its own domain.
private theorem coordinateLaws {S₁ S₂ S₃ : Dom} {F Rv e eInv B C : Arrow}
    (f : carries S₁ S₂ F) (r : carries S₂ S₁ Rv)
    (rf : cancels S₁ Rv F) (fr : cancels S₂ F Rv)
    (i : carries S₁ S₁ e) (l : carries S₁ S₁ eInv)
    (li : cancels S₁ eInv e) (il : cancels S₁ e eInv)
    (b : carries S₁ S₃ B) (c : carries S₃ S₁ C)
    (cb : cancels S₁ C B) (bc : cancels S₃ B C) :
    let toStd := B ∘ e ∘ Rv
    let fromStd := F ∘ eInv ∘ C
    (∀ j p q, opModIsAnalytic j S₂ p → opModIsAnalytic j S₂ q → opModEqOn S₂ p q →
      opModEqOn S₃ (toStd p) (toStd q)) ∧
    (∀ j p q, opModIsAnalytic j S₃ p → opModIsAnalytic j S₃ q → opModEqOn S₃ p q →
      opModEqOn S₂ (fromStd p) (fromStd q)) ∧
    (∀ j p, opModIsAnalytic j S₁ p →
      opModIsAnalytic j S₃ (B (e p)) ∧
      opModEqOn S₃ (toStd (F p)) (B (e p)) ∧
      opModEqOn S₃ (toStd (F (eInv p))) (B p)) ∧
    (∀ j p, opModIsAnalytic j S₂ p →
      opModIsAnalytic j S₃ (toStd p) ∧ opModEqOn S₂ (fromStd (toStd p)) p ∧
      opModEqOn S₁ (C (toStd p)) (e (Rv p))) ∧
    ∀ j p, opModIsAnalytic j S₃ p →
      opModIsAnalytic j S₂ (fromStd p) ∧ opModEqOn S₃ (toStd (fromStd p)) p ∧
      opModEqOn S₁ (Rv (fromStd p)) (eInv (C p)) ∧
      opModEqOn S₁ (e (Rv (fromStd p))) (C p) := by
  intro toStd fromStd
  have bi := compose b i
  have af := compose bi r
  have fl := compose f l
  have df := compose fl c
  have read (j) (p) (hp : opModIsAnalytic j S₁ p) :
      opModEqOn S₃ (toStd (F p)) (B (e p)) :=
    bi.2 j _ _ (r.1 j _ (f.1 j p hp)) hp (rf j p hp)
  have std (j) (p) (hp : opModIsAnalytic j S₁ p) :
      opModEqOn S₃ (toStd (F (eInv p))) (B p) :=
    chain (read j _ (l.1 j p hp)) (b.2 j _ _ (i.1 j _ (l.1 j p hp)) hp (il j p hp))
  refine ⟨af.2,df.2,fun j p hp => ⟨bi.1 j p hp,read j p hp,std j p hp⟩,?_,?_⟩
  · intro j p hp
    have rp := r.1 j p hp
    have irp := i.1 j _ rp
    have ca := cb j _ irp
    have step := fl.2 j _ _ (c.1 j _ (af.1 j p hp)) irp ca
    have last := f.2 j _ _ (l.1 j _ irp) rp (li j _ rp)
    exact ⟨af.1 j p hp,chain step (chain last (fr j p hp)),ca⟩
  · intro j p hp
    have cp := c.1 j p hp
    have lcp := l.1 j _ cp
    have rd := rf j _ lcp
    exact ⟨df.1 j p hp,chain (std j _ cp) (bc j p hp),rd,
      chain (i.2 j _ _ (r.1 j _ (df.1 j p hp)) lcp rd) (il j _ cp)⟩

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

private theorem localChart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Ω : Set E} {T S X : Set H3ModQ} {χ : E → H3ModQ → H3ModQ}
    {B C : E → Arrow} {p : E}
    (h : h912JoinedChartV1 Ω T S χ B C) (hp : p ∈ Ω) (ox : IsOpen X) (sx : X ⊆ S) :
    let Y := h912JoinedDomainV1 T χ X p
    IsOpen Y ∧ χ p '' Y = X ∧
    h912JoinedMapV1 Y X (B p) ∧ h912JoinedMapV1 X Y (C p) ∧
    h912JoinedInverseV1 X (B p) (C p) ∧ h912JoinedInverseV1 Y (C p) (B p) := by
  intro Y
  have cp : ContinuousOn (χ p) T :=
    h.cont.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hp,hx⟩)
  have oy : IsOpen Y := cp.isOpen_inter_preimage h.target ox
  have eq : χ p '' Y = X := by
    apply Subset.antisymm
    · rintro _ ⟨q,hq,rfl⟩
      exact hq.2
    · intro x hx
      obtain ⟨q,hq,rfl⟩ := h.covers p hp (sx hx)
      exact ⟨q,⟨hq,hx⟩,rfl⟩
  exact ⟨oy,eq,h.fibre p hp X Y ox sx oy inter_subset_left eq⟩

private theorem oldTau {ι : Type} {O : IndependentOperatorTuple ι}
    {i j : ι} {X Y : Dom} (h : OpIsLocallyStandardModuleAtV2 O 0)
    (hxy : OpModOvPair O 0 i j Y X) :
    ∀ d v, opModIsAnalytic d Y v → opModIsAnalytic d X (O.tauMod 0 i j v) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hF,_⟩ := h
  exact (hF _ _ _ _ hxy).2.2.2

-- The last equality uses one direction of the old overlap. The extra
-- inverse overlap is only required for the smaller output coordinates.
private theorem changeTarget {X Xi Ki Yi Yj Xj : Set H3ModQ}
    {G₁ τ toStd ei Bi ej' Cj actual : Arrow}
    (ox : IsOpen Xi) (sx : Xi ⊆ X)
    (inp : carries (h1SymbolCone Yj) (h1SymbolCone Xj) (ej' ∘ Cj))
    (tr : ∀ d z, opModIsAnalytic d (h1SymbolCone Xj) z →
      opModIsAnalytic d (h1SymbolCone X) (τ z))
    (gm : carries (h1SymbolCone Xi) (h1SymbolCone Ki) G₁)
    (out : carries (h1SymbolCone Ki) (h1SymbolCone Yi) toStd)
    (co : ∀ d z, opModIsAnalytic d (h1SymbolCone Xi) z →
      opModIsAnalytic d (h1SymbolCone Yi) (Bi (ei z)) ∧
      opModEqOn (h1SymbolCone Yi) (toStd (G₁ z)) (Bi (ei z)))
    (desc : ∀ d z, opModIsAnalytic d (h1SymbolCone Yj) z →
      opModEqOn (h1SymbolCone Ki) (G₁ (τ (ej' (Cj z)))) (actual z)) :
    ∀ d z, opModIsAnalytic d (h1SymbolCone Yj) z →
      opModIsAnalytic d (h1SymbolCone Ki) (actual z) ∧
      opModIsAnalytic d (h1SymbolCone Yi) (Bi (ei (τ (ej' (Cj z))))) ∧
      opModEqOn (h1SymbolCone Yi) (toStd (actual z)) (Bi (ei (τ (ej' (Cj z))))) := by
  intro d z hz
  have old := jsRestrict ox sx (tr d _ (inp.1 d z hz))
  have left := gm.1 d _ old
  have e := desc d z hz
  have right := analyticCongr left e
  have pair := co d _ old
  exact ⟨right,pair.1,chain (reverseEq (out.2 d _ _ left right e)) pair.2⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 5000 in
/-- Use the same tagged inverse edges and the same physical labels in the
two readings. Restrict the real action before applying its coordinate map. -/
theorem S_9_12_leg_descent_v1_v1
    (germ : T_9_12_mixed_descent_germ_v1) : T_9_12_leg_descent_v1 := by
  intro E ι κ δ α β _ _ _ _ _ Λ O J I r L B rs rt Cs Ct ρ e f g U₀ V₀
    hO hJ hI ref rooted h0 i j k a l u v w x y label phase ar uv uw v0 w0
    p Ω S U V W Gi Hi Ai ki Ω' S' U' P W' Gj Hj Aj kj edgeI hp rayI edgeJ hp' rayJ
    n R₁ R₂ cR cS UR US a₀ b₀ P₁ P₂ read ui uj Vi Vj ri ti rj tj Fi Fj si sj ei ei' ej ej'
    chartI chartJ hui hvj Ωi Ωj Ti Tj Si Sj χi χj Bi Ci Bj Cj mixedI mixedJ pi pj us vs
    X₀ hx Y₀ hy L₀ hl K₀ hk A b R D K₁ K₂ G₁ G₂ φ' C' τ' act₁ old fromJ word
  have localMod : OpIsLocallyStandardModuleAtV2 O 0 := by
    have data : OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨_,hn,_,h,_⟩ := data
    exact h _ (mem_of_mem_nhds hn)
  have smallI := inter_mem (inter_mem hx (chartI.1.mem_nhds hui)) (mixedI.source.mem_nhds us)
  have smallJ := inter_mem (inter_mem hy (chartJ.1.mem_nhds hvj)) (mixedJ.source.mem_nhds vs)
  obtain ⟨Y,Z,N,M,T,X,X',H,K,law⟩ := germ hO hJ hI ref rooted h0 i j k a l u v w x y
    label phase ar uv uw v0 w0 edgeI hp rayI edgeJ hp' rayJ _ smallI _ smallJ L₀ hl K₀ hk
  have scale := law.1
  have hit := (scale 1 one_ne_zero).2.2.2.2.2.2
  obtain ⟨ox,sx,oy,sy,oh,sh,ok,sk⟩ := law.2.1
  have hN := law.2.2.1.2.2.2.2.2.2.2.2.2
  have hT := hN.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hL := law.2.2.2.1.2.2.2.2
  have eqs := law.2.2.2.2
  have ops := eqs.2.2.2.2.2
  have mods := ops.2.2
  -- Shrink only the output reading, leaving the input of descent fixed.
  obtain ⟨_,_,_,_,Xi,Li,Ki,_,reading⟩ :=
    read X (ox.mem_nhds hit.1.1) H (oh.mem_nhds hit.2.2.1.1) K (ok.mem_nhds hit.2.2.2.1)
  have h₁ := reading.2.2.2.2.2.2.2.2.2
  have ang := h₁.2.2.2.2.2.2.2.2.2
  have lift := ang.2.2.2.2.2.2.2.2.2
  have pairs := lift.2.2.2.2
  have win := pairs.2.2.2
  have rops := win.2.2.2.2.2.2.2.2.2
  have frames := rops.2.2.2.2.2.2.2.2.2
  obtain ⟨Fv,Tv,modData⟩ := frames.2.2.2.2.2
  refine ⟨T,N,X,X',H,K,Xi,Ki,Tv ∘ Fv,?_⟩
  intro Yi Yj toStd fromStd actual
  have oxi : IsOpen Xi := ang.2.2.2.1
  have sxi : Xi ⊆ X := ang.2.2.2.2.2.2.1
  have ski : Ki ⊆ K := ang.2.2.2.2.2.2.2.2.1
  have ci := localChart mixedI pi oxi (show Xi ⊆ Si from fun _ h => (sx (sxi h)).2)
  have cj := localChart mixedJ pj oy (show X' ⊆ Sj from fun _ h => (sy h).2)
  have oo := oldChart localMod chartI oxi (fun _ h => (sx (sxi h)).1.2)
  have oi := oldChart localMod chartJ oy (fun _ h => (sy h).1.2)
  have iso := modData.2.2.2.2.2 _ _ _ pairs.1 pairs.2.1 pairs.2.2.1
  have gm : carries (h1SymbolCone Xi) (h1SymbolCone Ki) G₁ :=
    ⟨fun d z hz => (iso.2.2.1 d z hz).1,iso.1⟩
  have coords := coordinateLaws (F := G₁) (Rv := Tv ∘ Fv) (e := ei) (eInv := ei')
    (B := Bi p) (C := Ci p) (S₃ := h1SymbolCone Yi) gm
    ⟨fun d z hz => (iso.2.2.2 d z hz).1,iso.2.1⟩
    (fun d z hz => (iso.2.2.1 d z hz).2) (fun d z hz => (iso.2.2.2 d z hz).2)
    oo.1 oo.2.1 oo.2.2.1 oo.2.2.2 ci.2.2.1 ci.2.2.2.1 ci.2.2.2.2.1 ci.2.2.2.2.2
  have out : h912JoinedMapV1 Yi Ki toStd :=
    ⟨fun d z hz => (coords.2.2.2.1 d z hz).1,coords.1⟩
  have inp : carries (h1SymbolCone Yj) (h1SymbolCone X') (ej' ∘ Cj p) :=
    compose (Y := h1SymbolCone X') oi.2.1 cj.2.2.2.1
  refine ⟨⟨ox,fun _ h => (sx h).1.1,oy,fun _ h => (sy h).1.1,oh,sh,ok,sk,oxi,sxi,
      ang.2.2.2.2.2.1,ski,ang.1,hit.2.1.1,hit.2.2.1.1,ang.2.2.1,ci.1,ci.2.1,cj.1,cj.2.1⟩,
    fun d hd => ⟨(scale d hd).2.1,(scale d hd).2.2.2.2.2.1⟩,
    ⟨hT.1,hT.2.1,hN.1,hN.2.1,hT.2.2.2.2.1,hL.1,hL.2.1⟩,
    eqs.1,eqs.2.1,eqs.2.2.1,eqs.2.2.2.1,ops.1,ops.2.1,
    mods.1,mods.2.1,mods.2.2.1,out,
    ⟨fun d z hz => (coords.2.2.2.2 d z hz).1,coords.2.1⟩,
    fun d z hz => (coords.2.2.2.1 d z hz).2.1,
    fun d z hz => (coords.2.2.2.2 d z hz).2.1,
    fun d z hz => (coords.2.2.1 d z hz).2.1,?_⟩
  apply changeTarget (τ := τ') (toStd := toStd) (ei := ei) (Bi := Bi p)
    (actual := actual) oxi sxi inp (oldTau localMod hL.2.1) gm out
    (fun d z hz => ⟨(coords.2.2.1 d z hz).1,(coords.2.2.1 d z hz).2.1⟩)
  intro d z hz m x' hx'
  exact mods.2.1 d _ (inp.1 d z hz) m x' ⟨ski hx'.1,hx'.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
