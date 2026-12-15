module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_mixed_leg_module_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology Matrix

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

private theorem vecEta (q : H3ModQ) : (![q 0,q 1] : H3ModQ) = q :=
  funext fun k => by fin_cases k <;> rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
/-- Shrink the original reading inside the open angular image. Use its very
same local inverse to define the target coordinates. Evaluate the generator
and both intertwining equations after transporting to these coordinates. -/
theorem S_9_12_mixed_leg_module_v1_v1 : T_9_12_mixed_leg_module_v1 := by
  intro ι κ δ α β _ _ O J I r c d rs rt Cs Ct W Z i a b u v w n R₁ R₂ cR cS UR US a₀ b₀ P Q
    V D G H A k p₀ Vo rz rt' phase straight e eInv χ q₀ St Rs zs hs z t ψ ψInv B C m
    read hO chart hu hSt hq hχ centre hImage hRs pzs phs pz pt mark std
    l θ Φ Ψ Source Target X₀ hx L₀ hl K₀ hk φ τ f g F KOp act
  have hit : (![u.1,u.2] : H3ModQ) ∈ χ '' St := ⟨q₀,hq,centre⟩
  have small := inter_mem (inter_mem hx (chart.1.mem_nhds hu)) (hImage.mem_nhds hit)
  obtain ⟨Y,N,M,T,X,L,K,R,h⟩ := read _ small L₀ hl K₀ hk
  -- Keep the witnesses and all original equalities together.
  have h₁ := h.2.2.2.2.2.2.2.2.2
  have ang := h₁.2.2.2.2.2.2.2.2.2
  have lift := ang.2.2.2.2.2.2.2.2.2
  have pairs := lift.2.2.2.2
  have win := pairs.2.2.2
  have ops := win.2.2.2.2.2.2.2.2.2
  have frames := ops.2.2.2.2.2.2.2.2.2
  obtain ⟨Fv,Tv,modData⟩ := frames.2.2.2.2.2
  refine ⟨Y,N,M,T,X,L,K,R,Fv,Tv,?_⟩
  intro Xi Xl Xt Rv Yt Yc toStd fromStd coordinates
  have hX : IsOpen X := ang.2.2.2.1
  have sub : X ⊆ X₀ ∩ Vo ∩ χ '' St := ang.2.2.2.2.2.2.1
  have hXV : X ⊆ Vo := fun _ h' => (sub h').1.2
  have hXR : X ⊆ Rs := fun _ h' => hRs (sub h').2
  have hY : IsOpen Yt := hχ.isOpen_inter_preimage hSt hX
  have hqy : q₀ ∈ Yt := ⟨hq,show χ q₀ ∈ X from centre.symm ▸ ang.1⟩
  have onto : χ '' Yt = X := by
    apply Subset.antisymm
    · rintro _ ⟨q,hq',rfl⟩
      exact hq'.2
    · intro x h'
      obtain ⟨q,sq,rfl⟩ := (sub h').2
      exact ⟨q,⟨sq,h'⟩,rfl⟩
  have localIso := modData.2.2.2.2.2
  have matched (X' U' : Set H3ModQ) (L' K' : Dom) (ox : IsOpen X') (sx : X' ⊆ X)
      (oy : IsOpen U') (sy : U' ⊆ St) (eq : χ '' U' = X')
      (ij : OpModOvPair O 0 l i (h1SymbolCone X') L')
      (ji : OpModOvPair O 0 i l L' (h1SymbolCone X'))
      (pair : OpCompModBiPair J I c.affHom a b L' K') :
      coordinates (h1SymbolCone X') K' (h1SymbolCone U') := by
    have actual := localIso _ L' K' ij ji pair
    have mapped : MapsTo χ U' X' := fun _ hy => eq ▸ mem_image_of_mem χ hy
    have fam := std X' U' ox (sx.trans hXR) oy sy
    have fw := fam.1 mapped zs hs pzs le_rfl phs le_rfl
    have bw := fam.2.1 (subset_of_eq eq.symm) z t pz le_rfl pt le_rfl
    have inv := fam.2.2 eq
    have old := oldChart hO chart ox (sx.trans hXV)
    exact coordinateLaws (F := F) (Rv := Rv) (e := e) (eInv := eInv) (B := B) (C := C)
      ⟨fun j p hp => (actual.2.2.1 j p hp).1,actual.1⟩
      ⟨fun j p hp => (actual.2.2.2 j p hp).1,actual.2.1⟩
      (fun j p hp => (actual.2.2.1 j p hp).2) (fun j p hp => (actual.2.2.2 j p hp).2)
      old.1 old.2.1 old.2.2.1 old.2.2.2 ⟨fw.2.2.2.1,fw.1⟩ ⟨bw.2.2.2.1,bw.1⟩ inv.1 inv.2
  have here := matched X Yt Xl Xt hX Subset.rfl hY inter_subset_left onto
    pairs.1 pairs.2.1 pairs.2.2.1
  have gen := (here.2.2.1 0 opModGen0 modData.1).2.2
  have axis : ((q₀ 0,q₀ 1),(1 : ℂ)) ∈ Yc :=
    ⟨by simpa only [vecEta] using hqy,one_ne_zero⟩
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,
    h₁.1,h₁.2.1,h₁.2.2.1,h₁.2.2.2.1,h₁.2.2.2.2.1,h₁.2.2.2.2.2.1,
    h₁.2.2.2.2.2.2.1,h₁.2.2.2.2.2.2.2.1,h₁.2.2.2.2.2.2.2.2.1,
    ang.1,ang.2.1,ang.2.2.1,hX,ang.2.2.2.2.1,ang.2.2.2.2.2.1,
    sub,ang.2.2.2.2.2.2.2.1,ang.2.2.2.2.2.2.2.2.1,
    lift.1,lift.2.1,lift.2.2.1,lift.2.2.2.1,pairs.1,pairs.2.1,pairs.2.2.1,
    win.1,win.2.1,win.2.2.1,win.2.2.2.1,win.2.2.2.2.1,win.2.2.2.2.2.1,
    win.2.2.2.2.2.2.1,win.2.2.2.2.2.2.2.1,win.2.2.2.2.2.2.2.2.1,
    ops.1,ops.2.1,ops.2.2.1,ops.2.2.2.1,ops.2.2.2.2.1,ops.2.2.2.2.2.1,
    ops.2.2.2.2.2.2.1,ops.2.2.2.2.2.2.2.1,ops.2.2.2.2.2.2.2.2.1,
    frames.1,frames.2.1,frames.2.2.1,frames.2.2.2.1,frames.2.2.2.2.1,
    modData,hY,hqy,onto,here,matched,gen,(gen 0 _ axis).trans mark,?_⟩
  intro j n' P' hp
  constructor
  · intro p hpi
    have ap := frames.1.filtered n' j P' p hp hpi
    have fa := (modData.2.2.2.1 _ _ ap).2.1
    have semi := ((modData.2.2.2.1 j p hpi).2.2.2.2.2.2.2 n' P' hp).2
    have target := analyticCongr fa semi
    have readAct := chain (reverseEq (here.1 (n' + j) _ _ fa target semi))
      (here.2.2.1 _ _ ap).2.1
    exact ⟨target,fun _ hsub d' x hx' => readAct d' x ⟨hsub hx'.1,hx'.2⟩⟩
  · intro p hpt
    have back := modData.2.2.2.2.1 j p hpt
    have ap := frames.1.filtered n' j P' (Rv p) hp back.1
    have eq := back.2.2 n' P' hp
    have ar := analyticCongr ap (reverseEq eq)
    have old := oldChart hO chart hX hXV
    have fw := (std X Yt hX hXR hY inter_subset_left).1 (fun _ hy => hy.2)
      zs hs pzs le_rfl phs le_rfl
    have bi := compose (f := e) (g := B) (Y := Xi) (Z := Yc) ⟨fw.2.2.2.1,fw.1⟩ old.1
    have readAct := bi.2 (n' + j) _ _ ar ap eq
    exact ⟨ar,fun _ hsub d' x hx' => readAct d' x ⟨hsub hx'.1,hx'.2⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
