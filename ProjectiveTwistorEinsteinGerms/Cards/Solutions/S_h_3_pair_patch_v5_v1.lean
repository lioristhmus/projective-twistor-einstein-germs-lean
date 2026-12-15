module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_pair_patch_v5
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric Filter
open scoped Matrix Topology

private def pairAngle (s t : P1P1Chart) (q : H3ModQ) : H3ModQ :=
  ![p1FactorCoord s.1 t.1 (q 0), p1FactorCoord s.2 t.2 (q 1)]

private def pairGuard (s t : P1P1Chart) (q : H3ModQ) : Prop :=
  (s.1 ≠ t.1 → q 0 ≠ 0) ∧ (s.2 ≠ t.2 → q 1 ≠ 0)

private lemma pairReturn (s t : P1P1Chart) (q : H3ModQ) :
    pairAngle t s (pairAngle s t q) = q := by
  have cancel (a b : Bool) (z : ℂ) : p1FactorCoord b a (p1FactorCoord a b z) = z := by
    by_cases h : a = b
    · simp [p1FactorCoord,h]
    · simp [p1FactorCoord,h,Ne.symm h]
  funext k
  fin_cases k
  · exact cancel s.1 t.1 (q 0)
  · exact cancel s.2 t.2 (q 1)

private lemma pairReverse {s t : P1P1Chart} {q : H3ModQ} (h : pairGuard s t q) :
    pairGuard t s (pairAngle s t q) := by
  have rev (a b : Bool) (z : ℂ) (hz : a ≠ b → z ≠ 0) (hne : b ≠ a) :
      p1FactorCoord a b z ≠ 0 := by
    simpa only [p1FactorCoord,hne.symm,↓reduceIte] using inv_ne_zero (hz hne.symm)
  exact ⟨rev _ _ _ h.1,rev _ _ _ h.2⟩

private lemma pairSame {s t : P1P1Chart} {q : H3ModQ} (h : pairGuard s t q) :
    P1P1Same s.1 s.2 (q 0,q 1) t.1 t.2 (pairAngle s t q 0,pairAngle s t q 1) := by
  have factor (a b : Bool) (z : ℂ) (hz : a ≠ b → z ≠ 0) :
      P1Same a z b (p1FactorCoord a b z) := by
    by_cases e : a = b
    · exact Or.inl ⟨e,by simp [p1FactorCoord,e]⟩
    · exact Or.inr ⟨e,hz e,by simp [p1FactorCoord,e]⟩
  exact ⟨factor _ _ _ h.1,factor _ _ _ h.2⟩

private lemma pairAnalytic {s t : P1P1Chart} {q : H3ModQ} (h : pairGuard s t q) :
    AnalyticAt ℂ (pairAngle s t) q := by
  have factor (a b : Bool) (k : Fin 2) (hk : a ≠ b → q k ≠ 0) :
      AnalyticAt ℂ (fun v : H3ModQ => p1FactorCoord a b (v k)) q := by
    have pr : AnalyticAt ℂ (fun v : H3ModQ => v k) q :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) k).analyticAt q
    by_cases e : a = b
    · simp only [p1FactorCoord,e,ite_true]
      exact pr
    · simp only [p1FactorCoord,e,↓reduceIte]
      exact pr.inv (hk e)
  apply analyticAt_pi_iff.mpr
  intro k
  fin_cases k
  · exact factor s.1 t.1 0 h.1
  · exact factor s.2 t.2 1 h.2

private lemma pairConeOpen {V : Set H3ModQ} (h : IsOpen V) : IsOpen (h1SymbolCone V) :=
  (h.preimage (continuous_pi fun j => by
    fin_cases j
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst)).inter (isOpen_ne.preimage continuous_snd)

private lemma pairCones {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    {i j : ι} {Vt Vs : Set H3ModQ} (ot : IsOpen Vt) (os : IsOpen Vs)
    (dt : h1SymbolCone Vt ⊆ opModDomOv O x i j)
    (ds : h1SymbolCone Vs ⊆ opModDomOv O x j i)
    (m : MapsTo (pairAngle (O.modPatch i) (O.modPatch j)) Vt Vs) :
    OpModOvPair O x i j (h1SymbolCone Vs) (h1SymbolCone Vt) :=
  ⟨pairConeOpen os,fun _ hp => ⟨hp.2,fun _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩,ds,
    pairConeOpen ot,fun _ hp => ⟨hp.2,fun _ hc => ⟨hp.1,mul_ne_zero hc hp.2⟩⟩,dt,
    fun _ hp => ⟨m hp.1,hp.2⟩⟩

/-- Shrink on the target and take the actual image on the source. The
nonvanishing guards survive inversion. Use the sky chart identity to read
both chart memberships at one representative before applying phase coverage
at each nonzero cone parameter. -/
theorem S_h_3_pair_patch_v5_v1 : T_h_3_pair_patch_v5 := by
  intro ι O x i j At As q₀ move atlas sky angular phase ht hs qt qs edge
  have guard (q : H3ModQ) (hq : q ∈ At) : pairGuard (O.modPatch i) (O.modPatch j) q :=
    ⟨(edge q hq).2.1,(edge q hq).2.2.1⟩
  have analytic : AnalyticOnNhd ℂ (move i j) At := fun q hq => pairAnalytic (guard q hq)
  have near : At ∩ move i j ⁻¹' As ∈ 𝓝 q₀ :=
    inter_mem (ht.mem_nhds qt) ((analytic q₀ qt).continuousAt (hs.mem_nhds qs))
  obtain ⟨r,hr,fit⟩ := Metric.mem_nhds_iff.mp near
  let Vt := ball q₀ r
  let Vs := move i j '' Vt
  have ot : IsOpen Vt := isOpen_ball
  have ct : IsPreconnected Vt := (convex_ball _ _).isPreconnected
  have mt : q₀ ∈ Vt := mem_ball_self hr
  have st : Vt ⊆ At := fun _ h => (fit h).1
  have ss : Vs ⊆ As := by
    rintro _ ⟨q,hq,rfl⟩
    exact (fit hq).2
  have fwd : MapsTo (move i j) Vt Vs := fun q hq => ⟨q,hq,rfl⟩
  have ret (a b : ι) (q : H3ModQ) : move b a (move a b q) = q :=
    pairReturn (O.modPatch a) (O.modPatch b) q
  have back : MapsTo (move j i) Vs Vt := by
    rintro _ ⟨q,hq,rfl⟩
    rw [ret]
    exact hq
  have gt (q : H3ModQ) (hq : q ∈ Vt) := guard q (st hq)
  have gs (q : H3ModQ) (hq : q ∈ Vs) : pairGuard (O.modPatch j) (O.modPatch i) q := by
    obtain ⟨p,hp,rfl⟩ := hq
    exact pairReverse (gt p hp)
  have an : AnalyticOnNhd ℂ (move i j) Vt := fun q hq => analytic q (st hq)
  have bn : AnalyticOnNhd ℂ (move j i) Vs := fun q hq => pairAnalytic (gs q hq)
  have os : IsOpen Vs := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    refine mem_of_superset ((bn q hq).continuousAt (ot.mem_nhds (back hq))) ?_
    exact fun p hp => ⟨move j i p,hp,ret j i p⟩
  have cs : IsPreconnected Vs := ct.image (move i j) (fun q hq =>
    (an q hq).continuousAt.continuousWithinAt)
  have dt (q : H3ModQ) (hq : q ∈ Vt) : ((q 0,q 1),(1 : ℂ)) ∈ O.modDom x i :=
    (edge q (st hq)).1
  have ds (q : H3ModQ) (hq : q ∈ Vs) : ((q 0,q 1),(1 : ℂ)) ∈ O.modDom x j := by
    obtain ⟨p,hp,rfl⟩ := hq
    exact (edge p (st hp)).2.2.2.2.2.2
  have dom {a b : ι} {V W : Set H3ModQ}
      (gv : ∀ q ∈ V, pairGuard (O.modPatch a) (O.modPatch b) q)
      (mv : MapsTo (move a b) V W)
      (dv : ∀ q ∈ V, ((q 0,q 1),(1 : ℂ)) ∈ O.modDom x a)
      (dw : ∀ q ∈ W, ((q 0,q 1),(1 : ℂ)) ∈ O.modDom x b) :
      h1SymbolCone V ⊆ opModDomOv O x a b := by
    intro p hp
    let q : H3ModQ := ![p.1.1,p.1.2]
    let s := O.modPatch a
    let t := O.modPatch b
    let u := O.Q x s.1 s.2 p.1
    let v := O.Q x t.1 t.2 (p1p1Coord s t p.1)
    have g := gv q hp.1
    have hu : AtlasInChart O.OY u a := ((angular a _ _).mp (dv q hp.1)).2
    have hv : AtlasInChart O.OY v b := ((angular b _ _).mp (dw (move a b q) (mv hp.1))).2
    have he : AtlasSame O.OY O.phiY u v := sky _ _ _ _ _ _ (pairSame g)
    have hb : AtlasInChart O.OY u b :=
      (atlas.2.2.2.2.2.2.1 u.1 v.1 b u.2 he.1 (by rw [he.2]; exact hv)).1
    exact ⟨(angular a _ _).mpr ⟨hp.2,hu⟩,g.1,g.2,hu,hb,phase a b u p.2 hp.2 hu hb,
      (angular b _ _).mpr ⟨hp.2,hv⟩⟩
  have td := dom gt fwd dt ds
  have sd := dom gs back ds dt
  exact ⟨Vt,Vs,ot,ct,mt,st,os,cs,fwd mt,ss,rfl,fwd,back,
    fun q _ => ret i j q,fun q _ => ret j i q,an,bn,
    pairCones ot os td sd fwd,pairCones os ot sd td back⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
