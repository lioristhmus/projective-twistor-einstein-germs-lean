module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_square_on_stars_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_target_angular_enlargement_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_angular_affine_germ_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mixed_phase_square_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_mixed_origin_units_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

private lemma h4c2_continuousOn_f1PhaseToContact_triplePhase :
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

variable {D ι κ : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]

private def nlSky (O : IndependentOperatorTuple ι) (i : ι) (q : H3ModQ) (x : MPt) :=
  O.Q x (O.modPatch i).1 (O.modPatch i).2 (q 0,q 1)

private def nlAxis (l : H4NativeLinkV6 D ι κ) (t : D) :=
  l.a.f (t,0) (h1ChosenStraighteningAxisV1 l.v 1)

private theorem nlProject (y : P9Pt) {t : ℂ} (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]



theorem S_h_4_native_square_on_stars_v6_v1
    (enlarge : T_h_4_target_angular_enlargement_v6)
    (control : T_h_4_angular_affine_germ_v6)
    (joint : T_h_4_mixed_phase_square_v6)
    (mixed : T_h_4_mixed_origin_units_v6)
    (tr : T_holo_atlas_same_trans)
    (sym : T_holo_atlas_same_symm) :
    T_h_4_native_square_on_stars_v6 := by
  intro k κ V E U C α β _ _ _ _ _ _ _ a Tin R Dg L Y sites H D ι _ _ _ π O f h p Ω back Λ Z S T hp hedge hal hπ he hnear₀ adm
  let good := fun (l : H4NativeLinkV6 D ι κ) (a : H3ModQ) =>
    let y := fun t =>
      let Q := O t
      let σ := Q.modPatch l.i
      atlasCoord Q.phiY (Q.Q 0 σ.1 σ.2 (a 0,a 1)) l.i
    let z := l.χ (p,0) a
    let s := (Z p).modPatch l.j
    let P := (Z p).Q (f (p,0)) s.1 s.2 (z 0,z 1)
    let w := atlasCoord (Z p).phiY P l.j
    let r := fun t => l.a.f (t,(0 : MPt)) (h1ChosenStraighteningAxisV1 a 1)
    H3ConicPairV5 l.Δ l.A l.B l.g l.s l.k l.back ∧
    p ∈ l.Δ ∧ r p ∈ l.A ∧ l.g p (r p) ∈ l.B ∧ ContinuousAt r p ∧
    (∃ u : ℂ, u ≠ 0 ∧ l.g p (r p) = f1ContactToPhase w u) ∧
    AtlasInChart (Z p).OY P l.j ∧ l.Φ p (y p) = w ∧
    ∀ᶠ t in 𝓝 p, AtlasInChart (O t).OY
      ((O t).Q 0 ((O t).modPatch l.i).1 ((O t).modPatch l.i).2 (a 0,a 1)) l.i ∧
      (∃ u : ℂ, u ≠ 0 ∧ r t = f1ContactToPhase (y t) u) ∧
      ∀ᶠ x in 𝓝 (y t),
        AtlasMapsTo (O t).OY (O t).phiY (Z t).OY (Z t).phiY (h t).Vsrc (h t).f
          (l.i,x) (l.j,l.Φ t x) ∧ l.c t x ≠ 0 ∧
        ∀ v, p81ContactForm (l.Φ t x) (fderiv ℂ (l.Φ t) x v) = l.c t x * p81ContactForm x v
  obtain ⟨W₀,wopen,wedges⟩ := enlarge H π p (f (p,0)) hπ
  let B := fun (l : H4NativeLinkV6 D ι κ) (c : α) =>
    {a : H3ModQ | a ∈ l.St ∧ good l a ∧ l.χ (p,0) a ∈ W₀ c}
  refine ⟨fun l c => interior (B l c),?_,?_⟩
  · rintro l c ⟨hl,_,hc,_⟩
    obtain ⟨ct,eq,ga⟩ := control O Z f h p l hl
      (hnear₀.mono fun _ u => ⟨u.1,u.2.1.1,u.2.2.1.1⟩)
    refine ⟨isOpen_interior,mem_interior_iff_mem_nhds.mpr ?_,
      fun q mq => (show q ∈ B l c from interior_subset mq).1⟩
    have wm := (wopen c).1.mem_nhds ((wopen c).2 _ hc)
    rw [← eq] at wm
    filter_upwards [ga,ct.eventually wm] with q hq wq
    exact ⟨hq.1,hq.2,wq⟩
  · rintro l₀ m₀ c d ⟨_,hi,_,li₀⟩ ⟨_,hj,_,mj₀⟩ v₁ hv₁ v₂ hv₂ σ τ hst
    have hc₀ : v₁ ∈ B l₀ c := interior_subset hv₁
    have hd₀ : v₂ ∈ B m₀ d := interior_subset hv₂
    let l := {l₀ with v := v₁, u := l₀.χ (p,0) v₁}
    let m := {m₀ with v := v₂, u := m₀.χ (p,0) v₂}
    let z := l.a.f (p,0) (h1ChosenStraighteningAxisV1 l.v 1)
    change l.j = _ at hi
    change m.j = _ at hj
    change P1P1Same σ.1 σ.2 (l.v 0,l.v 1) τ.1 τ.2 (m.v 0,m.v 1) at hst
    have hc : l.u ∈ W₀ c := hc₀.2.2
    have hd : m.u ∈ W₀ d := hd₀.2.2
    have hnear : ∀ᶠ q in 𝓝 p, IsCalibratedAffineComparison (S q) (T q) (h q) ∧
        IsSkyIncidence (S q).U (S q).O (S q).phi (S q).alpha (S q).c (S q).Q ∧
        IsSkyIncidence (T q).U (T q).O (T q).phi (T q).alpha (T q).c (T q).Q ∧
        h4IsDarbouxCalibratedAffine (S q) ∧ h4IsDarbouxCalibratedAffine (T q) ∧
        (O q).modPatch l.i = σ ∧ (O q).modPatch m.i = τ :=
      (hnear₀.and (li₀.and mj₀)).mono fun _ u =>
        ⟨u.1.1,u.1.2.1,u.1.2.2.1,u.1.2.2.2.1,u.1.2.2.2.2,u.2⟩
    have hli :
        let y := fun t => atlasCoord (O t).phiY (nlSky (O t) l.i l.v 0) l.i
        let w := atlasCoord (Z p).phiY (nlSky (Z p) l.j l.u (f (p,0))) l.j
        H3ConicPairV5 l.Δ l.A l.B l.g l.s l.k l.back ∧
        p ∈ l.Δ ∧ nlAxis l p ∈ l.A ∧ l.g p (nlAxis l p) ∈ l.B ∧
        ContinuousAt (nlAxis l) p ∧
        (∃ r : ℂ, r ≠ 0 ∧ l.g p (nlAxis l p) = f1ContactToPhase w r) ∧
        AtlasInChart (Z p).OY (nlSky (Z p) l.j l.u (f (p,0))) l.j ∧
        l.Φ p (y p) = w ∧
        ∀ᶠ t in 𝓝 p, AtlasInChart (O t).OY (nlSky (O t) l.i l.v 0) l.i ∧
          (∃ r : ℂ, r ≠ 0 ∧ nlAxis l t = f1ContactToPhase (y t) r) ∧
          ∀ᶠ x in 𝓝 (y t),
            AtlasMapsTo (O t).OY (O t).phiY (Z t).OY (Z t).phiY (h t).Vsrc (h t).f
              (l.i,x) (l.j,l.Φ t x) ∧ l.c t x ≠ 0 ∧
            ∀ v, p81ContactForm (l.Φ t x) (fderiv ℂ (l.Φ t) x v) = l.c t x * p81ContactForm x v := hc₀.2.1
    have hmj :
        let y := fun t => atlasCoord (O t).phiY (nlSky (O t) m.i m.v 0) m.i
        let w := atlasCoord (Z p).phiY (nlSky (Z p) m.j m.u (f (p,0))) m.j
        H3ConicPairV5 m.Δ m.A m.B m.g m.s m.k m.back ∧
        p ∈ m.Δ ∧ nlAxis m p ∈ m.A ∧ m.g p (nlAxis m p) ∈ m.B ∧
        ContinuousAt (nlAxis m) p ∧
        (∃ r : ℂ, r ≠ 0 ∧ m.g p (nlAxis m p) = f1ContactToPhase w r) ∧
        AtlasInChart (Z p).OY (nlSky (Z p) m.j m.u (f (p,0))) m.j ∧
        m.Φ p (y p) = w ∧
        ∀ᶠ t in 𝓝 p, AtlasInChart (O t).OY (nlSky (O t) m.i m.v 0) m.i ∧
          (∃ r : ℂ, r ≠ 0 ∧ nlAxis m t = f1ContactToPhase (y t) r) ∧
          ∀ᶠ x in 𝓝 (y t),
            AtlasMapsTo (O t).OY (O t).phiY (Z t).OY (Z t).phiY (h t).Vsrc (h t).f
              (m.i,x) (m.j,m.Φ t x) ∧ m.c t x ≠ 0 ∧
            ∀ v, p81ContactForm (m.Φ t x) (fderiv ℂ (m.Φ t) x v) = m.c t x * p81ContactForm x v := hd₀.2.1
    obtain ⟨pi,di,zi,bi,ci,⟨t,nt,et⟩,ai,gi,ei⟩ := hli
    obtain ⟨pj,dj,zj,bj,_,_,aj,gj,ej⟩ := hmj
    let x := fun (r : H4NativeLinkV6 D ι κ) b => nlSky (O b) r.i r.v 0
    let y := fun (r : H4NativeLinkV6 D ι κ) b => atlasCoord (O b).phiY (x r b) r.i
    let w := fun (r : H4NativeLinkV6 D ι κ) => nlSky (Z p) r.j r.u (f (p,0))
    let u := fun r => atlasCoord (Z p).phiY (w r) r.j
    let fo := fun b => f1ContactSymplect ((O b).phiY l.i m.i) ((O b).cY l.i m.i)
    let fz := fun b => f1ContactSymplect ((Z b).phiY l.j m.j) ((Z b).cY l.j m.j)
    have hh : ∀ᶠ b in 𝓝 p, AtlasInChart (O b).OY (x l b) m.i ∧
        AtlasSame (O b).OY (O b).phiY (l.i,y l b) (m.i,y m b) := by
      filter_upwards [ei,ej,hnear] with b vi vj hv
      obtain ⟨_,inc,_,_,_,bi,bj⟩ := hv
      have eq : AtlasSame (O b).OY (O b).phiY (x l b) (x m b) := by
        apply inc.2.2.2.self_of_nhds.1
        rw [bi,bj]
        exact hst
      have li : AtlasSame (O b).OY (O b).phiY (x l b) (l.i,y l b) := ⟨vi.1,rfl⟩
      have lj : AtlasSame (O b).OY (O b).phiY (x m b) (m.i,y m b) := ⟨vj.1,rfl⟩
      have r := tr inc.1 eq lj
      exact ⟨r.1,tr inc.1 (sym inc.1 li) r⟩
    have hi₀ := hnear.self_of_nhds.2.1
    have hj₀ := hnear.self_of_nhds.2.2.1
    have hs : AtlasSame (Z p).OY (Z p).phiY (w l) (w m) := by
      obtain ⟨r,hr,hV,hF⟩ := ei.self_of_nhds.2.2.self_of_nhds.1
      obtain ⟨s,hs,hW,hG⟩ := ej.self_of_nhds.2.2.self_of_nhds.1
      have e := hnear.self_of_nhds.1.2.2.2.2.2.1.1 r s hV hW
        (tr hi₀.1 (sym hi₀.1 hr) (tr hi₀.1 hh.self_of_nhds.2 hs))
      have r1 : AtlasSame (Z p).OY (Z p).phiY (w l) (l.j,l.Φ p (y l p)) := ⟨ai,gi.symm⟩
      have r2 : AtlasSame (Z p).OY (Z p).phiY (w m) (m.j,m.Φ p (y m p)) := ⟨aj,gj.symm⟩
      exact tr hj₀.1 r1 (tr hj₀.1 (sym hj₀.1 hF)
        (tr hj₀.1 e (tr hj₀.1 hG (sym hj₀.1 r2))))
    have st := he.1 _ _ _ _ _ _ hs
    change P1P1Same ((Z p).modPatch l.j).1 ((Z p).modPatch l.j).2 (l.u 0,l.u 1)
      ((Z p).modPatch m.j).1 ((Z p).modPatch m.j).2 (m.u 0,m.u 1) at st
    have tar := wedges c d l.u m.u hc hd (by rw [← hi,← hj]; exact st) t nt
    rw [← hi,← hj] at tar
    obtain ⟨Γ,Bz,Az,pt,mt,maz,_,atg,an⟩ := tar
    change l.g p z = f1ContactToPhase (u l) t at et
    have gaz : l.g p z ∈ Az := by rw [et]; exact maz
    have ha : AnalyticAt ℂ (fun r : D × F1PhasePt => fz r.1 r.2) (p,l.g p z) := by
      rw [et]; exact an
    obtain ⟨r,nr,er⟩ := ei.self_of_nhds.2.1
    obtain ⟨s,ns,es⟩ := ej.self_of_nhds.2.1
    change z = f1ContactToPhase (y l p) r at er
    have ho := hal _ hp
    obtain ⟨W,hn,_,hw⟩ := ho.2.2.2.2.2.2.2.2.1
    have mzo : z ∈ (O p).OOp l.i m.i := by
      rw [er]
      exact (hw 0 (mem_of_mem_nhds hn) _ _ _ r nr).2.1 _ _ ei.self_of_nhds.1 hh.self_of_nhds.1
    obtain ⟨Δ,Ao,Bo,bΔ,dΩ,ha₀,hb₀,area,po⟩ := hedge p hp l.i m.i z mzo
    have hf : (O p).phiY l.i m.i (f1PhaseToContact z) = y m p := by
      rw [er,nlProject _ nr]
      exact hh.self_of_nhds.2.2
    let scale := ((O p).cY l.i m.i (f1PhaseToContact z))⁻¹ * z.2 0
    have nz : scale ≠ 0 := by
      have mt := (ho.2.2.2.2.2.1 l.i m.i).2 mzo
      exact (ho.2.2.2.2.1 m.i).1 ((ho.1.2.1 m.i l.i).2.2 mt)
    have foEq : fo p z = ((nlAxis m p).1,(scale / s) • (nlAxis m p).2) := by
      rw [es]
      dsimp only [fo,f1ContactSymplect]
      rw [hf]
      change f1ContactToPhase (y m p) scale = ((f1ContactToPhase (y m p) s).1,
        (scale / s) • (f1ContactToPhase (y m p) s).2)
      refine Prod.ext rfl ?_
      funext i
      fin_cases i <;> simp [f1ContactToPhase, ← mul_assoc,div_mul_cancel₀ _ ns]
    have a' : fo p z ∈ m.A := by
      rw [foEq]; exact pj.cone _ zj _ (div_ne_zero nz ns)
    have b' : m.g p (fo p z) ∈ m.B := by
      rw [foEq,pj.scales _ dj _ zj _ (div_ne_zero nz ns)]
      exact pj.cone' _ bj _ (div_ne_zero nz ns)
    have ag := pi.analytic (p,z) ⟨di,zi⟩
    have ao := po.analytic (p,z) ⟨bΔ,ha₀⟩
    have aj' := pj.analytic (p,fo p z) ⟨dj,a'⟩
    have phase := joint S T l.i m.i l.j m.j h l.Φ m.Φ l.c m.c p (nlAxis l) ci
      (ha.comp (g := fun r : D × F1PhasePt => fz r.1 r.2) (f := fun r : D × F1PhasePt => (r.1,l.g r.1 r.2)) (analyticAt_fst.prod ag))
      (aj'.comp (g := fun r : D × F1PhasePt => m.g r.1 r.2) (f := fun r : D × F1PhasePt => (r.1,fo r.1 r.2)) (analyticAt_fst.prod ao))
      (by
        filter_upwards [ei,ej,hnear,hh] with b li lj hn hb
        obtain ⟨r,nr,er⟩ := li.2.1
        have hz : f1PhaseToContact (nlAxis l b) = y l b :=
          (congrArg f1PhaseToContact er).trans (nlProject _ nr)
        have hg : (O b).phiY l.i m.i (y l b) = y m b := hb.2.2
        refine ⟨?_,?_,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2.1,?_,?_⟩
        · rw [er]; exact nr
        · rw [hz]; exact hb.2.1
        · rw [hz]; exact li.2.2
        · change ∀ᶠ x in 𝓝 ((O b).phiY l.i m.i (f1PhaseToContact (nlAxis l b))), _
          rw [hz,hg]
          exact lj.2.2.mono fun _ u => ⟨u.1,u.2.2⟩)
    obtain ⟨L',A,M,N,W',P,pL,li,lj,lo,lz,xa,as',ms,ns',ss,rest⟩ :=
      mixed pi pj po pt p di dj bΔ mt z zi ha₀ bi gaz a' hb₀ b' phase
    refine ⟨L',A,M,N,W',P,pL,xa,fun q hq => ⟨li hq,lj hq⟩,as'.trans inter_subset_left,
      ms.trans inter_subset_left,ns'.trans inter_subset_left,ss.trans inter_subset_left,?_,rest⟩
    intro b mb
    have sub := area b (lo mb)
    exact ⟨(as'.trans inter_subset_right).trans sub.1,(ms.trans inter_subset_right).trans (atg b (lz mb)).1,
      ((ns'.trans inter_subset_right).trans sub.2).trans ((hal b (dΩ (lo mb))).1.2.1 _ _).2.2,
      (ss.trans inter_subset_right).trans (atg b (lz mb)).2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
