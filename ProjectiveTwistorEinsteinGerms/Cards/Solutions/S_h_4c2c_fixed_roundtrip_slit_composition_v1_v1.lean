module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_slit_composition_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private theorem transported_slice_values
    {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {keep : MPt → ι → H3ModQ → Prop} {x : MPt} (hx : x = 0)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) keep) :
    let M : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) keep := hx.symm ▸ N
    (∀ a, M.index a = N.index a) ∧ (∀ a, M.V a = N.V a) ∧
    (∀ a, x ∈ M.X a ↔ 0 ∈ N.X a) ∧ M.flat x = N.flat 0 := by
  subst x
  exact ⟨fun _ => rfl,fun _ => rfl,fun _ => Iff.rfl,rfl⟩

/-- A transported root read agrees with the old one at the same angular
label and occurrence of the compatible physical chart. -/
private theorem transported_same_root_slit_read
    {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {keep : MPt → ι → H3ModQ → Prop} {x : MPt} (hx : x = 0)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) keep)
    {a b : α} (hab : a = b) {i j : ι} (hij : i = j)
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (I : F1ConeCoverIdx) (z : F1QuadricPt) (hp : h1RootOpMarkV1 I z ∈ W)
    (v : H1SymbolSection W)
    (hb : 0 ∈ N.X b) (hj : N.index b = j)
    (hq : h1RootOpMarkV1 I z ∈ h1SymbolCone (N.V b))
    (L : OpModDomLiftsInto O 0 j U W) :
    let M : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) keep := hx.symm ▸ N
    ∀ (ha : x ∈ M.X a) (hi : M.index a = i)
      (hq' : h1RootOpMarkV1 I z ∈ h1SymbolCone (M.V a))
      (L' : OpModDomLiftsInto O x i U W),
    h1GermSlitReadV1 (h4SingleRootSliceLineV1 M ha hi) x (Set.mem_singleton _) (M.flat x) I z hq'
      (Quot.mk _ ⟨U,W,L',hp,v⟩) =
    h1GermSlitReadV1 (h4SingleRootSliceLineV1 N hb hj) 0 (Set.mem_singleton _) (N.flat 0) I z hq
      (Quot.mk _ ⟨U,W,L,hp,v⟩) := by
  subst x
  subst a
  subst i
  intro M ha hi hq' L'
  rfl

/-- The exact roundtrip comparison in each retained root line follows by
applying the two actual slit relations to the same intermediate section. -/
private theorem cancel_roundtrip_root_multipliers
    {r_s r_t f b source middle target : ℂ}
    (ht : r_t ≠ 0) (hb : b * f = 1)
    (hForward : middle * r_s = f * source * r_t)
    (hBackward : target * r_t = b * middle * r_s) :
    target = source := by
  have hR : target * r_t = source * r_t := by
    calc
      _ = b * (middle * r_s) := hBackward.trans (mul_assoc _ _ _)
      _ = source * r_t := by rw [hForward, ← mul_assoc, ← mul_assoc, hb,one_mul]
  exact mul_right_cancel₀ ht hR

/-- Reversing the same real affine edge interchanges the same two
cone and sky frames. Its full normalized root factor cancels the first. -/
private theorem reciprocal_physical_root_factors
    {c d s t a b : ℂ} (hc : c ≠ 0) (hdc : d * c = 1)
    (hs : s ≠ 0) (ht : t ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((s / t) * (d⁻¹ * a / b)) * ((t / s) * (c⁻¹ * b / a)) = 1 := by
  have hd : d = c⁻¹ := by
    calc
      _ = (d * c) * c⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hc,mul_one]
      _ = _ := by rw [hdc,one_mul]
  rw [hd, inv_inv]
  field_simp

/-- Equality of analytic representatives on the very same compatible pair
can be applied inside the original chosen slit readout. -/
private theorem same_window_root_germ_eq
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt} {i : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)} {p : (ℂ × ℂ) × ℂ}
    (L : OpModDomLiftsInto O x i U W) (hp : p ∈ W)
    (v w : H1SymbolSection W) (h : opModEqOn W v.val w.val) :
    (Quot.mk _ ⟨U,W,L,hp,v⟩ : H1RootGermV1 O x i p) = Quot.mk _ ⟨U,W,L,hp,w⟩ :=
  Quot.sound ⟨U,W,L,hp,Subset.rfl,Subset.rfl,Subset.rfl,Subset.rfl,w,w,h,fun _ _ _ => rfl,rfl⟩

/-- In the same paired window, replace the local mark formula's explicit
normalized operator by the already glued module table. -/
private theorem read_realized_slit_table
    {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    {rs : MPt → ι → H3ModQ → Prop} {rt : MPt → κ → H3ModQ → Prop}
    {Cs : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) rs}
    {Ct : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) rt}
    (R : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) Cs Ct)
    (hMark : h4SliceWindowSlitMarkComparisonV1 R)
    {q : H3ModQ} (hq : q ∈ R.window)
    {Vs Vt : Set H3ModQ}
    (hSopen : IsOpen Vs) (hS : Vs ⊆ R.P.source ∩ Cs.V R.s)
    (hTopen : IsOpen Vt) (hT : Vt ⊆ R.P.target ∩ Ct.V R.t)
    (hMaps : Set.MapsTo R.P.angle Vt Vs)
    {Us Ut : Set F1PhasePt}
    (Ls : OpModDomLiftsInto O1 0 R.P.i Us (h1SymbolCone Vs))
    (Lt : OpModDomLiftsInto O2 (h.base 0) R.P.j Ut (h1SymbolCone Vt))
    (Is It : F1ConeCoverIdx) (zs zt : F1QuadricPt)
    (hZs : zs ∈ f1SkyConeSlitDom Is) (hZt : zt ∈ f1SkyConeSlitDom It)
    (hPs : (h1RootOpMarkV1 Is zs).1 = (R.P.angle q 0,R.P.angle q 1))
    (hPt : (h1RootOpMarkV1 It zt).1 = (q 0,q 1))
    (hs : h1RootOpMarkV1 Is zs ∈ h1SymbolCone Vs)
    (ht : h1RootOpMarkV1 It zt ∈ h1SymbolCone Vt)
    (v : H1SymbolSection (h1SymbolCone Vs))
    (hLocal : opModIsAnalytic 0 (h1SymbolCone Vt) (R.P.forward v.val))
    (w : H1SymbolSection (h1SymbolCone Vt))
    (hEq : opModEqOn (h1SymbolCone Vt) w.val
      (opModSmul ((O2.coneFrame (h.base 0) / O1.coneFrame 0) / R.eta R.center) (R.P.forward v.val))) :
    let hs' : h1RootOpMarkV1 Is zs ∈ h1SymbolCone (Cs.V R.s) := ⟨(hS hs.1).2,hs.2⟩
    let ht' : h1RootOpMarkV1 It zt ∈ h1SymbolCone (Ct.V R.t) := ⟨(hT ht.1).2,ht.2⟩
    let source := h1GermSlitReadV1 (h4SingleRootSliceLineV1 Cs R.source_base R.source_index)
      0 (Set.mem_singleton _) (Cs.flat 0) Is zs hs' (Quot.mk _ ⟨Us,_,Ls,hs,v⟩)
    let target := h1GermSlitReadV1 (h4SingleRootSliceLineV1 Ct R.target_base R.target_index)
      (h.base 0) (Set.mem_singleton _) (Ct.flat (h.base 0)) It zt ht' (Quot.mk _ ⟨Ut,_,Lt,ht,w⟩)
    let νs := h1ProjectiveFlatReadV1 (Cs.flat 0) Is zs
    let νt := h1ProjectiveFlatReadV1 (Ct.flat (h.base 0)) It zt
    target * νs = ((O2.coneFrame (h.base 0) / O1.coneFrame 0) * R.contactFactor q) * source * νt := by
  intro hs' ht' source target νs νt
  obtain ⟨hf,hMark',_⟩ := hMark q hq Vs Vt hSopen hS hTopen hT hMaps Us Ut Ls Lt
    Is It zs zt hZs hZt hPs hPt hs ht v hLocal
  have he := same_window_root_germ_eq Lt ht w ⟨_,hf⟩ hEq
  have hRead := congrArg
    (h1GermSlitReadV1 (h4SingleRootSliceLineV1 Ct R.target_base R.target_index)
      (h.base 0) (Set.mem_singleton _) (Ct.flat (h.base 0)) It zt ht') he
  change target = _ at hRead
  rw [hRead]
  exact hMark'

/-- At scale one each prescribed angular chart has its own retained slit
representative. The two opposite comparisons use these same representatives. -/
private theorem slit_mark_at_scale_one
    (σ : P1P1Chart) (q : ℂ × ℂ) :
    let I : F1ConeCoverIdx := (σ,false)
    let z := f1SkyConeChartInv σ (q.1,q.2,1)
    z ∈ f1SkyConeSlitDom I ∧ h1RootOpMarkV1 I z = (q,1) := by
  intro I z
  have hSlot : f1SkyConeSlot σ z = 1 := by
    rcases σ with ⟨_ | _, _ | _⟩ <;> rfl
  have hNonzero : z ≠ 0 := by
    intro h0
    have he : f1SkyConeSlot σ 0 = 0 := by rcases σ with ⟨_ | _, _ | _⟩ <;> rfl
    rw [h0, he] at hSlot
    exact zero_ne_one hSlot
  have hQuadric : z.1 * z.2.2.2 = z.2.1 * z.2.2.1 := by
    rcases σ with ⟨_ | _, _ | _⟩ <;> simp [z,f1SkyConeChartInv] <;> ring
  refine ⟨⟨⟨hNonzero,hQuadric⟩,?_⟩,?_⟩
  · change f1SkyConeSlot σ z ∈ f1SlitPlane false
    rw [hSlot]
    norm_num [f1SlitPlane]
  · rcases σ with ⟨_ | _, _ | _⟩ <;>
      simp [I,z,f1SkyConeChartCoord,f1SkyConeChartInv,h1RootOpMarkV1,h1FrameConePointV1]

private theorem transport_compatible_module_lift
    {ι : Type} {O : IndependentOperatorTuple ι} {x y : MPt} {i j : ι}
    {U : Set F1PhasePt} {W : Set ((ℂ × ℂ) × ℂ)}
    (hxy : x = y) (hij : i = j) (h : OpModDomLiftsInto O y j U W) :
    OpModDomLiftsInto O x i U W := by
  subst x
  subst i
  exact h

/-- Multiply the two slit formulas after matching the source, intermediate,
and returned representatives by the retained root labels. -/
private theorem actual_roundtrip_slit_gain
    {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
    {k : ι → κ → F1ZSym → F1ZSym} {l : κ → ι → F1ZSym → F1ZSym}
    {keep1 : MPt → ι → H3ModQ → Prop} {keep2 : MPt → κ → H3ModQ → Prop}
    (h0 : h.base 0 = 0) (g0 : g.base 0 = 0)
    (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) keep1)
    (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => (0 : MPt)) keep2)
    (P : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) N1 (h0.symm ▸ N2))
    (Q : H4RootedPhysicalSliceWindowV1 (h := g) (k := l) N2 (g0.symm ▸ N1))
    (hi : Q.P.i = P.P.j) (hj : Q.P.j = P.P.i) (hsame : Q.s = P.t) (htame : Q.t = P.s)
    (hMarkP : h4SliceWindowSlitMarkComparisonV1 P)
    (hMarkQ : h4SliceWindowSlitMarkComparisonV1 Q)
    {y : H3ModQ} (hy : y ∈ P.window) (hu : P.P.angle y ∈ Q.window)
    (hr : Q.P.angle (P.P.angle y) = y)
    {Vs Vt : Set H3ModQ}
    (hSo : IsOpen Vs) (hTo : IsOpen Vt)
    (hVs : Vs ⊆ P.P.source ∩ N1.V P.s) (hVt : Vt ⊆ P.P.target ∩
      (show H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) keep2
        from h0.symm ▸ N2).V P.t)
    (hVtR : Vt ⊆ Q.P.source ∩ N2.V Q.s) (hVsR : Vs ⊆ Q.P.target ∩
      (show H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => g.base 0) keep1
        from g0.symm ▸ N1).V Q.t)
    (hMapP : Set.MapsTo P.P.angle Vt Vs) (hMapQ : Set.MapsTo Q.P.angle Vs Vt)
    (hyT : y ∈ Vt)
    {Us Ut : Set F1PhasePt}
    (Ls : OpModDomLiftsInto O1 0 P.P.i Us (h1SymbolCone Vs))
    (Lt : OpModDomLiftsInto O2 0 P.P.j Ut (h1SymbolCone Vt))
    (hFlat2 : f1IsConeLocalSystemIso (O2.coneLocSys 0) f1TrivialConeLocalSystem (N2.flat 0))
    (hFactor : ((O1.coneFrame (g.base 0)/O2.coneFrame 0) * Q.contactFactor (P.P.angle y)) *
      ((O2.coneFrame (h.base 0)/O1.coneFrame 0) * P.contactFactor y) = 1)
    (v : H1SymbolSection (h1SymbolCone Vs))
    (w : H1SymbolSection (h1SymbolCone Vt))
    (u : H1SymbolSection (h1SymbolCone Vs))
    (hPAnalytic : opModIsAnalytic 0 (h1SymbolCone Vt) (P.P.forward v.val))
    (hQAnalytic : opModIsAnalytic 0 (h1SymbolCone Vs) (Q.P.forward w.val))
    (hPEq : opModEqOn (h1SymbolCone Vt) w.val
      (opModSmul ((O2.coneFrame (h.base 0) / O1.coneFrame 0) / P.eta P.center) (P.P.forward v.val)))
    (hQEq : opModEqOn (h1SymbolCone Vs) u.val
      (opModSmul ((O1.coneFrame (g.base 0) / O2.coneFrame 0) / Q.eta Q.center) (Q.P.forward w.val))) :
    let qs : ℂ × ℂ := (P.P.angle y 0,P.P.angle y 1)
    let Is : F1ConeCoverIdx := (O1.modPatch P.P.i,false)
    let zs := f1SkyConeChartInv Is.1 (qs.1,qs.2,1)
    ∀ (hp : h1RootOpMarkV1 Is zs ∈ h1SymbolCone Vs)
      (ha : h1RootOpMarkV1 Is zs ∈ h1SymbolCone (N1.V P.s)),
      let Read := h1GermSlitReadV1 (h4SingleRootSliceLineV1 N1 P.source_base P.source_index)
        0 (Set.mem_singleton _) (N1.flat 0) Is zs ha
      Read (Quot.mk _ ⟨Us,_,Ls,hp,u⟩) = Read (Quot.mk _ ⟨Us,_,Ls,hp,v⟩) := by
  intro qs Is zs hp ha Read
  let qt : ℂ × ℂ := (y 0,y 1)
  let It : F1ConeCoverIdx := (O2.modPatch P.P.j,false)
  let zt := f1SkyConeChartInv It.1 (qt.1,qt.2,1)
  have hzS := (slit_mark_at_scale_one Is.1 qs).1
  have hzT := (slit_mark_at_scale_one It.1 qt).1
  have hPS := (slit_mark_at_scale_one Is.1 qs).2
  have hPT := (slit_mark_at_scale_one It.1 qt).2
  have hat : h1RootOpMarkV1 It zt ∈ h1SymbolCone Vt := by
    change h1RootOpMarkV1 (It.1,false) (f1SkyConeChartInv It.1 (qt.1,qt.2,1)) ∈ h1SymbolCone Vt
    rw [hPT]
    refine ⟨?_,one_ne_zero⟩
    have hY : (![y 0,y 1] : H3ModQ) = y := by funext j; fin_cases j <;> rfl
    exact hY.symm ▸ hyT
  have LtP := transport_compatible_module_lift h0 rfl Lt
  have LtQ := transport_compatible_module_lift rfl hi Lt
  have LsQ := transport_compatible_module_lift g0 hj Ls
  have hP := read_realized_slit_table P hMarkP hy hSo hVs hTo hVt hMapP Ls LtP Is It zs zt hzS hzT
    (congrArg Prod.fst hPS) (congrArg Prod.fst hPT) hp hat v hPAnalytic w hPEq
  have hRevMark : (h1RootOpMarkV1 It zt).1 = (Q.P.angle (P.P.angle y) 0,Q.P.angle (P.P.angle y) 1) := by
    rw [hr]
    exact congrArg Prod.fst hPT
  have hQ := read_realized_slit_table Q hMarkQ hu hTo hVtR hSo hVsR hMapQ LtQ LsQ It Is zt zs hzT hzS
    hRevMark (congrArg Prod.fst hPS) hat hp w hQAnalytic u hQEq
  let M2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) keep2 :=
    h0.symm ▸ N2
  let M1 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => g.base 0) keep1 :=
    g0.symm ▸ N1
  obtain ⟨hM2i,hM2v,hM2x,hM2flat⟩ := transported_slice_values h0 N2
  obtain ⟨_,_,_,hM1flat⟩ := transported_slice_values g0 N1
  let hBaseT : 0 ∈ N2.X P.t := (hM2x P.t).mp P.target_base
  let hIdxT : N2.index P.t = P.P.j := (hM2i P.t).symm.trans P.target_index
  let hAtM2 : h1RootOpMarkV1 It zt ∈ h1SymbolCone (M2.V P.t) :=
    ⟨(hVt hat.1).2,hat.2⟩
  let hAtN2 : h1RootOpMarkV1 It zt ∈ h1SymbolCone (N2.V P.t) := by
    have he : M2.V P.t = N2.V P.t := hM2v P.t
    rw [← he]
    exact hAtM2
  have hFwd := transported_same_root_slit_read h0 N2 rfl rfl It zt hat w hBaseT hIdxT hAtN2 Lt
    P.target_base P.target_index hAtM2 LtP
  have hMid := transported_same_root_slit_read (rfl : (0 : MPt) = 0) N2 hsame hi It zt hat w
    hBaseT hIdxT hAtN2 Lt Q.source_base Q.source_index ⟨(hVtR hat.1).2,hat.2⟩ LtQ
  have hRet := transported_same_root_slit_read g0 N1 htame hj Is zs hp u
    P.source_base P.source_index ha Ls Q.target_base Q.target_index ⟨(hVsR hp.1).2,hp.2⟩ LsQ
  dsimp only at hP hQ hFwd hMid hRet hM2flat hM1flat
  rw [hFwd,hM2flat] at hP
  rw [hMid,hRet,hM1flat] at hQ
  have hRef : f1CalibratedConePt ∈ f1SkyConeSlitDom ((false,false),false) := by
    norm_num [f1SkyConeSlitDom, f1SkyConeSet, f1CalibratedConePt, f1SkyConeSlot, f1SlitPlane]
  have hnT : h1ProjectiveFlatReadV1 (N2.flat 0) It zt ≠ 0 :=
    div_ne_zero (hFlat2.2.1 It zt hzT) (hFlat2.2.1 _ _ hRef)
  exact cancel_roundtrip_root_multipliers hnT hFactor hP hQ

private theorem physical_forward_analytic
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    (P : H4FinitePhysicalParentV1 O1 O2 h k)
    {Vs Vt : Set H3ModQ} (hSo : IsOpen Vs) (hSs : Vs ⊆ P.source)
    (hTo : IsOpen Vt) (hTs : Vt ⊆ P.target) (hMap : Set.MapsTo P.angle Vt Vs)
    {v : OpModSec} {d : ℤ} (hv : opModIsAnalytic d (h1SymbolCone Vs) v) :
    opModIsAnalytic d (h1SymbolCone Vt) (P.forward v) := by
  have ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hFP,_,_,_,_,_⟩ := P.spec
  exact (hFP Vs Vt hSo hSs hTo hTs hMap).2.2.2.1 d v hv

private theorem sky_frame_ne_of_module
    {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (h : OpIsLocallyStandardModuleAtV2 O x) {i : ι} {p : (ℂ × ℂ) × ℂ}
    (hp : p ∈ O.modDom x i) : O.skyFrame x i p.1 ≠ 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hFrame,_⟩ := h
  exact (hFrame i p hp).2

theorem S_h_4c2c_fixed_roundtrip_slit_composition_v1_v1 :
    T_h_4c2c_fixed_roundtrip_slit_composition_v1 := by
  intro ι κ α β _ _ O1 O2 h g k l T T' keep1 keep2 h0 g0 N1 N2 N2t N1t hTo hFrom
    hStdS hStdT P Q hi hj hs ht Vs Vt hSo hVo hVs hVt hMapP hInvP hMapQ hInvQ
    Us Ut Ls Lt y hy u xs xt hRev hn hProd FTo FFrom Is zs hp ha v w
  obtain ⟨_,_,_,_,_,hRatio,_,hMarkP,_,_,hRealP,_,_⟩ :=
    Classical.choose_spec (Classical.choose_spec hTo)
  obtain ⟨_,_,_,hFlat2,_,_,_,hMarkQ,_,_,hRealQ,_,_⟩ :=
    Classical.choose_spec (Classical.choose_spec hFrom)
  have hS : Vs ⊆ P.P.source := fun _ hz => (hVs hz).1
  have hT : Vt ⊆ Q.P.source := fun _ hz => (hVt hz).2
  have hWP : Vt ⊆ P.window := fun _ hz => (hVt hz).1
  have hWQ : Vs ⊆ Q.window := fun _ hz => (hVs hz).2
  have hAT : Vt ⊆ P.P.target ∩ N2t.V P.t := fun _ hz =>
    ⟨P.in_parent (hWP hz),P.in_target (hWP hz)⟩
  have hAS : Vs ⊆ P.P.source ∩ N1.V P.s := fun x hx => by
    have he := (P.P.spec.2.2.2.2.2.2.2.2.1 x (hS hx)).2
    exact ⟨hS hx,he ▸ P.in_source (hWP (hInvP hx))⟩
  have hAQR : Vs ⊆ Q.P.target ∩ N1t.V Q.t := fun _ hz =>
    ⟨Q.in_parent (hWQ hz),Q.in_target (hWQ hz)⟩
  have hAQF : Vt ⊆ Q.P.source ∩ N2.V Q.s := fun z hz => by
    have he := (Q.P.spec.2.2.2.2.2.2.2.2.1 z (hT hz)).2
    exact ⟨hT hz,he ▸ Q.in_source (hWQ (hInvQ hz))⟩
  let vMid := FTo P.P.i P.P.j v.val
  obtain ⟨hEqP,hAnMid,_⟩ := (hRealP P Vs Vt hSo hS hVo hWP hMapP hInvP).1 0 v.val v.property
  obtain ⟨hEqQ,hAnFin,_⟩ := (hRealQ Q Vt Vs hVo hT hSo hWQ hMapQ hInvQ).1 0 vMid hAnMid
  have hConeS : O1.coneFrame 0 ≠ 0 := by
    intro he
    apply hRatio
    rw [he,div_zero]
  have hConeT : O2.coneFrame 0 ≠ 0 := by
    intro he
    apply hRatio
    rw [h0,he,zero_div]
  have hSkyS := sky_frame_ne_of_module hStdS (Ls.2.2.2.2.2.1 hp)
  have hPS : h1RootOpMarkV1 Is zs = ((u 0,u 1),(1 : ℂ)) :=
    (slit_mark_at_scale_one Is.1 (u 0,u 1)).2
  have hSkS : O1.skyFrame 0 P.P.i (u 0,u 1) ≠ 0 := by
    rw [hPS] at hSkyS
    exact hSkyS
  have hat : ((y 0,y 1),(1 : ℂ)) ∈ h1SymbolCone Vt := by
    have he : (![y 0,y 1] : H3ModQ) = y := by funext j; fin_cases j <;> rfl
    exact ⟨he.symm ▸ hy,one_ne_zero⟩
  have hSkT := sky_frame_ne_of_module hStdT (Lt.2.2.2.2.2.1 hat)
  have hFactor : ((O1.coneFrame (g.base 0)/O2.coneFrame 0) * Q.contactFactor u) *
      ((O2.coneFrame (h.base 0)/O1.coneFrame 0) * P.contactFactor y) = 1 := by
    simpa only [H4RootedPhysicalSliceWindowV1.contactFactor,h0,g0,hRev,hi,hj] using
      reciprocal_physical_root_factors hn (show g.unit P.P.j P.P.i xt * h.unit P.P.i P.P.j xs = 1 from
        by simpa only [hi,hj] using hProd) hConeS hConeT hSkS hSkT
  refine ⟨hAnFin,?_⟩
  exact actual_roundtrip_slit_gain h0 g0 N1 N2 P Q hi hj hs ht (hMarkP P) (hMarkQ Q)
    (hWP hy) (hWQ (hMapP hy)) hRev hSo hVo hAS hAT hAQF hAQR hMapP hMapQ hy Ls Lt hFlat2 hFactor
    v ⟨vMid,hAnMid⟩ ⟨w,hAnFin⟩
    (physical_forward_analytic P.P hSo hS hVo (fun _ hz => P.in_parent (hWP hz)) hMapP v.property)
    (physical_forward_analytic Q.P hVo hT hSo (fun _ hz => Q.in_parent (hWQ hz)) hMapQ hAnMid)
    hEqP hEqQ hp ha

end ProjectiveTwistorEinsteinGerms.Cards

end
