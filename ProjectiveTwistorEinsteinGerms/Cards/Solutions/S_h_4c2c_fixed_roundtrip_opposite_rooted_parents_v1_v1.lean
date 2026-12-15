module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_opposite_rooted_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_opposite_module_parents_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

/-- The reindexing in the marked-point slice transports the specified
root chart without changing its index, angular open set, or flat frame. -/
private theorem transported_slice_values
    {ι α : Type} [Fintype α] {O : IndependentOperatorTuple ι}
    {keep : MPt → ι → H3ModQ → Prop} {x : MPt} (hx : x = 0)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => (0 : MPt)) keep) :
    let M : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O) (fun _ => x) keep := hx.symm ▸ N
    (∀ a, M.index a = N.index a) ∧ (∀ a, M.V a = N.V a) ∧
    (∀ a, x ∈ M.X a ↔ 0 ∈ N.X a) ∧ M.flat x = N.flat 0 := by
  subst x
  exact ⟨fun _ => rfl,fun _ => rfl,fun _ => Iff.rfl,rfl⟩

private theorem opposite_retains_selected_root
    {ι κ α β : Type} [Fintype α] [Fintype β]
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
    {k : ι → κ → F1ZSym → F1ZSym} {l : κ → ι → F1ZSym → F1ZSym}
    {keep1 : MPt → ι → H3ModQ → Prop} {keep2 : MPt → κ → H3ModQ → Prop}
    (h0 : h.base 0 = 0) (g0 : g.base 0 = 0)
    (N1 : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => (0 : MPt)) keep1)
    (N2 : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => (0 : MPt)) keep2)
    (P : H4RootedPhysicalSliceWindowV1 (h := h) (k := k) N1 (h0.symm ▸ N2))
    (Q : H4FinitePhysicalParentV1 O2 O1 g l)
    (hi : Q.i = P.P.j) (hj : Q.j = P.P.i)
    {y : H3ModQ} (hy : y ∈ P.window)
    (hu : P.P.angle y ∈ Q.target) (hAngle : Q.angle (P.P.angle y) = y) :
    ∃ R : H4RootedPhysicalSliceWindowV1 (h := g) (k := l) N2 (g0.symm ▸ N1),
      R.P = Q ∧ R.s = P.t ∧ R.t = P.s ∧ R.center = P.P.angle y := by
  let Cto : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ => O2) (fun _ => h.base 0) keep2 := h0.symm ▸ N2
  let Cfrom : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ => O1) (fun _ => g.base 0) keep1 := g0.symm ▸ N1
  obtain ⟨hToIndex,hToV,hToX,_⟩ := transported_slice_values h0 N2
  obtain ⟨hFromIndex,hFromV,hFromX,_⟩ := transported_slice_values g0 N1
  have ha : P.P.angle y ∈ Cfrom.V P.s := by
    rw [hFromV P.s]
    exact P.in_source hy
  have hb : y ∈ N2.V P.t := by
    rw [← hToV P.t]
    exact P.in_target hy
  let G := (Q.target ∩ Cfrom.V P.s) ∩ Q.angle ⁻¹' (N2.V P.t)
  have hQcont : ContinuousOn Q.angle Q.target := Q.spec.2.2.2.2.2.1.continuousOn
  have hGo : IsOpen G :=
    (hQcont.mono Set.inter_subset_left).isOpen_inter_preimage (Metric.isOpen_ball.inter (Cfrom.open_angle P.s))
      (N2.open_angle P.t)
  have hg : P.P.angle y ∈ G := by
    refine ⟨⟨hu,ha⟩,?_⟩
    change Q.angle (P.P.angle y) ∈ N2.V P.t
    rw [hAngle]
    exact hb
  obtain ⟨r, hr, hIn⟩ := Metric.isOpen_iff.mp hGo _ hg
  refine ⟨⟨Q,P.t,P.s,?_,?_,(hToX P.t).mp P.target_base,
    (hFromX P.s).mpr P.source_base,P.P.angle y,r,hr,
    fun _ hq => (hIn hq).1.1,fun _ hq => (hIn hq).1.2,fun _ hq => (hIn hq).2⟩,rfl,rfl,rfl,rfl⟩
  · exact (hToIndex P.t).symm.trans (P.target_index.trans hi.symm)
  · exact (hFromIndex P.s).trans (P.source_index.trans hj.symm)


theorem S_h_4c2c_fixed_roundtrip_opposite_rooted_parents_v1_v1
    (hOpp : T_h_4c2c_fixed_roundtrip_opposite_module_parents_v1) :
    T_h_4c2c_fixed_roundtrip_opposite_rooted_parents_v1 := by
  intro ι κ α β _ _ Lam O1 O2 rho E phi psi h g k l C D hO1 hO2 hQh hQg hh hg hComp
    h0 g0 keep1 keep2 N1 N2 hAll W Z hW hZ P v hv Ns Nt hNs hNt hNsV hNtV
  let u := P.P.angle v
  let Nt' := P.window ∩ Nt
  obtain ⟨Q,hQi,hQj,_,X,Y,hXo,hYo,huX,hvY,hX,hY,hYX,hXY,_,_,hEqY,hEqX,hRel⟩ :=
    hOpp O1 O2 h g k l hO1 hO2 hQh hQg hh hg hComp h0 g0 hAll W Z hW hZ
      P.P v (P.in_parent hv) Ns Nt' hNs (Metric.isOpen_ball.inter hNt) hNsV ⟨hv,hNtV⟩
  have hQT : u ∈ Q.target := (hX huX).1.2
  have hQtAngle : Q.angle u = v :=
    (hEqX huX).symm.trans (P.P.spec.2.2.2.2.2.2.2.1 v (P.in_parent hv)).2.1
  obtain ⟨R,hRP,hRs,hRt,hRc⟩ := opposite_retains_selected_root h0 g0 N1 N2 P Q hQi hQj hv hQT hQtAngle
  let Vs := X ∩ R.window
  let Vt := Y ∩ P.P.angle ⁻¹' Vs
  have hVso : IsOpen Vs := hXo.inter Metric.isOpen_ball
  have hPA : ContinuousOn P.P.angle P.P.target := P.P.spec.2.2.2.2.2.1.continuousOn
  have hVto : IsOpen Vt :=
    (hPA.mono fun _ hy => (hY hy).1.1).isOpen_inter_preimage hYo hVso
  have huR : u ∈ R.window := by
    change P.P.angle v ∈ R.window
    rw [← hRc]
    exact Metric.mem_ball_self R.positive_radius
  have huS : u ∈ Vs := ⟨huX,huR⟩
  have hvT : v ∈ Vt := ⟨hvY,huS⟩
  have hMapP : Set.MapsTo P.P.angle Vt Vs := fun _ hy => hy.2
  have hInvP : Set.MapsTo P.P.angleInv Vs Vt := by
    intro x hx
    refine ⟨hXY hx.1,?_⟩
    change P.P.angle (P.P.angleInv x) ∈ Vs
    rw [(P.P.spec.2.2.2.2.2.2.2.2.1 x (hX hx.1).1.1).2]
    exact hx
  have hEqR (y : H3ModQ) (hy : y ∈ Vt) : P.P.angle y = R.P.angleInv y := by
    rw [hRP]
    exact hEqY hy.1
  have hEqRI (x : H3ModQ) (hx : x ∈ Vs) : P.P.angleInv x = R.P.angle x := by
    rw [hRP]
    exact hEqX hx.1
  have hRi : R.P.i = P.P.j := by rw [hRP]; exact hQi
  have hRj : R.P.j = P.P.i := by rw [hRP]; exact hQj
  refine ⟨R,hRi,hRj,hRc,hRs,hRt,Vs,Vt,hVso,hVto,huS,hvT,?_,?_,
    hMapP,hInvP,?_,?_,hEqR,hEqRI,fun y hy => hRel y hy.1⟩
  · exact fun _ hx => ⟨⟨(hX hx.1).1.1,hx.2⟩,(hX hx.1).2⟩
  · intro y hy
    have hy' := hY hy.1
    have hSrc : y ∈ R.P.source := by rw [hRP]; exact hy'.1.2
    exact ⟨⟨hy'.2.1,hSrc⟩,hy'.2.2⟩
  · intro x hx
    rw [← hEqRI x hx]
    exact hInvP hx
  · intro y hy
    rw [← hEqR y hy]
    exact hMapP hy

end ProjectiveTwistorEinsteinGerms.Cards

end
