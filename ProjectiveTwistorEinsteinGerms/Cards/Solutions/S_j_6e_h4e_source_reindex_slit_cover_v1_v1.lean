module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_source_reindex_root_read_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_source_reindex_slit_cover_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma h4eCastAtlasData {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {r : MPt → MPt → ι → H3ModQ → Prop} {x y : MPt}
    (h : x = y)
    (D : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => y) (r y)) :
    let C : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) (fun _ => x) (r x) :=
      h.symm ▸ D
    (h4RootSliceStandardAtV1 D → h4RootSliceStandardAtV1 C) ∧
    (∀ a, C.index a = D.index a ∧ C.V a = D.V a ∧ (x ∈ C.X a ↔ y ∈ D.X a)) ∧
    C.flat x = D.flat y ∧
    ∀ (a : α) {i : ι} (hx : x ∈ C.X a) (hy : y ∈ D.X a)
      (hi : C.index a = i) (hj : D.index a = i)
      (U : Set F1PhasePt) (W : Set ((ℂ × ℂ) × ℂ))
      (Lx : OpModDomLiftsInto O x i U W) (Ly : OpModDomLiftsInto O y i U W)
      (I : F1ConeCoverIdx) (z : F1QuadricPt)
      (hW : h1RootOpMarkV1 I z ∈ W)
      (hx' : h1RootOpMarkV1 I z ∈ h1SymbolCone (C.V a))
      (hy' : h1RootOpMarkV1 I z ∈ h1SymbolCone (D.V a))
      (v : H1SymbolSection W),
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 C hx hi)
        x (mem_singleton _) (C.flat x) I z hx' (Quot.mk _ ⟨U,W,Lx,hW,v⟩) =
      h1GermSlitReadV1 (h4SingleRootSliceLineV1 D hy hj)
        y (mem_singleton _) (D.flat y) I z hy' (Quot.mk _ ⟨U,W,Ly,hW,v⟩) := by
  subst x
  exact ⟨fun hStd => hStd, fun _ => ⟨rfl, rfl, Iff.rfl⟩, rfl,
    by intros; rfl⟩

theorem S_j_6e_h4e_source_reindex_slit_cover_v1_v1
    (hRootRead : T_j_6e_h4e_source_reindex_root_read_v1) :
    T_j_6e_h4e_source_reindex_slit_cover_v1 := by
  classical
  intro ι κ α β _ _ O P F hF0 c rs rt C D hStd hFlat
  dsimp only
  intro hParents hOldCover
  let Op := h4ReindexPointV1 O F
  let hp : CalibratedAffineHom ι κ := { c.affHom with base := fun x => c.affHom.base (F x) }
  let he : hp.base 0 = c.affHom.base 0 := congrArg c.affHom.base hF0
  let Cx : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O)
      (fun _ => F 0) (rs (F 0)) := hF0.symm ▸ C
  let Dp : H1SlitProjectiveCalibrationAtlasV1 (α := β) (fun _ : MPt => P)
      (fun _ => hp.base 0) (rt (hp.base 0)) := he.symm ▸ D
  rcases h4eCastAtlasData (r := rs) hF0 C with ⟨hStdCx, hCx, hCxFl, hCxRead⟩
  rcases h4eCastAtlasData (r := rt) he D with ⟨_, hDp, hDpFl, hDpRead⟩
  rcases hRootRead F hF0 Cx with ⟨Cp, hCp, hStdCp, hFlatCp, hCpRead⟩
  have hFlatCx : Cx.flat (F 0) ((false, false), false) f1CalibratedConePt = O.coneFrame (F 0) := by
    rw [hCxFl, hF0]
    exact hFlat
  refine ⟨Cp, hCp, hStdCp (hStdCx hStd), hFlatCp hFlatCx, ?_⟩
  have hSlice : ∀ (R : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) C D),
      ∃ Rp : H4RootedPhysicalSliceWindowV1 (h := hp) (k := c.kOp) Cp Dp,
        Rp.P.j = R.P.j ∧ Rp.center = R.center ∧ Rp.radius = R.radius ∧
        (h4GluedSliceWindowSlitMarkComparisonV1 R c.FMod →
          h4GluedSliceWindowSlitMarkComparisonV1 Rp c.FMod) := by
    intro R
    rcases hParents R.P with ⟨B, hI, hJ, hC, hRad, hS, hAng, hInv⟩
    rcases R with ⟨A, a, b, hAi, hAj, hAx, hAy, center, rad, hPos, hParent, hVt, hVs⟩
    rcases A with ⟨i, j, q0, hq0, r0, src, fw, bw, ang, inv, lam, jac, z1, z1i, z2, z2i,
      phase, iso1, iso1i, iso2, iso2i, tr, tri, hspec⟩
    rcases B with ⟨ip, jp, q0p, hq0p, r0p, srcp, fwp, bwp, angp, invp, lamp, jacp, z1p, z1ip,
      z2p, z2ip, phasep, iso1p, iso1ip, iso2p, iso2ip, trp, trip, hspecp⟩
    dsimp only at hI hJ hC hRad hS hAng hInv
    subst ip jp q0p r0p srcp angp invp
    let A : H4FinitePhysicalParentV1 O P c.affHom c.kOp :=
      ⟨i, j, q0, hq0, r0, src, fw, bw, ang, inv, lam, jac, z1, z1i, z2, z2i,
        phase, iso1, iso1i, iso2, iso2i, tr, tri, hspec⟩
    let B : H4FinitePhysicalParentV1 Op P hp c.kOp :=
      ⟨i, j, q0, hq0p, r0, src, fwp, bwp, ang, inv, lamp, jacp, z1p, z1ip, z2p, z2ip,
        phasep, iso1p, iso1ip, iso2p, iso2ip, trp, trip, hspecp⟩
    let R : H4RootedPhysicalSliceWindowV1 (h := c.affHom) (k := c.kOp) C D :=
      ⟨A, a, b, hAi, hAj, hAx, hAy, center, rad, hPos, hParent, hVt, hVs⟩
    have hVa : Cp.V a = C.V a := (hCp.1 a).2.1.trans (hCx a).2.1
    have hVb : Dp.V b = D.V b := (hDp b).2.1
    have hx : F 0 ∈ Cx.X a := (hCx a).2.2.mpr hAx
    let Rp : H4RootedPhysicalSliceWindowV1 (h := hp) (k := c.kOp) Cp Dp :=
      { P := B, s := a, t := b,
        source_index := ((hCp.1 a).1.trans (hCx a).1).trans hAi,
        target_index := (hDp b).1.trans hAj,
        source_base := (hCp.1 a).2.2.mpr hx,
        target_base := (hDp b).2.2.mpr hAy,
        center := center, radius := rad, positive_radius := hPos, in_parent := hParent,
        in_target := hVb.symm ▸ hVt, in_source := hVa.symm ▸ hVs }
    refine ⟨Rp, rfl, rfl, rfl, fun hR => ⟨?_, ?_⟩⟩
    · intro q hq
      rcases hR.1 q hq with ⟨Vs, Vt, Us, Ut, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      have h10p : OpModDomLiftsInto P (hp.base 0) j Ut (h1SymbolCone Vt) := by
        rw [he]
        exact h10
      refine ⟨Vs, Vt, Us, Ut, h1, h2, h3, h4, ?_, h6, h7, h8, ?_, h10p⟩
      · change Vs ⊆ src ∩ Cp.V a
        rw [hVa]
        exact h5
      · change OpModDomLiftsInto O (F 0) i Us (h1SymbolCone Vs)
        rw [hF0]
        exact h9
    · intro q hq Vs Vt hVso hVss hVto hVtt hMap hInvMap Us Ut Ls Lt Is It zs zt hzs hzt
        ps pt hps hpt hs ht v
      have hVss' : Vs ⊆ src ∩ C.V a := by
        change Vs ⊆ src ∩ Cp.V a at hVss
        simpa only [hVa] using hVss
      have Ls' : OpModDomLiftsInto O 0 i Us (h1SymbolCone Vs) := by
        change OpModDomLiftsInto O (F 0) i Us (h1SymbolCone Vs) at Ls
        simpa only [hF0] using Ls
      have Lt' : OpModDomLiftsInto P (c.affHom.base 0) j Ut (h1SymbolCone Vt) := by
        have hLt : OpModDomLiftsInto P (hp.base 0) j Ut (h1SymbolCone Vt) := Lt
        simpa only [he] using hLt
      rcases hR.2 q hq Vs Vt hVso hVss' hVto hVtt hMap hInvMap Us Ut Ls' Lt' Is It zs zt
        hzs hzt hps hpt hs ht v with ⟨hf, hEq, hNorm⟩
      have hAngIn : h1RootOpMarkV1 Is zs ∈ h1SymbolCone (Cx.V a) :=
        (hCp.1 a).2.1 ▸ (show h1RootOpMarkV1 Is zs ∈ h1SymbolCone (Cp.V a) from
          ⟨(hVss hs.1).2, hs.2⟩)
      have hReadSrc := (hCpRead a Rp.source_base hx Rp.source_index ((hCx a).1.trans hAi)
          Us (h1SymbolCone Vs) Ls Is zs hs ⟨(hVss hs.1).2, hs.2⟩ hAngIn v).trans
        (hCxRead a hx hAx ((hCx a).1.trans hAi) hAi Us (h1SymbolCone Vs) Ls Ls' Is zs hs
          hAngIn ⟨(hVss' hs.1).2, hs.2⟩ v)
      have hReadTgt := hDpRead b Rp.target_base hAy Rp.target_index hAj Ut (h1SymbolCone Vt)
        Lt Lt' It zt ht ⟨Rp.in_target (hVtt ht.1), ht.2⟩ ⟨R.in_target (hVtt ht.1), ht.2⟩
        ⟨c.FMod i j v.val, hf⟩
      have hFlatSrc : Cp.flat 0 = C.flat 0 := hCp.2.2.1.trans hCxFl
      have hCf : Rp.contactFactor q = R.contactFactor q := by
        simp only [H4RootedPhysicalSliceWindowV1.contactFactor, R, Rp, A, B, hp,
          h4ReindexPointV1, Function.comp_apply, hF0]
      refine ⟨hf, ?_, ?_⟩
      · rw [hReadSrc, hReadTgt, hFlatSrc, hDpFl, hCf]
        simpa only [Rp, B, hp, Op, h4ReindexPointV1, Function.comp_apply, hF0] using hEq
      · rw [hReadSrc, hReadTgt, hFlatSrc, hDpFl]
        simpa only [Rp, B, hp, Op, h4ReindexPointV1, Function.comp_apply, hF0] using hNorm
  rcases hOldCover with ⟨cover, hCover, hSlit⟩
  let mapW := fun R => Classical.choose (hSlice R)
  refine ⟨cover.image mapW, ?_, ?_⟩
  · intro a b z
    rcases hCover a b z with ⟨R, hR, w, hw, hWin⟩
    have hMap := Classical.choose_spec (hSlice R)
    refine ⟨mapW R, Finset.mem_image_of_mem _ hR, w, hMap.1.symm ▸ hw, ?_⟩
    change (![w.1, w.2] : H3ModQ) ∈ Metric.ball (mapW R).center (mapW R).radius
    rw [hMap.2.1, hMap.2.2.1]
    exact hWin
  · intro Rp hRp
    rcases Finset.mem_image.mp hRp with ⟨R, hR, rfl⟩
    exact (Classical.choose_spec (hSlice R)).2.2.2 (hSlit R hR)

end ProjectiveTwistorEinsteinGerms.Cards

end
