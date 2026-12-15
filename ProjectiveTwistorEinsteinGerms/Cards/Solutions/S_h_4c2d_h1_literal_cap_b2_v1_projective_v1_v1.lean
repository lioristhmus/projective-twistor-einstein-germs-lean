module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_h1_literal_cap_b2_v1_projective_v1

@[expose] public section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set Topology

theorem S_h_4c2d_h1_literal_cap_b2_v1_projective_v1_v1
    (hGerm : T_h_4c2d_actual_hausdorff_open_germ_v1_projective_v1) :
    T_h_4c2d_h1_literal_cap_b2_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F P hRel Ω hΩ hSub
  obtain ⟨r, hopen, hexact, hlocal⟩ := hGerm F hRel Ω hΩ hSub
  refine ⟨r, hopen, hexact, ?_⟩
  intro W hW hT2 i j p y z hy hz
  rintro ⟨ps, ys, hOverlap, hpT, hyT, hzT⟩
  classical
  let X := H1PassiveParameterV1 k × P9Pt
  let B : ι → Type := fun l => ↥(h4c2dGermRestrictedLocusV1 r W l)
  let cap : ι → Set X := fun l => h4c2dActualGermCapV1 O Ω r W l
  let pack (l : ι) (x : X) (h : x ∈ cap l) : B l :=
    ⟨⟨x, Classical.choose h⟩, Classical.choose_spec h⟩
  have hpack (l : ι) (x : X) (h : x ∈ cap l) : (pack l x h).val.val = x := rfl
  obtain ⟨hCaps, _, _, _, _, hClosed⟩ := hlocal W hW hT2
  let lx : B i := pack i (p, y) hy
  let lz : B j := pack j (p, z) hz
  let seqx : ℕ → X := fun n => (ps n, ys n)
  let seqz : ℕ → X := fun n => (ps n, (O (ps n).1 (ps n).2).phiY i j (ys n))
  have hxt : Tendsto seqx atTop (nhds (p, y)) := hpT.prodMk_nhds hyT
  have hzt : Tendsto seqz atTop (nhds (p, z)) := hpT.prodMk_nhds hzT
  have hxEvent : ∀ᶠ n in atTop, seqx n ∈ cap i :=
    hxt.eventually ((hCaps i).1.mem_nhds hy)
  have hzEvent : ∀ᶠ n in atTop, seqz n ∈ cap j :=
    hzt.eventually ((hCaps j).1.mem_nhds hz)
  let bx : ℕ → B i := fun n => if h : seqx n ∈ cap i then pack i (seqx n) h else lx
  let bz : ℕ → B j := fun n => if h : seqz n ∈ cap j then pack j (seqz n) h else lz
  have hbx : (fun n => (bx n).val.val) =ᶠ[atTop] seqx :=
    hxEvent.mono fun n hn => by simp only [bx, dite_eq_left hn, hpack]
  have hbz : (fun n => (bz n).val.val) =ᶠ[atTop] seqz :=
    hzEvent.mono fun n hn => by simp only [bz, dite_eq_left hn, hpack]
  have hbxT : Tendsto bx atTop (nhds lx) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_subtype_rng.mpr
    simpa only [lx, hpack, Function.comp_def] using hxt.congr' hbx.symm
  have hbzT : Tendsto bz atTop (nhds lz) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_subtype_rng.mpr
    simpa only [lz, hpack, Function.comp_def] using hzt.congr' hbz.symm
  have hEvent : ∀ᶠ n in atTop, (bx n, bz n) ∈ {w : B i × B j |
      w.1.val.val ∈ h4c2dActualGermOverlapV1 O Ω r W i j ∧
      h4c2dActualGermStepV1 O i j w.1.val.val = w.2.val.val} := by
    filter_upwards [hxEvent, hzEvent, hbx, hbz] with n hx hz' ex ez
    rw [ex, ez]
    exact ⟨⟨hx, (hOverlap n).2, hz'⟩, rfl⟩
  have hlim := (hClosed i j).mem_of_tendsto (hbxT.prodMk_nhds hbzT) hEvent
  change lx.val.val ∈ h4c2dActualGermOverlapV1 O Ω r W i j ∧
    h4c2dActualGermStepV1 O i j lx.val.val = lz.val.val at hlim
  rw [show lx.val.val = (p, y) from hpack i (p, y) hy,
      show lz.val.val = (p, z) from hpack j (p, z) hz] at hlim
  exact ⟨hlim.1.2.1, congrArg Prod.snd hlim.2⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
