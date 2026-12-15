module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_raw_sup_exact_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_raw_ambient_coboundary_v4
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_spin_sky_compact_homeomorph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_actual_atlas_derivative_cocycle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_contact_normal
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open TopologicalSpace Filter Topology H3SkySup

private abbrev HV := Fin 5 → ℂ
private abbrev HW (ι : Type) := Bool → Bool → ℂ × ℂ → ι → HV

variable {ι I : Type}

private abbrev onSky (s : RawCentralContactSeed ι) (V : Opens SkySpinPoint) (w : HW ι) :=
  IsSkyAmbientTangentOn (skyOpenPatchOfOpen V) s.O s.phi s.sky w

private abbrev inSky (s : RawCentralContactSeed ι) (a b : Bool) (z : ℂ × ℂ) (A : ι) :=
  AtlasInChart s.O (s.sky a b z) A

private abbrev coordSky (s : RawCentralContactSeed ι) (a b : Bool) (z : ℂ × ℂ) (A : ι) :=
  atlasCoord s.phi (s.sky a b z) A

private abbrev actSky (s : RawCentralContactSeed ι) (a b : Bool) (z : ℂ × ℂ) (A C : ι) :=
  fderiv ℂ (s.phi A C) (coordSky s a b z A)

private theorem skyHere (a b : Bool) (z : ℂ × ℂ) : P1P1Same a b z a b z :=
  ⟨Or.inl ⟨rfl,rfl⟩, Or.inl ⟨rfl,rfl⟩⟩

private theorem skyIdAct (hd : T_4_2_actual_atlas_derivative_cocycle) (s : RawCentralContactSeed ι)
    {a b z A} (ha : inSky s a b z A) (v : HV) : actSky s a b z A A v = v :=
  (hd s.U s.O s.phi s.atlas).1 _ _
    ((s.atlas.2.1 A (s.sky a b z).1).2 (s.atlas.2.2.2.2.1 _ _ ha)) v

private theorem skyActTrans (hd : T_4_2_actual_atlas_derivative_cocycle)
    (hn : T_d_7_raw_central_contact_normal) (s : RawCentralContactSeed ι)
    {a b z c d y A B C} (h : P1P1Same a b z c d y)
    (ha : inSky s a b z A) (hb : inSky s a b z B) (hc : inSky s c d y C) (v : HV) :
    actSky s a b z B C (actSky s a b z A B v) = actSky s a b z A C v := by
  have h₁ := (hn ι s).2 a b a b z z A B (skyHere a b z) ha hb
  have h₂ := (hn ι s).2 a b c d z y B C h hb hc
  have e := h₁.2.2.1
  have h' := (hd s.U s.O s.phi s.atlas).2 _ _ C _ h₁.2.1
    (by rw [e]; exact h₂.2.1) v
  rw [e] at h'
  exact h'.symm

/-- Glue local readings over an open, choosing the label only for
defining a function. The formula for any fixed visible label is local. -/
private theorem skyExtend (hr : T_4_2_ray_atlas_chart)
    (hd : T_4_2_actual_atlas_derivative_cocycle)
    (hn : T_d_7_raw_central_contact_normal) (ho : T_holo_osgood)
    (s : RawCentralContactSeed ι) (V : Opens SkySpinPoint) (U : I → Opens SkySpinPoint)
    (A : I → ι) (v : I → SkySpinPoint → HV)
    (cov : ∀ x ∈ V, ∃ i, x ∈ U i)
    (hv : ∀ i a b z, skySpinChart a b z ∈ V → skySpinChart a b z ∈ U i →
      inSky s a b z (A i) ∧ DifferentiableAt ℂ (fun y => v i (skySpinChart a b y)) z)
    (matchV : ∀ i j a b z, skySpinChart a b z ∈ V → skySpinChart a b z ∈ U i →
      skySpinChart a b z ∈ U j →
      actSky s a b z (A i) (A j) (v i (skySpinChart a b z)) = v j (skySpinChart a b z)) :
    ∃ w, onSky s V w ∧
      ∀ i a b z C, skySpinChart a b z ∈ V → skySpinChart a b z ∈ U i →
        inSky s a b z C → w a b z C = actSky s a b z (A i) C (v i (skySpinChart a b z)) := by
  classical
  let k (x : SkySpinPoint) (hx : x ∈ V) := (cov x hx).choose
  have hk (x : SkySpinPoint) (hx : x ∈ V) : x ∈ U (k x hx) := (cov x hx).choose_spec
  let w : HW ι := fun a b z C =>
    if h : skySpinChart a b z ∈ V ∧ inSky s a b z C then
      let i := k _ h.1
      actSky s a b z (A i) C (v i (skySpinChart a b z))
    else 0
  have read (i : I) (a b : Bool) (z : ℂ × ℂ) (C : ι) (hz : skySpinChart a b z ∈ V)
      (hi : skySpinChart a b z ∈ U i) (hc : inSky s a b z C) :
      w a b z C = actSky s a b z (A i) C (v i (skySpinChart a b z)) := by
    dsimp only [w]
    rw [dite_eq_left ⟨hz,hc⟩]
    have hj := hk _ hz
    exact (congrArg (actSky s a b z (A (k _ hz)) C) (matchV i _ a b z hz hi hj).symm).trans
      (skyActTrans hd hn s (skyHere a b z) (hv _ _ _ _ hz hi).1 (hv _ _ _ _ hz hj).1 hc _)
  refine ⟨w,⟨?_,?_,?_⟩,read⟩
  · intro a b z C h
    exact dite_eq_right h
  · intro a b z C hz hC
    let i := k (skySpinChart a b z) hz
    have hi : skySpinChart a b z ∈ U i := hk _ hz
    obtain ⟨hA,dv⟩ := hv i a b z hz hi
    obtain ⟨j,hj⟩ := s.holomorphic a b z (Set.mem_univ z)
    have h₁ := (hr _ ι 5 s.U s.O s.phi (s.sky a b) z (A i) j s.atlas hj hA).1
    have h₂ := (hr _ ι 5 s.U s.O s.phi (s.sky a b) z C j s.atlas hj hC).1
    have hm := ((hn ι s).2 a b a b z z _ _ (skyHere a b z) hA hC).2.1
    have an : AnalyticAt ℂ (s.phi (A i) C) (coordSky s a b z (A i)) :=
      analyticAt_pi_iff.mpr fun l => ho _ (s.O (A i) C) _ (s.atlas.2.1 _ _).1
        (fun y hy => ((ContinuousLinearMap.proj l : HV →L[ℂ] ℂ).differentiableAt.comp_differentiableWithinAt y
          (s.atlas.2.2.2.1 _ _ y hy))) _ hm
    apply ((an.fderiv.differentiableAt.comp z h₁.2).clm_apply dv).congr_of_eventuallyEq
    filter_upwards [(V.isOpen a b).mem_nhds hz, ((U i).isOpen a b).mem_nhds hi,
      h₂.1] with y hy hy' hC'
    exact read i a b y C hy hy' hC'
  · intro a b z c d y B C hz he hb hc
    have e : skySpinChart a b z = skySpinChart c d y := Quotient.sound (s := skySpinSetoid) he
    let i := k (skySpinChart a b z) hz
    have hi : skySpinChart a b z ∈ U i := hk _ hz
    have hi' : skySpinChart c d y ∈ U i := e ▸ hi
    have hy : skySpinChart c d y ∈ V := e ▸ (show skySpinChart a b z ∈ V from hz)
    have ha := (hv i a b z hz hi).1
    have ha' := (hv i c d y hy hi').1
    have hq : coordSky s a b z (A i) = coordSky s c d y (A i) := by
      have hh := ((hn ι s).2 a b c d z y (A i) (A i) he ha ha')
      have eq := hh.2.2.1
      rw [(s.atlas.2.2.1 _).2 _ ((s.atlas.2.1 _ _).2 hh.2.1)] at eq
      exact eq
    rw [read i a b z B hz hi hb, read i c d y C hy hi' hc]
    change actSky s a b z B C (actSky s a b z (A i) B _) = _
    rw [skyActTrans hd hn s he ha hb hc]
    dsimp only [actSky]
    rw [hq,e]

private abbrev edgeOpen (U : I → Opens SkySpinPoint) (ij : I × I) := U ij.1 ⊓ U ij.2

variable (s : RawCentralContactSeed ι) (U : I → Opens SkySpinPoint)
  (A : I → ι) (q : I → SkySpinPoint → Fin 5 → ℂ) (M : ℝ)
  (hM : 0 ≤ M) (cov : ∀ x, ∃ i, x ∈ U i)
  (vis : ∀ i a b z, skySpinChart a b z ∈ U i →
    AtlasInChart s.O (s.sky a b z) (A i) ∧ q i (skySpinChart a b z) = atlasCoord s.phi (s.sky a b z) (A i))
  (bd : ∀ i j x, x ∈ U i → x ∈ U j → ‖fderiv ℂ (s.phi (A i) (A j)) (q i x)‖ ≤ M)
  (D : H3SkySup U 5 →L[ℂ] H3SkySup (fun ij : I × I => U ij.1 ⊓ U ij.2) 5)
  (defect : ∀ u i j x, x ∈ U i → x ∈ U j →
    ev (fun ij : I × I => U ij.1 ⊓ U ij.2) 5 (i,j) x (D u) =
      fderiv ℂ (s.phi (A i) (A j)) (q i x) (ev U 5 i x u) - ev U 5 j x u)

include vis in
private theorem skyDescend (hd : T_4_2_actual_atlas_derivative_cocycle)
    (g : I → HW ι) (hg : ∀ i, onSky s (U i) (g i)) {R : ℝ}
    (hb : ∀ i a b z, skySpinChart a b z ∈ U i → ‖g i a b z (A i)‖ ≤ R) :
    ∃ u : H3SkySup U 5, ∀ i a b z, skySpinChart a b z ∈ U i →
      ev U 5 i (skySpinChart a b z) u = g i a b z (A i) := by
  classical
  have value (i : I) (x : SkySpinPoint) (hx : x ∈ U i) :
      ∃ v : HV, ‖v‖ ≤ R ∧ ∀ a b z, skySpinChart a b z = x → v = g i a b z (A i) := by
    obtain ⟨⟨⟨a,b⟩,z⟩,rfl⟩ := Quotient.exists_rep x
    refine ⟨_,hb i a b z hx,?_⟩
    intro c d y he
    have hi : skySpinChart c d y ∈ U i := he.symm ▸ hx
    have ha := (vis i a b z hx).1
    have e := (hg i).2.2 a b z c d y (A i) (A i) hx
      (Quotient.exact (s := skySpinSetoid) he.symm) ha (vis i c d y hi).1
    exact (skyIdAct hd s ha _).symm.trans e
  choose! f hbound hread using value
  have hhol (i : I) (a b : Bool) (z : ℂ × ℂ) (hz : skySpinChart a b z ∈ U i) :
      DifferentiableAt ℂ (fun y => f i (skySpinChart a b y)) z := by
    apply ((hg i).2.1 a b z (A i) hz (vis i a b z hz).1).congr_of_eventuallyEq
    filter_upwards [((U i).isOpen a b).mem_nhds hz] with y hy
    exact hread i _ hy a b y rfl
  obtain ⟨u,hu⟩ := H3SkySup.realize U f hhol (le_max_right R 0)
    (fun i x hx => (hbound i x hx).trans (le_max_left _ _))
  exact ⟨u,fun i a b z hz => (hu i _ hz).trans (hread i _ hz a b z rfl)⟩

include hM cov vis bd in
/-- At each point it suffices first to bound a global section in one
available chart. Compactness gives a single bound on these choices.
The uniform transition derivative estimate transports the bound. -/
private theorem skyGlobalBound (hc : T_4_2_spin_sky_compact_homeomorph)
    (hd : T_4_2_actual_atlas_derivative_cocycle)
    (w : HW ι) (hw : onSky s ⊤ w) :
    ∃ R, ∀ i a b z, skySpinChart a b z ∈ U i → ‖w a b z (A i)‖ ≤ R := by
  let V (r : ℝ) := {x : SkySpinPoint | ∃ i a b z, x ∈ U i ∧ skySpinChart a b z = x ∧
    ‖w a b z (A i)‖ < r}
  have read (r : ℝ) (a b : Bool) (z : ℂ × ℂ) (h : skySpinChart a b z ∈ V r) :
      ∃ i, skySpinChart a b z ∈ U i ∧ ‖w a b z (A i)‖ < r := by
    obtain ⟨i,c,d,y,hi,he,hy⟩ := h
    have h' : skySpinChart c d y ∈ U i := he.symm ▸ hi
    have ha := (vis i c d y h').1
    have eq := hw.2.2 c d y a b z (A i) (A i) (Set.mem_univ _)
      (Quotient.exact (s := skySpinSetoid) he) ha (vis i a b z hi).1
    have eq' := (skyIdAct hd s ha _).symm.trans eq
    exact ⟨i,hi,eq' ▸ hy⟩
  have op (r : ℝ) : IsOpen (V r) := by
    intro a b
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨i,hi,h⟩ := read r a b z hz
    have hcont := (hw.2.1 a b z (A i) (Set.mem_univ _) (vis i a b z hi).1).continuousAt.norm
    filter_upwards [((U i).isOpen a b).mem_nhds hi,hcont.eventually (isOpen_Iio.mem_nhds h)]
      with y hy hy'
    exact ⟨i,a,b,y,hy,rfl,hy'⟩
  have cover : (Set.univ : Set SkySpinPoint) ⊆ ⋃ r, V r := by
    intro x _
    obtain ⟨i,hi⟩ := cov x
    obtain ⟨⟨⟨a,b⟩,z⟩,rfl⟩ := Quotient.exists_rep x
    exact Set.mem_iUnion.mpr ⟨_,i,a,b,z,hi,rfl,lt_add_one _⟩
  have mono : Monotone V := by
    rintro r R hr x ⟨i,a,b,z,hi,he,h⟩
    exact ⟨i,a,b,z,hi,he,h.trans_le hr⟩
  obtain ⟨R,hR⟩ := hc.1.elim_directed_cover V op cover mono.directed_le
  refine ⟨M*R,?_⟩
  intro i a b z hi
  obtain ⟨j,hj,hj'⟩ := read R a b z (hR (Set.mem_univ _))
  have eq := hw.2.2 a b z a b z (A j) (A i) (Set.mem_univ _) (skyHere a b z)
    (vis j a b z hj).1 (vis i a b z hi).1
  rw [← eq, ← (vis j a b z hj).2]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (bd j i _ hj hi) hj'.le (norm_nonneg _) hM)

include hM cov vis bd defect in
private theorem skyRange (hr : T_4_2_ray_atlas_chart)
    (hd : T_4_2_actual_atlas_derivative_cocycle)
    (hn : T_d_7_raw_central_contact_normal) (ho : T_holo_osgood)
    (hc : T_h_3_raw_ambient_coboundary_v4) (w : H3SkySup (edgeOpen U) 5)
    (hw : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      ev (edgeOpen U) 5 (i,k) x w = ev (edgeOpen U) 5 (j,k) x w +
        fderiv ℂ (s.phi (A j) (A k)) (q j x) (ev (edgeOpen U) 5 (i,j) x w)) :
    ∃ u, D u = w := by
  let Y (i j : I) (x : SkySpinPoint) := ev (edgeOpen U) 5 (i,j) x w
  have lift (i j : I) : ∃ g, onSky s (U i ⊓ U j) g ∧
      ∀ a b z C, skySpinChart a b z ∈ U i → skySpinChart a b z ∈ U j →
        inSky s a b z C → g a b z C = actSky s a b z (A j) C (Y i j (skySpinChart a b z)) := by
    obtain ⟨g,hg,hread⟩ := skyExtend hr hd hn ho s (U i ⊓ U j) (fun _ : Unit => U j)
      (fun _ => A j) (fun _ => Y i j) (fun _ hx => ⟨(),hx.2⟩)
      (fun _ a b z hz hj => ⟨(vis j a b z hj).1, H3SkySup.hol (i,j) a b z hz w⟩)
      (fun _ _ a b z _ hj _ => skyIdAct hd s (vis j a b z hj).1 _)
    exact ⟨g,hg,fun a b z C hi hj hv => hread () a b z C ⟨hi,hj⟩ hj hv⟩
  choose g hg hread using lift
  have hsum (i j k : I) (a b : Bool) (z : ℂ × ℂ) (C : ι)
      (hi : skySpinChart a b z ∈ U i) (hj : skySpinChart a b z ∈ U j)
      (hk : skySpinChart a b z ∈ U k) (hv : inSky s a b z C) :
      g i j a b z C + g j k a b z C = g i k a b z C := by
    have e := hw i j k _ hi hj hk
    rw [(vis j a b z hj).2] at e
    change Y i k _ = Y j k _ + actSky s a b z (A j) (A k) (Y i j _) at e
    rw [hread i j _ _ _ _ hi hj hv, hread j k _ _ _ _ hj hk hv, hread i k _ _ _ _ hi hk hv, e,
      map_add,skyActTrans hd hn s (skyHere a b z) (vis j a b z hj).1 (vis k a b z hk).1 hv,
      add_comm]
  obtain ⟨p,hp,split,ctrl⟩ := hc ι s I U cov g hg hsum
  let C := max (M*‖w‖) M
  obtain ⟨R,hR⟩ := ctrl A C (hM.trans (le_max_right _ _))
    (fun i a b z hz => (vis i a b z hz).1) (by
      intro i j a b z hi hj
      rw [hread i j _ _ _ _ hi hj (vis i a b z hi).1]
      dsimp only [actSky,coordSky]
      rw [← (vis j a b z hj).2]
      have bnd := bd j i _ hj hi
      exact ⟨(ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul bnd (H3SkySup.ev_le _ _ w) (norm_nonneg _) hM).trans (le_max_left _ _)),
        bnd.trans (le_max_right _ _)⟩)
  obtain ⟨u,hu⟩ := skyDescend s U A q vis hd p hp hR
  refine ⟨u,H3SkySup.ext ?_⟩
  rintro ⟨i,j⟩ x hx
  obtain ⟨⟨⟨a,b⟩,z⟩,rfl⟩ := Quotient.exists_rep x
  change skySpinChart a b z ∈ U i ∧ skySpinChart a b z ∈ U j at hx
  obtain ⟨hi,hj⟩ := hx
  have ha := (vis i a b z hi).1
  have hb := (vis j a b z hj).1
  have eq := split i j a b z (A j) hi hj hb
  rw [hread i j a b z _ hi hj hb, skyIdAct hd s hb] at eq
  change ev (edgeOpen U) 5 (i,j) (skySpinChart a b z) (D u) = Y i j (skySpinChart a b z)
  rw [defect u i j _ hi hj, hu i a b z hi, hu j a b z hj, (vis i a b z hi).2,
    (hp i).2.2 a b z a b z _ _ hi (skyHere a b z) ha hb, eq]

include hM cov vis bd defect in
private theorem skyMark (hr : T_4_2_ray_atlas_chart)
    (hd : T_4_2_actual_atlas_derivative_cocycle)
    (hn : T_d_7_raw_central_contact_normal) (ho : T_holo_osgood)
    (hc : T_4_2_spin_sky_compact_homeomorph)
    (T : Type) [Fintype T] (a b : T → Bool) (z : T → ℂ × ℂ)
    (C : T → ι) (L : T → HV →L[ℂ] ℂ)
    (hC : ∀ m, inSky s (a m) (b m) (z m) (C m))
    (hmark : ∀ t : T → ℂ, ∃! w, onSky s ⊤ w ∧ ∀ m, L m (w (a m) (b m) (z m) (C m)) = t m) :
    ∃ mark : H3SkySup U 5 →L[ℂ] (T → ℂ),
      (∀ t, ∃! u, D u = 0 ∧ mark u = t) ∧
      ∀ u, D u = 0 → ∃ w, onSky s ⊤ w ∧
        (∀ i a' b' y, skySpinChart a' b' y ∈ U i →
          ev U 5 i (skySpinChart a' b' y) u = w a' b' y (A i)) ∧
        ∀ m, L m (w (a m) (b m) (z m) (C m)) = mark u m := by
  let p (m : T) := skySpinChart (a m) (b m) (z m)
  choose k hk using fun m => cov (p m)
  let mark : H3SkySup U 5 →L[ℂ] (T → ℂ) := ContinuousLinearMap.pi fun m =>
    (L m).comp ((actSky s (a m) (b m) (z m) (A (k m)) (C m)).comp (ev U 5 (k m) (p m)))
  have read (w : HW ι) (hw : onSky s ⊤ w) (u : H3SkySup U 5)
      (hu : ∀ i c d y, skySpinChart c d y ∈ U i →
        ev U 5 i (skySpinChart c d y) u = w c d y (A i)) (m : T) :
      L m (w (a m) (b m) (z m) (C m)) = mark u m := by
    change _ = L m (actSky s (a m) (b m) (z m) (A (k m)) (C m)
      (ev U 5 (k m) (skySpinChart (a m) (b m) (z m)) u))
    rw [hu _ _ _ _ (hk m)]
    exact congrArg (L m) (hw.2.2 _ _ _ _ _ _ _ _ (Set.mem_univ _)
      (skyHere (a m) (b m) (z m)) (vis _ _ _ _ (hk m)).1 (hC m)).symm
  have globalize (u : H3SkySup U 5) (hD : D u = 0) :
      ∃ w, onSky s ⊤ w ∧
        (∀ i c d y, skySpinChart c d y ∈ U i →
          ev U 5 i (skySpinChart c d y) u = w c d y (A i)) ∧
        ∀ m, L m (w (a m) (b m) (z m) (C m)) = mark u m := by
    obtain ⟨w,hw,hr'⟩ := skyExtend hr hd hn ho s ⊤ U A (fun i x => ev U 5 i x u)
      (fun x _ => cov x) (fun i c d y _ hy => ⟨(vis i c d y hy).1,H3SkySup.hol i c d y hy u⟩)
      (by
        intro i j c d y _ hi hj
        have he := defect u i j _ hi hj
        rw [hD,map_zero,(vis i c d y hi).2] at he
        exact sub_eq_zero.mp he.symm)
    have he (i : I) (c d : Bool) (y : ℂ × ℂ) (hi : skySpinChart c d y ∈ U i) :
        ev U 5 i (skySpinChart c d y) u = w c d y (A i) := by
      have ha := (vis i c d y hi).1
      rw [hr' i c d y _ (Set.mem_univ _) hi ha,skyIdAct hd s ha]
    exact ⟨w,hw,he,read w hw u he⟩
  refine ⟨mark,?_,globalize⟩
  intro t
  obtain ⟨w,⟨hw,het⟩,uniq⟩ := hmark t
  obtain ⟨R,hR⟩ := skyGlobalBound s U A q M hM cov vis bd hc hd w hw
  let g : I → HW ι := fun i c d y B => by
    classical
    exact if skySpinChart c d y ∈ U i then w c d y B else 0
  have hg (i : I) : onSky s (U i) (g i) := by
    refine ⟨?_,?_,?_⟩
    · intro c d y B h
      by_cases hi : skySpinChart c d y ∈ U i
      · simp only [g,ite_eq_left hi]
        exact hw.1 _ _ _ _ (fun hc' => h ⟨hi,hc'.2⟩)
      · simp only [g,ite_eq_right hi]
    · intro c d y B hi hB
      apply (hw.2.1 c d y B (Set.mem_univ _) hB).congr_of_eventuallyEq
      filter_upwards [((U i).isOpen c d).mem_nhds hi] with y' hy'
      exact ite_eq_left (show skySpinChart c d y' ∈ U i from hy')
    · intro c d y c' d' y' B B' hi h hB hB'
      have he : skySpinChart c d y = skySpinChart c' d' y' := Quotient.sound (s := skySpinSetoid) h
      have hi' : skySpinChart c d y ∈ U i := hi
      have hj : skySpinChart c' d' y' ∈ U i := he ▸ hi'
      simp only [g,ite_eq_left hi',ite_eq_left hj]
      exact hw.2.2 _ _ _ _ _ _ _ _ (Set.mem_univ _) h hB hB'
  obtain ⟨u,hu⟩ := skyDescend s U A q vis hd g hg (R := R) (by
    intro i c d y hi
    simpa only [g,ite_eq_left hi] using hR i c d y hi)
  have hut (i : I) (c d : Bool) (y : ℂ × ℂ) (hi : skySpinChart c d y ∈ U i) :
      ev U 5 i (skySpinChart c d y) u = w c d y (A i) :=
    (hu i c d y hi).trans (ite_eq_left hi)
  refine ⟨u,⟨H3SkySup.ext ?_,funext fun m => (read w hw u hut m).symm.trans (het m)⟩,?_⟩
  · rintro ⟨i,j⟩ x hx
    obtain ⟨⟨⟨c,d⟩,y⟩,rfl⟩ := Quotient.exists_rep x
    change skySpinChart c d y ∈ U i ∧ skySpinChart c d y ∈ U j at hx
    obtain ⟨hi,hj⟩ := hx
    change ev (edgeOpen U) 5 (i,j) (skySpinChart c d y) (D u) = _
    rw [map_zero,defect u i j _ hi hj,hut i c d y hi,hut j c d y hj,(vis i c d y hi).2]
    exact sub_eq_zero.mpr (hw.2.2 _ _ _ _ _ _ _ _ (Set.mem_univ _) (skyHere c d y)
      (vis i c d y hi).1 (vis j c d y hj).1)
  · rintro v ⟨hv,hvm⟩
    obtain ⟨w',hw',hv',h'⟩ := globalize v hv
    have he := uniq w' ⟨hw', fun m => (h' m).trans (congrFun hvm m)⟩
    apply H3SkySup.ext
    intro i x hi
    obtain ⟨⟨⟨c,d⟩,y⟩,rfl⟩ := Quotient.exists_rep x
    exact (hv' i c d y hi).trans (he.symm ▸ (hut i c d y hi).symm)

theorem S_h_3_raw_sup_exact_v4_v1 (hcob : T_h_3_raw_ambient_coboundary_v4)
    (hc : T_4_2_spin_sky_compact_homeomorph) (hr : T_4_2_ray_atlas_chart)
    (hd : T_4_2_actual_atlas_derivative_cocycle)
    (hn : T_d_7_raw_central_contact_normal) (ho : T_holo_osgood) : T_h_3_raw_sup_exact_v4 := by
  intro ι I s U A q M hM cov vis J V bd D defect
  refine ⟨?_,skyMark s U A q M hM cov vis bd D defect hr hd hn ho hc⟩
  intro w
  refine ⟨skyRange s U A q M hM cov vis bd D defect hr hd hn ho hcob w,?_⟩
  rintro ⟨u,rfl⟩ i j k x hi hj hk
  rw [defect u i k _ hi hk, defect u j k _ hj hk, defect u i j _ hi hj]
  dsimp only [J]
  rw [map_sub]
  obtain ⟨⟨⟨a,b⟩,z⟩,rfl⟩ := Quotient.exists_rep x
  have he := skyActTrans hd hn s (skyHere a b z) (vis i a b z hi).1
    (vis j a b z hj).1 (vis k a b z hk).1 (ev U 5 i (skySpinChart a b z) u)
  dsimp only [actSky,coordSky] at he
  rw [← (vis i a b z hi).2,← (vis j a b z hj).2] at he
  erw [he]
  have hs (x y z : HV) : x - z = y - z + (x - y) := by abel
  exact hs _ _ _

end ProjectiveTwistorEinsteinGerms.Cards
