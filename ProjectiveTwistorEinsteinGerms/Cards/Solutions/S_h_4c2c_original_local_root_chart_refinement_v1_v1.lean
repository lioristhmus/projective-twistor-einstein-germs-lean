module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_original_local_root_chart_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_refined_slit_root_slice_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_chosen_chart_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_compact_labels_avoid_atlas_point
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma h4c1_p1p1_unit_rep (ab1 ab2 : Bool) (z : ℂ × ℂ) :
    ∃ (ab1' ab2' : Bool) (w : ℂ × ℂ),
      ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 1 ∧ P1P1Same ab1 ab2 z ab1' ab2' w := by
  have h1 : ∀ (a : Bool) (ζ : ℂ), ∃ (a' : Bool) (ξ : ℂ), ‖ξ‖ ≤ 1 ∧ P1Same a ζ a' ξ := fun a ζ => by
    by_cases h : ‖ζ‖ ≤ 1
    · exact ⟨a, ζ, h, Or.inl ⟨rfl, rfl⟩⟩
    · push Not at h
      have hne : ζ ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; linarith
      refine ⟨!a, ζ⁻¹, ?_, Or.inr ⟨by cases a <;> decide, hne, rfl⟩⟩
      rw [norm_inv, inv_le_one_iff₀]; exact Or.inr h.le
  obtain ⟨ab1', w1, hw1, hs1⟩ := h1 ab1 z.1
  obtain ⟨ab2', w2, hw2, hs2⟩ := h1 ab2 z.2
  exact ⟨ab1', ab2', (w1, w2), hw1, hw2, hs1, hs2⟩


private lemma h4c1_p1p1Same_coord (σ τ : P1P1Chart) (q : ℂ × ℂ)
    (h1 : σ.1 ≠ τ.1 → q.1 ≠ 0) (h2 : σ.2 ≠ τ.2 → q.2 ≠ 0) :
    P1P1Same σ.1 σ.2 q τ.1 τ.2 (p1p1Coord σ τ q) := by
  constructor
  · by_cases h : σ.1 = τ.1
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h1 h, by simp [p1p1Coord, p1FactorCoord, h]⟩
  · by_cases h : σ.2 = τ.2
    · left; exact ⟨h, by simp [p1p1Coord, p1FactorCoord, h]⟩
    · right; exact ⟨h, h2 h, by simp [p1p1Coord, p1FactorCoord, h]⟩


private lemma h4c1_p1p1Same_symm {a b a' b' : Bool} {z z' : ℂ × ℂ}
    (h : P1P1Same a b z a' b' z') : P1P1Same a' b' z' a b z := by
  have hs : ∀ {u u' : Bool} {x x' : ℂ}, P1Same u x u' x' → P1Same u' x' u x := by
    intro u u' x x' h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hne, hx, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hne.symm, inv_ne_zero hx, (inv_inv x).symm⟩
  exact ⟨hs h.1, hs h.2⟩


private lemma h4c1_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h12 : P1P1Same a1 b1 z1 a2 b2 z2) (h23 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 := by
  have ht : ∀ {u1 u2 u3 : Bool} {x1 x2 x3 : ℂ},
      P1Same u1 x1 u2 x2 → P1Same u2 x2 u3 x3 → P1Same u1 x1 u3 x3 := by
    intro u1 u2 u3 x1 x2 x3 h1 h2
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hne1, hx1, rfl⟩
    · exact h2
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨hne2, _, rfl⟩
      · exact Or.inr ⟨hne1, hx1, rfl⟩
      · have heq : u1 = u3 := by cases u1 <;> cases u2 <;> cases u3 <;> simp_all
        exact Or.inl ⟨heq, (inv_inv x1).symm⟩
  exact ⟨ht h12.1 h23.1, ht h12.2 h23.2⟩


private lemma h4c1_p1p1Same_eq_coord {σ τ : P1P1Chart} {q q' : ℂ × ℂ}
    (h : P1P1Same σ.1 σ.2 q τ.1 τ.2 q') :
    (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ q' = p1p1Coord σ τ q := by
  have h1 : (σ.1 ≠ τ.1 → q.1 ≠ 0) ∧ q'.1 = (p1p1Coord σ τ q).1 := by
    rcases h.1 with ⟨heq, hq⟩ | ⟨hne, hq0, hq⟩
    · exact ⟨fun hne => absurd heq hne, by simp [p1p1Coord, p1FactorCoord, heq, hq]⟩
    · exact ⟨fun _ => hq0, by simp [p1p1Coord, p1FactorCoord, hne, hq]⟩
  have h2 : (σ.2 ≠ τ.2 → q.2 ≠ 0) ∧ q'.2 = (p1p1Coord σ τ q).2 := by
    rcases h.2 with ⟨heq, hq⟩ | ⟨hne, hq0, hq⟩
    · exact ⟨fun hne => absurd heq hne, by simp [p1p1Coord, p1FactorCoord, heq, hq]⟩
    · exact ⟨fun _ => hq0, by simp [p1p1Coord, p1FactorCoord, hne, hq]⟩
  exact ⟨h1.1, h2.1, Prod.ext h1.2 h2.2⟩


private def inSkyPatch (τ : P1P1Chart) (s t : Bool) (z : ℂ × ℂ) : Prop :=
  (s ≠ τ.1 → z.1 ≠ 0) ∧ (t ≠ τ.2 → z.2 ≠ 0)

private lemma inSkyPatch_open (τ : P1P1Chart) (s t : Bool) :
    IsOpen {z : ℂ × ℂ | inSkyPatch τ s t z} := by
  apply IsOpen.inter
  · change IsOpen {z : ℂ × ℂ | s ≠ τ.1 → z.1 ≠ 0}
    by_cases h : s = τ.1
    · have he : {z : ℂ × ℂ | s ≠ τ.1 → z.1 ≠ 0} = Set.univ := by ext z; simp [h]
      rw [he]
      exact isOpen_univ
    · have he : {z : ℂ × ℂ | s ≠ τ.1 → z.1 ≠ 0} =
          ((fun z : ℂ × ℂ => z.1) ⁻¹' ({0} : Set ℂ))ᶜ := by ext z; simp [h]
      rw [he]
      exact (isClosed_singleton.preimage continuous_fst).isOpen_compl
  · change IsOpen {z : ℂ × ℂ | t ≠ τ.2 → z.2 ≠ 0}
    by_cases h : t = τ.2
    · have he : {z : ℂ × ℂ | t ≠ τ.2 → z.2 ≠ 0} = Set.univ := by ext z; simp [h]
      rw [he]
      exact isOpen_univ
    · have he : {z : ℂ × ℂ | t ≠ τ.2 → z.2 ≠ 0} =
          ((fun z : ℂ × ℂ => z.2) ⁻¹' ({0} : Set ℂ))ᶜ := by ext z; simp [h]
      rw [he]
      exact (isClosed_singleton.preimage continuous_snd).isOpen_compl

private lemma inSkyPatch_of_same {τ : P1P1Chart} {s t a b : Bool} {z w : ℂ × ℂ}
    (hs : P1P1Same s t z a b w) (hw : inSkyPatch τ a b w) :
    inSkyPatch τ s t z :=
  let hu := h4c1_p1p1Same_trans hs (h4c1_p1p1Same_coord (a,b) τ w hw.1 hw.2)
  let hr := h4c1_p1p1Same_eq_coord (σ := (s,t)) (τ := τ) hu
  ⟨hr.1,hr.2.1⟩

private def rootInWindow (τ : P1P1Chart) (V : Set (ℂ × ℂ)) (s t : Bool) (z : ℂ × ℂ) : Prop :=
  inSkyPatch τ s t z ∧ p1p1Coord (s,t) τ z ∈ V

private theorem rootInWindow_open (τ : P1P1Chart) {V : Set (ℂ × ℂ)} (hV : IsOpen V) (s t : Bool) :
    IsOpen {z : ℂ × ℂ | rootInWindow τ V s t z} := by
  have hCont : ContinuousOn (p1p1Coord (s,t) τ) {z : ℂ × ℂ | inSkyPatch τ s t z} := by
    intro z hz
    refine (ContinuousAt.prodMk ?_ ?_).continuousWithinAt
    · dsimp only [p1p1Coord,p1FactorCoord]
      by_cases h : s = τ.1
      · simpa only [h,ite_true] using
          (continuous_fst.continuousAt : ContinuousAt (fun w : ℂ × ℂ => w.1) z)
      · simp only [h,ite_false]
        exact continuous_fst.continuousAt.inv₀ (hz.1 h)
    · dsimp only [p1p1Coord,p1FactorCoord]
      by_cases h : t = τ.2
      · simpa only [h,ite_true] using
          (continuous_snd.continuousAt : ContinuousAt (fun w : ℂ × ℂ => w.2) z)
      · simp only [h,ite_false]
        exact continuous_snd.continuousAt.inv₀ (hz.2 h)
  exact hCont.isOpen_inter_preimage (inSkyPatch_open τ s t) hV

private theorem rootInWindow_of_same {τ : P1P1Chart} {V : Set (ℂ × ℂ)}
    {s t a b : Bool} {z w : ℂ × ℂ}
    (hs : P1P1Same s t z a b w) (hw : rootInWindow τ V a b w) :
    rootInWindow τ V s t z := by
  have h := h4c1_p1p1Same_trans hs (h4c1_p1p1Same_coord (a,b) τ w hw.1.1 hw.1.2)
  obtain ⟨h1,h2,he⟩ := h4c1_p1p1Same_eq_coord (σ := (s,t)) (τ := τ) h
  exact ⟨⟨h1,h2⟩,he ▸ hw.2⟩

private theorem rootWindowContactParent
    (hAvoid : T_4_2_compact_labels_avoid_atlas_point)
    (hSymm : T_holo_atlas_same_symm) (hTrans : T_holo_atlas_same_trans)
    {ι : Type} (Lam : ℂ) (C : CalibratedAffineTuple ι) (hC : IsCalibratedAffineObject Lam C)
    (j : ι) (τ : P1P1Chart) {V : Set (ℂ × ℂ)} (hV : IsOpen V) :
    ∃ U, IsOpen U ∧ U ⊆ C.U j ∧
      ∀ s t z, AtlasInChart C.O (C.Q 0 s t z) j →
        (atlasCoord C.phi (C.Q 0 s t z) j ∈ U ↔ rootInWindow τ V s t z) := by
  have hAt := hC.1.1
  have hSky := hC.1.2.2.2.self_of_nhds
  obtain ⟨W,hW,hHol⟩ := hC.1.2.2.1
  let U : Set P9Pt := {y ∈ C.U j | ∀ s t z,
    AtlasSame C.O C.phi (C.Q 0 s t z) (j,y) → rootInWindow τ V s t z}
  have hUopen : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    let K := fun a b : Bool =>
      (Metric.closedBall (0 : ℂ) 1 ×ˢ Metric.closedBall (0 : ℂ) 1) ∩
        {w : ℂ × ℂ | rootInWindow τ V a b w}ᶜ
    have hK : ∀ a b, IsCompact (K a b) := fun a b =>
      ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)).inter_right
        (rootInWindow_open τ hV a b).isClosed_compl
    have hLocal : ∀ a b, ∀ᶠ y' in 𝓝 y, ∀ w ∈ K a b,
        ¬ AtlasSame C.O C.phi (C.Q 0 a b w) (j,y') := by
      intro a b
      have hFar := hAvoid hAt (fun p : MPt × (ℂ × ℂ) => C.Q p.1 a b p.2)
        (K a b) (hK a b) 0 j y hy.1 (fun w _ => hHol a b (0,w) ⟨mem_of_mem_nhds hW,trivial⟩)
        (fun w hw he => hw.2 (hy.2 a b w he))
      have ht : Tendsto (fun y' : P9Pt => ((0 : MPt), y')) (𝓝 y) (𝓝 (0,y)) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      exact ht.eventually hFar
    filter_upwards [(hAt.1 j).mem_nhds hy.1,hLocal false false,hLocal false true,
      hLocal true false,hLocal true true] with y' hyU h00 h01 h10 h11
    refine ⟨hyU,?_⟩
    intro s t z hz
    obtain ⟨a,b,w,ha,hb,hs⟩ := h4c1_p1p1_unit_rep s t z
    apply rootInWindow_of_same hs
    by_contra hbad
    have hw : w ∈ K a b :=
      ⟨⟨by simpa [Metric.mem_closedBall, dist_zero_right] using ha,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hb⟩,hbad⟩
    have he := hTrans hAt (hSymm hAt (hSky.1 _ _ _ _ _ _ hs)) hz
    cases a <;> cases b
    · exact h00 w hw he
    · exact h01 w hw he
    · exact h10 w hw he
    · exact h11 w hw he
  refine ⟨U,hUopen,fun _ hy => hy.1,?_⟩
  intro s t z hz
  let y := atlasCoord C.phi (C.Q 0 s t z) j
  have hSame : AtlasSame C.O C.phi (C.Q 0 s t z) (j,y) := ⟨hz,rfl⟩
  have hyU : y ∈ C.U j := (hAt.2.1 j (C.Q 0 s t z).1).2 (hAt.2.2.2.2.1 _ _ hz)
  constructor
  · intro hy
    exact hy.2 s t z hSame
  · intro hp
    refine ⟨hyU,?_⟩
    intro a b w hw
    have hm := hSky.2.1.1 _ _ _ _ _ _ (hTrans hAt hw (hSymm hAt hSame))
    exact rootInWindow_of_same hm hp


private theorem root_refinement_at {ι κ : Type} [Fintype κ]
    {O : IndependentOperatorTuple ι} {R : IndependentOperatorTuple κ} {ref : κ → ι}
    (h : IsOpFiniteRefinementV2 O R ref) : h4IsOpRefinementNear O R ref 0 := by
  obtain ⟨_,_,_,_,hSky,hPhase,_,_,_,_,_,hMod,_⟩ := h
  filter_upwards [hSky,hPhase,hMod] with x hS hP hM
  exact ⟨hS,hP,hM⟩

private theorem point_module_standard {ι : Type} {Lam : ℂ} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : OpIsLocallyStandardModuleAtV2 O 0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨W,hW,_,hAt,_⟩,_⟩ := hO
  exact hAt 0 (mem_of_mem_nhds hW)

private theorem root_const_slice_transport {ι γ : Type} [Fintype γ]
    {O : IndependentOperatorTuple ι} {retain : MPt → ι → H3ModQ → Prop}
    {y : MPt} (hy : y = 0)
    (N : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => y) retain) :
    ∃ A : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O) (fun _ => (0 : MPt)) retain,
      A.index = N.index ∧ A.X = N.X ∧ A.V = N.V ∧ A.standard = N.standard ∧ A.flat = N.flat ∧
      (∀ a, (A.line a).frame.line = (N.line a).frame.line ∧
        (A.line a).frame.relativeSquare = (N.line a).frame.relativeSquare ∧
        (A.line a).frame.baseFrame = (N.line a).frame.baseFrame) ∧
      ∀ g s (hs : s ∈ A.X g) p (hp : p ∈ h1SymbolCone (A.V g)),
        ∃ (hs' : s ∈ N.X g) (hp' : p ∈ h1SymbolCone (N.V g))
          (e : H1RootGermV1 O 0 (A.index g) p ≃ H1RootGermV1 O y (N.index g) p),
          ∀ v, h1GermAngularReadV1 (A.line g) s hs p hp v =
            h1GermAngularReadV1 (N.line g) s hs' p hp' (e v) := by
  subst y
  exact ⟨N,rfl,rfl,rfl,rfl,rfl,(fun _ => ⟨rfl,rfl,rfl⟩),fun _ _ hs _ hp => ⟨hs,hp,Equiv.refl _,fun _ => rfl⟩⟩

theorem S_h_4c2c_original_local_root_chart_refinement_v1_v1
    (hAvoid : T_4_2_compact_labels_avoid_atlas_point)
    (hSymm : T_holo_atlas_same_symm) (hTrans : T_holo_atlas_same_trans)
    (hChoice : T_h_4c2c_chosen_chart_restriction_v1)
    (hSlice : T_h_1_refined_slit_root_slice_v1) :
    T_h_4c2c_original_local_root_chart_refinement_v1 := by
  classical
  intro ι α _ Lam O x retain C hO hx hCov
  let D := opToCalibratedAffine O
  have hD : IsCalibratedAffineObject Lam D := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCont : Continuous (fun q : ℂ × ℂ => (![q.1,q.2] : H3ModQ)) := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact continuous_fst
    · exact continuous_snd
  have hWindows (g : α) :=
    rootWindowContactParent hAvoid hSymm hTrans Lam D hD (C.index g)
      (O.modPatch (C.index g)) ((C.open_angle g).preimage hCont)
  choose B hBo hBu hWindow using hWindows
  let n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  let ref := fun a => C.index (e.symm a)
  let U := fun a => if 0 ∈ C.X (e.symm a) then B (e.symm a) else ∅
  have hUo (a : Fin n) : IsOpen (U a) := by
    by_cases h : 0 ∈ C.X (e.symm a)
    · simpa [U,h] using hBo (e.symm a)
    · simp [U,h]
  have hUU (a : Fin n) : U a ⊆ O.UY (ref a) := by
    by_cases h : 0 ∈ C.X (e.symm a)
    · simpa [U,h,ref,D,opToCalibratedAffine] using hBu (e.symm a)
    · simp [U,h]
  have hStd := point_module_standard hO
  have hCovers : h4c2c_chartsCoverSky O 0 ref U := by
    intro a b q
    obtain ⟨g,hg,h1,h2,hV⟩ := hCov a b q
    obtain ⟨J,hL⟩ := C.lift g 0 hg
    rw [hx] at hL
    let τ := O.modPatch (C.index g)
    let w := p1p1Coord (a,b) τ q
    have hpt : (w,(1 : ℂ)) ∈ h1SymbolCone (C.V g) := ⟨hV,one_ne_zero⟩
    have hIn := (hL.2.2.2.2.2.2 _ hpt).1
    refine ⟨e g,?_,?_,?_,?_⟩
    · simpa [ref] using h1
    · simpa [ref] using h2
    · simpa [ref] using hIn
    · have hw : rootInWindow τ ((fun q : ℂ × ℂ => (![q.1,q.2] : H3ModQ)) ⁻¹' C.V g)
          τ.1 τ.2 w := by
        refine ⟨⟨fun hn => (hn rfl).elim,fun hn => (hn rfl).elim⟩,?_⟩
        change (![ (p1p1Coord τ τ w).1,(p1p1Coord τ τ w).2 ] : H3ModQ) ∈ C.V g
        have hself : p1p1Coord τ τ w = w := by simp [p1p1Coord,p1FactorCoord]
        rw [hself]
        exact hV
      have hc := (hWindow g τ.1 τ.2 w hIn).2 hw
      simpa [ref,U,hg,D,opToCalibratedAffine] using hc
  obtain ⟨R⟩ := hChoice Lam ι n O ref U hO hUo hUU hCovers
  have hNear := root_refinement_at R.finite
  have hStdR := point_module_standard R.independent
  have hCq (a : Fin n) (q : H3ModQ) (hq : ((q 0,q 1),(1 : ℂ)) ∈ R.object.modDom 0 a) :
      0 ∈ C.X (e.symm a) ∧ q ∈ C.V (e.symm a) := by
    let y := (q 0,q 1)
    let τ := O.modPatch (ref a)
    have hPatch : R.object.modPatch a = τ := (R.finite.1 a).1
    have hin := ((hStdR.2.1 a y 1).mp hq).2
    rw [hPatch] at hin
    let Qr := R.object.Q 0 τ.1 τ.2 y
    let Qo := O.Q 0 τ.1 τ.2 y
    let yr := atlasCoord R.object.phiY Qr a
    have hSame : AtlasSame O.OY O.phiY (ref a,yr) Qo :=
      (hNear.self_of_nhds.1 τ.1 τ.2 y).2 a hin |>.1
    have hrAt : IsHoloAtlas 5 R.object.UY R.object.OY R.object.phiY :=
      R.independent.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hz : yr ∈ U a := by
      rw [← R.chart]
      exact (hrAt.2.1 a Qr.1).2 (hrAt.2.2.2.2.1 Qr.1 a hin)
    have hAt : IsHoloAtlas 5 O.UY O.OY O.phiY := hD.1.1
    have hiO : AtlasInChart O.OY Qo (ref a) := by
      simpa [AtlasInChart,Qo,hSame.2] using hAt.2.2.2.2.1 (ref a) Qo.1 hSame.1
    have heq : atlasCoord O.phiY Qo (ref a) = yr := by
      simpa [atlasCoord,hSame.2] using hAt.2.2.2.2.2.1 (ref a) Qo.1 yr hSame.1
    have ha : 0 ∈ C.X (e.symm a) := by
      by_contra hn
      simp [U,hn] at hz
    have hInB : atlasCoord D.phi (D.Q 0 τ.1 τ.2 y) (C.index (e.symm a)) ∈ B (e.symm a) := by
      change atlasCoord O.phiY Qo (ref a) ∈ _
      rw [heq]
      simpa [U,ha] using hz
    have hWin := (hWindow (e.symm a) τ.1 τ.2 y hiO).1 hInB
    have heta : (![q 0,q 1] : H3ModQ) = q := by
      funext k
      fin_cases k <;> rfl
    have h := hWin.2
    change (![ (p1p1Coord τ τ y).1, (p1p1Coord τ τ y).2 ] : H3ModQ) ∈ C.V (e.symm a) at h
    exact ⟨ha,by simpa [p1p1Coord,p1FactorCoord,y,heta] using h⟩
  let keepOld := fun s i q => ∃ g, C.index g = i ∧ s ∈ C.X g ∧ q ∈ C.V g
  let C' : H1SlitProjectiveCalibrationAtlasV1 (α := α) (fun _ : MPt => O) x keepOld :=
    { C with cover := fun _ _ _ h => h }
  let keep := fun a (q : H3ModQ) => ((q 0,q 1),(1 : ℂ)) ∈ R.object.modDom 0 a
  have hKeep (a : Fin n) (q : H3ModQ) (hq : keep a q) :
      ((q 0,q 1),(1 : ℂ)) ∈ R.object.modDom 0 a ∧ keepOld 0 (ref a) q :=
    ⟨hq,e.symm a,rfl,(hCq a q hq).1,(hCq a q hq).2⟩
  have hNearX : h4IsOpRefinementNear O R.object ref (x 0) := hx.symm ▸ hNear
  have hStdX : OpIsLocallyStandardModuleAtV2 O (x 0) := hx.symm ▸ hStd
  have hStdRX : OpIsLocallyStandardModuleAtV2 R.object (x 0) := hx.symm ▸ hStdR
  have hKX (a : Fin n) (q : H3ModQ) (hq : keep a q) :
      ((q 0,q 1),(1 : ℂ)) ∈ R.object.modDom (x 0) a ∧ keepOld 0 (ref a) q := by
    rw [hx]
    exact hKeep a q hq
  obtain ⟨γ,fp,N,old,hi,hs,hV,hX,hStdE,hFlat,hLine,hSquare,hBase,hSky,hCone,hGerm⟩ :=
    hSlice (E := MPt) (fun _ => O) x C' 0 R.object ref keep hD.1.1 R.finite
      hNearX hStdX hStdRX (fun a => R.independent.1.1 a) hKX
  let _ : Fintype γ := fp
  obtain ⟨A,hAi,hAX,hAV,hAst,hAflat,hAL,hRead⟩ := root_const_slice_transport hx N
  refine ⟨n,ref,U,R,γ,fp,A,old,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a
    rw [hAi,hAV,hV a]
    exact ⟨hi a,hs a,inter_subset_left⟩
  · rw [hAX]
    exact hX
  · intro a s q
    rw [(hAL a).1,(hAL a).2.1]
    exact ⟨hLine a s q,hSquare a s q⟩
  · intro a s
    constructor
    · rw [hAst]
      exact hStdE a s
    · rw [(hAL a).2.2]
      exact hBase a s
  · rw [hAflat]
    exact funext hFlat
  · intro a q
    simpa only [hx] using hSky a q
  · simpa only [hx] using hCone
  · intro g s hsA p hpA
    obtain ⟨hsN,hpN,e₁,h₁⟩ := hRead g s hsA p hpA
    obtain ⟨e₂,h₂,_,_⟩ := hGerm g s hsN p hpN
    have hpc : p ∈ h1SymbolCone (C.V (old g)) := by
      have h := hpN.1
      change h1ProjectiveAngleV1 p ∈ N.V g at h
      rw [hV g] at h
      exact ⟨h.1,hpN.2⟩
    refine ⟨hs g,hpc,e₁.trans e₂,fun v => ?_⟩
    exact (h₁ v).trans (h₂ (e₁ v))

end ProjectiveTwistorEinsteinGerms.Cards

end
