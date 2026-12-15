module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_same_paired_operators_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_sky_module_patch_parent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_exact_chosen_operator_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_tagged_operator_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_full_phase_composition_parents_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_paired_contact_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_paired_phase_overlaps_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_full_domain_operator_map_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_fixed_roundtrip_full_phase_comparison_unit_v1
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

private lemma ar_atlasSame_symm {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma ar_atlasSame_trans {ι : Type} {U O φ} (hAt : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have hcoc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h₁.1 (by rw [h₁.2]; exact h₂.1)
  exact ⟨hcoc.1, hcoc.2.symm.trans (by rw [h₁.2]; exact h₂.2)⟩


private lemma reconstruct_on_one (x : P9Pt) :
    f1PhaseToContact (f1ContactToPhase x 1) = x := by
  funext i
  fin_cases i <;> simp [f1PhaseToContact,f1ContactToPhase]

private lemma trans_exact_refinement_v2
    {Lam : ℂ} {ι α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {J : IndependentOperatorTuple α} {R : IndependentOperatorTuple β}
    {old : α → ι} {ref : β → α}
    (hJ : IsCalibratedAffineObject Lam (opToCalibratedAffine J))
    (h1 : IsOpFiniteRefinementV2 O J old) (h2 : IsOpFiniteRefinementV2 J R ref)
    (hOp : ∀ a b, R.phiOp a b = O.phiOp (old (ref a)) (old (ref b)))
    (hAct : ∀ x a, R.modAct x a = O.modAct x (old (ref a)))
    (hTau : ∀ x a b, R.tauMod x a b = O.tauMod x (old (ref a)) (old (ref b))) :
    IsOpFiniteRefinementV2 O R (old ∘ ref) := by
  obtain ⟨u1,o1,t1,q1,s1,p1,c1,a1,v1,_,a31,m1,r1,sq1,b1,f1,e1,β1,l1,cf1⟩ := h1
  obtain ⟨u2,o2,t2,q2,s2,p2,c2,a2,v2,_,a32,m2,r2,sq2,b2,f2,e2,β2,l2,cf2⟩ := h2
  have hSky : ∀ᶠ x in 𝓝 (0 : MPt), ∀ (s t : Bool) (z : ℂ × ℂ),
      (∃ a : β, AtlasInChart R.OY (R.Q x s t z) a ∧
        AtlasSame O.OY O.phiY (old (ref a), atlasCoord R.phiY (R.Q x s t z) a) (O.Q x s t z)) ∧
      ∀ a : β, AtlasInChart R.OY (R.Q x s t z) a →
        AtlasSame O.OY O.phiY (old (ref a), atlasCoord R.phiY (R.Q x s t z) a) (O.Q x s t z) ∧
        R.tau x s t z a = O.tau x s t z (old (ref a)) := by
    filter_upwards [s1,s2] with x hs1 hs2
    intro s t z
    have hRel : ∀ a, AtlasInChart R.OY (R.Q x s t z) a →
        AtlasSame O.OY O.phiY (old (ref a), atlasCoord R.phiY (R.Q x s t z) a) (O.Q x s t z) ∧
        R.tau x s t z a = O.tau x s t z (old (ref a)) := by
      intro a ha
      obtain ⟨hA,hτ1⟩ := (hs2 s t z).2 a ha
      have hB := ar_atlasSame_symm hJ.1.1 hA
      obtain ⟨hC,hτ2⟩ := (hs1 s t z).2 (ref a) hB.1
      have hY : atlasCoord J.phiY (J.Q x s t z) (ref a) = atlasCoord R.phiY (R.Q x s t z) a := hB.2
      rw [hY] at hC
      exact ⟨hC,hτ1.trans hτ2⟩
    obtain ⟨a,ha,_⟩ := (hs2 s t z).1
    exact ⟨⟨a,ha,(hRel a ha).1⟩,hRel⟩
  refine ⟨?_,?_,?_,?_,hSky,p2,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    e2.trans e1, β2.trans β1,l2.trans l1,cf2.trans cf1⟩
  · intro a
    exact ⟨(u2 a).1.trans (u1 (ref a)).1,(u2 a).2.1.trans (u1 (ref a)).2.1,
      (u2 a).2.2.trans (u1 (ref a)).2.2⟩
  · intro a b
    exact ⟨(o2 a b).1.trans (o1 (ref a) (ref b)).1,(o2 a b).2.trans (o1 (ref a) (ref b)).2⟩
  · intro a b c
    exact (t2 a b c).trans (t1 (ref a) (ref b) (ref c))
  · intro a b c d
    exact (q2 a b c d).trans (q1 (ref a) (ref b) (ref c) (ref d))
  · intro a b x hx
    obtain ⟨hp,hc,hs⟩ := c2 a b x hx
    obtain ⟨hp',hc',hs'⟩ := c1 (ref a) (ref b) x ((o2 a b).1 hx)
    exact ⟨hp.trans hp',hc.trans hc',hs.trans hs'⟩
  · intro a x hx
    exact (a2 a x hx).trans (a1 (ref a) x ((u2 a).2.1 hx))
  · intro a b d q hq
    exact (v2 a b d q hq).trans (v1 (ref a) (ref b) d q ((o2 a b).2 hq))
  · intro a b V W m A _ _ _ _ _ _ _ _
    rw [hOp a b]
    exact fun _ _ _ => rfl
  · intro a b c d q hq
    exact (a32 a b c d q hq).trans (a31 (ref a) (ref b) (ref c) d q (t2 a b c hq))
  · filter_upwards [m1,m2] with x hm1 hm2
    refine ⟨fun a => (hm2.1 a).trans (hm1.1 (ref a)),?_,?_,?_⟩
    · intro a U W m d P v _ _ _
      rw [hAct x a]
      exact fun _ _ _ => rfl
    · intro a b Ws Wt d v _ _
      rw [hTau x a b]
      exact fun _ _ _ => rfl
    · intro a q
      exact (hm2.2.2.2 a q).trans (hm1.2.2.2 (ref a) q)
  · intro a b x s t z
    exact (r2 a b x s t z).trans (r1 (ref a) (ref b) x s t z)
  · intro a b x s t z
    exact (sq2 a b x s t z).trans (sq1 (ref a) (ref b) x s t z)
  · intro a b x
    exact (b2 a b x).trans (b1 (ref a) (ref b) x)
  · intro a b x s t z
    exact (f2 a b x s t z).trans (f1 (ref a) (ref b) x s t z)

private lemma physical_identity_from_same_fixed_frame {ι κ ν : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ} {F : CalibratedAffineTuple ν}
    {rho : ℝ} {E : Point → Matrix Index Index ℂ} {phi psi : Point → Point}
    {h : CalibratedAffineHom ι κ}
    (hh : IsCalibratedAffinePhysicalArrow C D rho E phi psi h 1)
    (hFixed : IsCalibratedAffineComparison C D h)
    (hId : IsCalibratedAffineComparison F F (idCalibratedAffineHom F)) :
    IsCalibratedAffinePhysicalArrow F F rho E phi psi (idCalibratedAffineHom F) 1 := by
  obtain ⟨_,hRad,hHit,hDiff,_⟩ := hh
  rw [hFixed.2.1] at hRad hHit hDiff
  have hq := hFixed.2.2.1.unique hDiff
  have hDeriv := hId.2.2.1
  rw [hq] at hDeriv
  exact ⟨hId.1,hRad,hHit,hDeriv,hId.2.2.2⟩

theorem S_h_4c2c_fixed_roundtrip_same_paired_operators_v1_v1
    (hRec : T_5_7_affine_recognition_v1)
    (hPatch : T_h_4c2c_fixed_sky_module_patch_parent_v1)
    (hRestrict : T_h_4c2c_exact_chosen_operator_restriction_v1)
    (hTagged : T_h_4c2c_fixed_roundtrip_tagged_operator_atlas_v1)
    (hFull : T_h_4c2c_fixed_roundtrip_full_phase_composition_parents_v1)
    (hPaired : T_h_4c2c_fixed_roundtrip_paired_contact_atlas_v1)
    (hOver : T_h_4c2c_fixed_roundtrip_paired_phase_overlaps_v1)
    (hOper : T_h_4c2c_fixed_roundtrip_full_domain_operator_map_v1)
    (hUnit : T_h_4c2c_fixed_roundtrip_full_phase_comparison_unit_v1) :
    T_h_4c2c_fixed_roundtrip_same_paired_operators_v1 := by
  classical
  intro Lam m n O I rho E phi psi h g k l T G P Q C D hO hI hh hg hT hG hCalh hCalg hId hId' h0 g0 W Z hW hZ
    Φ Ψ A B X Y hPair
  have hCalO : IsCalibratedAffineObject Lam C := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCalI : IsCalibratedAffineObject Lam D := hI.2.2.2.2.2.2.2.2.2.2.2.2.1
  choose Patch hV using (fun j => hPatch D hCalI j (I.modPatch j))
  choose PatchO hVO using (fun i => hPatch C hCalO i (O.modPatch i))
  let tag := (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)).symm
  let o0 := fun a => (tag a).1
  let m0 := fun a => (tag a).2
  let U0 := fun a => {y : P9Pt | f1ContactToPhase y 1 ∈ X (o0 a) (m0 a) ∧
    f1PhaseToContact (Ψ (m0 a) (o0 a) (f1ContactToPhase y 1)) ∈ Patch (m0 a)}
  let L := fun W : Set P9Pt => {q ∈ f1ConicSector | f1PhaseToContact q ∈ W}
  have hParents : ∀ b c, IsOpen (X b c) ∧ f1IsConic (X b c) ∧ X b c ⊆ opCompDtgt I O g c b ∧
      Y b c ⊆ opCompDtgt O I h b c ∧ MapsTo (Ψ c b) (X b c) (Y b c) ∧
      ∀ q ∈ X b c, Φ b c (Ψ c b q) = q := fun b c => by
    obtain ⟨hX,hXc,hXd,_,_,hYd,hMap,_,hEq,_⟩ := hPair b c
    exact ⟨hX,hXc,hXd,hYd,hMap,hEq⟩
  have hPatchI : ∀ j, IsOpen (Patch j) ∧
      ∀ (s t : Bool) (z : ℂ × ℂ), AtlasInChart I.OY (I.Q 0 s t z) j →
        (atlasCoord I.phiY (I.Q 0 s t z) j ∈ Patch j ↔
          (s ≠ (I.modPatch j).1 → z.1 ≠ 0) ∧ (t ≠ (I.modPatch j).2 → z.2 ≠ 0)) :=
    fun j => ⟨(hV j).1,(hV j).2.2⟩
  obtain ⟨J0,hTag0,_,_,_,_,_,_,hJPatch0⟩ :=
    hTagged hO hI hh hg hCalh hCalg hId h0 g0 W Z hW hZ hParents Patch hPatchI
  have hChart (a : Fin (m * n)) : J0.object.UY a = U0 a :=
    congrFun J0.chart a
  let U := fun a => U0 a ∩ PatchO (o0 a)
  have hCalJ0 : IsCalibratedAffineObject Lam (opToCalibratedAffine J0.object) :=
    J0.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hCov : h4c2c_chartsCoverSky O 0 o0 U := by
    intro s t z
    obtain ⟨V,hV0,_,hMod,_⟩ := J0.independent.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨a,h1,h2,hja⟩ := (hMod 0 (mem_of_mem_nhds hV0)).2.2.2.1 s t z
    have hPatchEq : J0.object.modPatch a = O.modPatch (o0 a) := (J0.finite.1 a).1
    rw [hPatchEq] at h1 h2 hja
    let τ := O.modPatch (o0 a)
    let w := p1p1Coord (s,t) τ z
    let x := atlasCoord J0.object.phiY (J0.object.Q 0 τ.1 τ.2 w) a
    let p := O.Q 0 τ.1 τ.2 w
    have ha := (J0.finite.2.2.2.2.1.self_of_nhds τ.1 τ.2 w).2 a hja
    have ha' : AtlasSame O.OY O.phiY p (o0 a,x) := ar_atlasSame_symm hCalO.1.1 ha.1
    have hc : atlasCoord O.phiY p (o0 a) = x := ha'.2
    have hx : x ∈ U0 a := by
      rw [← hChart a]
      exact (hCalJ0.1.1.2.1 a _).2 (hCalJ0.1.1.2.2.2.2.1 _ _ hja)
    refine ⟨a,h1,h2,ha'.1,?_⟩
    change atlasCoord O.phiY p (o0 a) ∈ U a
    exact ⟨hc.symm ▸ hx,((hVO (o0 a)).2.2 τ.1 τ.2 w ha'.1).2
      ⟨fun hn => (hn rfl).elim,fun hn => (hn rfl).elim⟩⟩
  obtain ⟨J,hJY,_,_,_,hJC,hJO,hJA,hJM,hJT⟩ := hRestrict Lam (Fin m) (m * n) O o0 U hO
    (fun a => by
      have ho : IsOpen (U0 a) := by
        rw [← hChart a]
        exact hCalJ0.1.1.1 a
      exact ho.inter (hVO (o0 a)).1)
    (fun a x hx => (hVO (o0 a)).2.1 hx.2) hCov
  have hTagSub : ∀ a, L (J.object.UY a) ⊆ L (J0.object.UY a) := by
    intro a q hq
    refine ⟨hq.1,?_⟩
    have hx := hq.2
    rw [J.chart] at hx
    rw [hChart a]
    exact hx.1
  have hTag : ∀ a, L (J.object.UY a) ⊆ X (o0 a) (m0 a) :=
    fun a => (hTagSub a).trans (hTag0 a)
  have hJPatch : ∀ a, MapsTo (fun q => f1PhaseToContact (Ψ (m0 a) (o0 a) q))
      (L (J.object.UY a)) (Patch (m0 a)) :=
    fun a q hq => ((hJPatch0 a).2 q (hTagSub a hq)).2
  obtain ⟨p,r,center,rad,RR,hBalls,hRY,hRU,hR2,hR3,hR4,hRC,hRO,hRA,hRM,hRT,hRX,hMixed,hQuad⟩ :=
    hFull hO hI hh hg hCalh hCalg hId h0 g0 W Z hW hZ hParents o0 m0 U J hTag
  let R := RR.object
  let ob := o0 ∘ r
  let mb := m0 ∘ r
  have hR := RR.independent
  have hRChart (a : Fin p) : R.UY a = Metric.ball (center a) (rad a) := congrFun RR.chart a
  have hJChart (a : Fin (m * n)) : J.object.UY a = U a := congrFun J.chart a
  have hRUJ : ∀ a, R.UY a ⊆ J.object.UY (r a) := fun a => (RR.finite.1 a).2.1
  have hRL : ∀ a, L (R.UY a) ⊆ X (ob a) (mb a) := fun a q hq =>
    hTag (r a) ⟨hq.1,hRUJ a hq.2⟩
  have hPatchR : ∀ a, MapsTo (fun q => f1PhaseToContact (Ψ (mb a) (ob a) q))
      (L (R.UY a)) (Patch (mb a)) := fun a q hq => hJPatch (r a) ⟨hq.1,hRUJ a hq.2⟩
  have hRead : ∀ s t z a, AtlasInChart R.OY (R.Q 0 s t z) a →
      AtlasSame O.OY O.phiY (O.Q 0 s t z) (ob a,atlasCoord R.phiY (R.Q 0 s t z) a) := by
    intro s t z a ha
    have hCJ : IsCalibratedAffineObject Lam (opToCalibratedAffine J.object) :=
      J.independent.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h1 := (RR.finite.2.2.2.2.1.self_of_nhds s t z).2 a ha
    have hj := ar_atlasSame_symm hCJ.1.1 h1.1
    have h2 := (J.finite.2.2.2.2.1.self_of_nhds s t z).2 (r a) hj.1
    have he : atlasCoord J.object.phiY (J.object.Q 0 s t z) (r a) =
        atlasCoord R.phiY (R.Q 0 s t z) a := hj.2
    have hr' := ar_atlasSame_symm hCalO.1.1 h2.1
    rw [he] at hr'
    exact hr'
  have hPairGeom : ∀ b c, IsOpen (X b c) ∧ f1IsConic (X b c) ∧ X b c ⊆ opCompDtgt I O g c b ∧
      IsOpen (Y b c) ∧ f1IsConic (Y b c) ∧ Y b c ⊆ opCompDtgt O I h b c ∧
      MapsTo (Ψ c b) (X b c) (Y b c) ∧ MapsTo (Φ b c) (Y b c) (X b c) ∧
      (∀ q ∈ X b c, Φ b c (Ψ c b q) = q) ∧ (∀ q ∈ Y b c, Ψ c b (Φ b c q) = q) := by
    intro b c
    have ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_,_⟩ := hPair b c
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  obtain ⟨SS,_,hMaps,hSY,hS2exact,hS3exact,hS4exact,hSC,hSO,hSA,hSM,hST⟩ :=
    hPaired hO hI hh hg hCalh hCalg hId hId' h0 g0 W Z hW hZ hPairGeom Patch hPatchI
      R ob mb hR hRead (fun a => ⟨hRL a,hPatchR a⟩)
  let S := SS.object
  have hS := SS.independent
  have hRCal : IsCalibratedAffineObject Lam (opToCalibratedAffine R) :=
    hR.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hSCal : IsCalibratedAffineObject Lam (opToCalibratedAffine S) :=
    hS.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hROld : ∀ a b, R.OY a b = {x ∈ O.OY (ob a) (ob b) |
      x ∈ R.UY a ∧ O.phiY (ob a) (ob b) x ∈ R.UY b} ∧ R.phiY a b = O.phiY (ob a) (ob b) := by
    intro a b
    refine ⟨?_,(RR.phi a b).trans (J.phi (r a) (r b))⟩
    rw [hRY a b,RR.chart,J.phi (r a) (r b),hJY (r a) (r b)]
    ext x
    constructor
    · exact fun hq => ⟨hq.1.1,hq.2⟩
    · intro hq
      have ha := hRUJ a
      have hb := hRUJ b
      rw [hRChart a,hJChart (r a)] at ha
      rw [hRChart b,hJChart (r b)] at hb
      exact ⟨⟨hq.1,ha hq.2.1,hb hq.2.2⟩,hq.2⟩
  have hSOld : ∀ a b, S.OY a b = {y ∈ I.OY (mb a) (mb b) |
      y ∈ S.UY a ∧ I.phiY (mb a) (mb b) y ∈ S.UY b} ∧ S.phiY a b = I.phiY (mb a) (mb b) := by
    intro a b
    refine ⟨?_,SS.phi a b⟩
    rw [SS.chart]
    exact hSY a b
  have hRBall : ∀ a, L (R.UY a) ⊆ L (Metric.closedBall (center a) (rad a)) := fun a q hq =>
    ⟨hq.1,Metric.ball_subset_closedBall (by have hx : f1PhaseToContact q ∈ R.UY a := hq.2; rwa [← hRChart a])⟩
  have hSelf : ∀ a, (R.OY a a).Nonempty := by
    intro a
    have hd : R.OY a a = R.UY a := (hRCal.1.1.2.2.1 a).1
    rw [hd,hRChart a]
    exact ⟨center a,Metric.mem_ball_self (hBalls a).1⟩
  have hDouble : ∀ a b, (R.OY a b).Nonempty → MapsTo (Ψ (mb a) (ob a)) (L (R.UY a))
      (I.OOp (mb a) (mb b)) := by
    intro a b hb q hq
    have hz := (hMixed a b a a a a hb (hSelf a) (hSelf a) (hSelf a) (hSelf a)).2.1 (hRBall a hq)
    exact (hI.1.2.2.1 (mb a) (mb b) (mb a)).2.2.1 hz.1.1.1
  have hTriple : ∀ a b c, (R.OY a b).Nonempty → (R.OY a c).Nonempty →
      MapsTo (Ψ (mb a) (ob a)) (L (R.UY a)) (I.O3Op (mb a) (mb b) (mb c)) := by
    intro a b c hb hc q hq
    exact ((hMixed a b c a a a hb hc (hSelf a) (hSelf a) (hSelf a)).2.1 (hRBall a hq)).1.1.1
  obtain ⟨_,hRel,hS2,hS3,hS4⟩ := hOver R S ob mb hO hI hR hS hh hg
    (fun a => ⟨(hMaps a).1,(hMaps a).2.1,(hMaps a).2.2.1,(hMaps a).2.2.2.1,(hMaps a).2.2.2.2.2⟩)
    hROld hSOld hS2exact hS3exact hS4exact hDouble hTriple
    (fun a b c d hb hc hd q hq => hQuad a b c d hb hc hd (hRBall a hq))
  have activeR : ∀ a b, (S.OY a b).Nonempty → (R.OY a b).Nonempty := by
    rintro a b ⟨y,hy⟩
    let z := S.phiY a b y
    have hq : f1ContactToPhase y 1 ∈ L (S.UY a) := ⟨one_ne_zero,by rw [reconstruct_on_one]; exact (hSCal.1.1.2.1 a b).2 hy⟩
    have hz : f1ContactToPhase z 1 ∈ L (S.UY b) := ⟨one_ne_zero,by
      rw [reconstruct_on_one]
      exact (hSCal.1.1.2.1 b a).2 (hSCal.1.1.2.2.2.2.1 _ _ hy)⟩
    have hb : AtlasSame S.OY S.phiY (a,f1PhaseToContact (f1ContactToPhase y 1))
        (b,f1PhaseToContact (f1ContactToPhase z 1)) := by
      simp only [reconstruct_on_one]
      exact ⟨hy,rfl⟩
    exact ⟨_,(hRel a b _ _ hq hz hb).1⟩
  have hRY2 : ∀ a b, R.OOp a b = L (R.OY a b) := hR2
  have hRY3 : ∀ a b c, R.O3Op a b c = L (R.OY a b ∩ R.OY a c) := hR3
  have hRY4 : ∀ a b c d, R.O4Op a b c d = L (R.OY a b ∩ R.OY a c ∩ R.OY a d) := hR4
  have hUO : ∀ a, R.UOp a ⊆ O.UOp (ob a) := fun a =>
    ((RR.finite.1 a).2.2).trans (J.finite.1 (r a)).2.2
  have hUI : ∀ a, S.UOp a ⊆ I.UOp (mb a) := fun a => (SS.finite.1 a).2.2
  have hPhiR : ∀ a b, R.phiY a b = O.phiY (ob a) (ob b) ∧ R.cY a b = O.cY (ob a) (ob b) :=
    fun a b => ⟨(hROld a b).2,(hRC a b).1.trans (hJC (r a) (r b)).1⟩
  have hPhiS : ∀ a b, S.phiY a b = I.phiY (mb a) (mb b) ∧ S.cY a b = I.cY (mb a) (mb b) :=
    fun a b => ⟨(hSOld a b).2,(hSC a b).1⟩
  have hPhiROp := fun a b => (hRO a b).trans (hJO (r a) (r b))
  have hRguard : ∀ a b q, q ∈ R.OOp b a → q ∈ X (ob b) (mb b) ∧
      Ψ (mb b) (ob b) q ∈ I.O3Op (mb b) (mb b) (mb b) ∩ opCompDov O I h (ob b) (ob a) (mb b) (mb b) := by
    intro a b q hq
    have hr : q ∈ L (R.OY b a) := hRY2 b a ▸ hq
    have hU : q ∈ L (R.UY b) := ⟨hr.1,(hRCal.1.1.2.1 b a).2 hr.2⟩
    have hGd := (hMixed b b b b a a (hSelf b) (hSelf b) (hSelf b) ⟨_,hr.2⟩ ⟨_,hr.2⟩).2.1 (hRBall b hU)
    exact ⟨hRL b hU,hGd.1.1.1,hGd.1.1.2⟩
  have hSguard : ∀ a b q, q ∈ S.OOp b a → q ∈ Y (ob b) (mb b) ∧
      Φ (ob b) (mb b) q ∈ O.O3Op (ob b) (ob b) (ob b) ∩ opCompDov I O g (mb b) (mb a) (ob b) (ob b) := by
    intro a b q hq
    have hEq : S.OOp b a = L (S.OY b a) := hS2 b a
    have hr : q ∈ L (S.OY b a) := by rwa [hEq] at hq
    have hU : q ∈ L (S.UY b) := ⟨hr.1,(hSCal.1.1.2.1 b a).2 hr.2⟩
    have hGq : Φ (ob b) (mb b) q ∈ L (R.UY b) := (hMaps b).2.2.2.1 hU
    have hx := hRL b hGq
    have hY : Ψ (mb b) (ob b) (Φ (ob b) (mb b) q) ∈ Y (ob b) (mb b) :=
      (hPair (ob b) (mb b)).2.2.2.2.2.2.1 hx
    have hEqInv : Ψ (mb b) (ob b) (Φ (ob b) (mb b) q) = q := (hMaps b).2.2.2.2.2 q hU
    rw [hEqInv] at hY
    have hb := activeR b a ⟨_,hr.2⟩
    have hGd := (hMixed b b b b a a (hSelf b) (hSelf b) (hSelf b) hb hb).2.2 (hRBall b hGq)
    exact ⟨hY,hGd.1.1.1,hGd.1.1.2⟩
  have hIdR := physical_identity_from_same_fixed_frame hh.1 hCalh (hRec.2.1.1 Lam (Fin p) _ hRCal)
  have hIdS := physical_identity_from_same_fixed_frame hh.1 hCalh (hRec.2.1.1 Lam (Fin p) _ hSCal)
  have hKR := hOper R ob mb hO hI hR hh hg hIdR hUO hPhiR hRY2 hRY3 hRY4
    (fun a b q hq => by
      have hr := hRguard a b q hq
      have hp := hPair (ob b) (mb b)
      exact ⟨hp.2.2.1 hr.1,hr.2.2,hp.2.2.2.2.2.2.2.2.1 q hr.1⟩)
  have hKS := hOper S mb ob hI hO hS hg hh hIdS hUI hPhiS hS2 hS3 hS4
    (fun a b q hq => by
      have hr := hSguard a b q hq
      have hp := hPair (ob b) (mb b)
      exact ⟨hp.2.2.2.2.2.1 hr.1,hr.2.2,hp.2.2.2.2.2.2.2.2.2.1 q hr.1⟩)
  have hUR := hUnit R ob mb T X Y P hO hI hR hh hg hT (fun b c => by
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,_⟩ := hPair b c
      exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩)
    hUO (fun a b => ⟨(hPhiR a b).1,(hPhiR a b).2,hPhiROp a b,
      ((RR.finite.2.1 a b).2).trans (J.finite.2.1 (r a) (r b)).2⟩) hRguard
  have hUS := hUnit S mb ob G (fun a b => Y b a) (fun a b => X b a) (fun a b => Q b a)
    hI hO hS hg hh hG (fun a b => by
      obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,_,h12⟩ := hPair b a
      exact ⟨h4,h5,h6,h1,h2,h3,h8,h7,h10,h9,h12⟩)
    hUI (fun a b => ⟨(hPhiS a b).1,(hPhiS a b).2,hSO a b,(SS.finite.2.1 a b).2⟩) hSguard
  have hRefR : IsOpFiniteRefinementV2 O R ob :=
    trans_exact_refinement_v2 J.independent.2.2.2.2.2.2.2.2.2.2.2.2.1 J.finite RR.finite
      hPhiROp (fun x a => (hRM x a).trans (hJM x (r a)))
      (fun x a b => (hRT x a b).trans (hJT x (r a) (r b)))
  have hSafeR : ∀ a s t z, AtlasInChart O.OY (O.Q 0 s t z) (ob a) →
      atlasCoord O.phiY (O.Q 0 s t z) (ob a) ∈ R.UY a →
      (s ≠ (O.modPatch (ob a)).1 → z.1 ≠ 0) ∧ (t ≠ (O.modPatch (ob a)).2 → z.2 ≠ 0) := by
    intro a s t z ha hx
    apply ((hVO (ob a)).2.2 s t z ha).1
    have hParent := hRUJ a hx
    rw [hJChart (r a)] at hParent
    exact hParent.2
  have hSafeS : ∀ a s t z, AtlasInChart I.OY (I.Q 0 s t z) (mb a) →
      atlasCoord I.phiY (I.Q 0 s t z) (mb a) ∈ S.UY a →
      (s ≠ (I.modPatch (mb a)).1 → z.1 ≠ 0) ∧ (t ≠ (I.modPatch (mb a)).2 → z.2 ≠ 0) := by
    intro a s t z ha hy
    apply ((hV (mb a)).2.2 s t z ha).1
    let y := atlasCoord I.phiY (I.Q 0 s t z) (mb a)
    let q := f1ContactToPhase y 1
    have hq : q ∈ L (S.UY a) := ⟨one_ne_zero,by rw [reconstruct_on_one]; exact hy⟩
    have hz := hPatchR a ((hMaps a).2.2.2.1 hq)
    change f1PhaseToContact (Ψ (mb a) (ob a) (Φ (ob a) (mb a) q)) ∈ Patch (mb a) at hz
    have hEq : Ψ (mb a) (ob a) (Φ (ob a) (mb a) q) = q := (hMaps a).2.2.2.2.2 q hq
    rw [hEq] at hz
    rwa [reconstruct_on_one] at hz
  exact ⟨p,R,S,ob,mb,hR,hS,hRefR,SS.finite,hSafeR,hSafeS,fun a => ⟨(hMaps a).2.2.1,(hMaps a).2.2.2.1⟩,
    fun a b => ⟨(RR.finite.1 a).1.trans (J.finite.1 (r a)).1,(SS.finite.1 b).1⟩,
    fun a b => ⟨hPhiROp a b,hSO a b⟩,fun a b c => ⟨(hRA a b c).trans (hJA (r a) (r b) (r c)),hSA a b c⟩,
    fun x a => ⟨(hRM x a).trans (hJM x (r a)),hSM x a⟩,
    fun x a b => ⟨(hRT x a b).trans (hJT x (r a) (r b)),hST x a b⟩,
    (fun a b => ⟨hRY2 a b,hS2 a b,(hROld a b).1,(hSOld a b).1,(hROld a b).2,(hSOld a b).2⟩),
    (fun a b c => ⟨hRY3 a b c,hS3 a b c⟩),(fun a b c d => ⟨hRY4 a b c d,hS4 a b c d⟩),
    hRguard,hSguard,hKR.1,hKS.1,hKR.2.2,hKS.2.2,hUR,hUS⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
