module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_joint_calibrated_refinement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_calibrated_open_refinement_on_given_sky_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_joint_prescribed_sky_frame_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix Classical


set_option maxHeartbeats 1900000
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

theorem S_h_1_joint_calibrated_refinement_v1_v1
    (shrink : T_h_1_calibrated_open_refinement_on_given_sky_v1)
    (fr : T_9_7_joint_prescribed_sky_frame_v1) :
    T_h_1_joint_calibrated_refinement_v1 := by
  intro F _ _ A r d V Y C L n ref U K B P I J τ hA hne hd hr hcov hdata hC sky han
  have zer : (0 : ℂ × ℂ) ∈ I := mem_closedBall_self zero_le_one
  have one : ((1,1) : ℂ × ℂ) ∈ I := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    simp
  have hIJ : I ⊆ J := closedBall_subset_ball hr
  have hv (t) (ht : t ∈ P) (a b) (z) (j) (w : ℂ × ℂ)
      (h : P1P1Same a b z (τ j).1 (τ j).2 w) (hw : w ∈ K j) :
      AtlasInChart (C t.1).O ((C t.1).Q t.2 a b z) (ref j) ∧
      atlasCoord (C t.1).phi ((C t.1).Q t.2 a b z) (ref j) ∈ U j := by
    obtain ⟨_,hV,_,hK,hy⟩ := hdata j
    have hwU := hy t ht hw
    have hp := ((sky t ht).1 a b z (ref j)).mpr ⟨w,hIJ (hK hw),h,hV hwU⟩
    exact ⟨hp,by rw [((sky t ht).2 a b z (ref j) w h hp).2.2]; exact hwU⟩
  have hcore (t) (ht : t ∈ P) (a b z) : ∃ j,
      AtlasInChart (C t.1).O ((C t.1).Q t.2 a b z) (ref j) ∧
      atlasCoord (C t.1).phi ((C t.1).Q t.2 a b z) (ref j) ∈ U j := by
    obtain ⟨c,e,w,h₁,h₂,h⟩ := h4c1_p1p1_unit_rep a b z
    have hw : w ∈ I := by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def]
      exact max_le h₁ h₂
    obtain ⟨j,hj,hm⟩ := hcov (e,c) w hw
    exact ⟨j,hv t ht _ _ _ j w (by simpa [τ,hj] using h) hm⟩
  obtain ⟨jo,_,_⟩ := hcov (false,false) _ zer
  have : Nonempty (Fin n) := ⟨jo⟩
  let Good := fun (s : F) (H : CalibratedAffineTuple (Fin n)) =>
      let X := C s
        ∃ (h_to : CalibratedAffineHom K5Chart (Fin n))
          (h_from : CalibratedAffineHom (Fin n) K5Chart),
      IsCalibratedAffineObject (L s) H ∧
      h4IsDarbouxCalibratedAffine H ∧
      H.U = U ∧
      (∀ a b, H.O a b = {y ∈ X.O (ref a) (ref b) | y ∈ U a ∧ X.phi (ref a) (ref b) y ∈ U b}) ∧
      (∀ a b, H.phi a b = X.phi (ref a) (ref b)) ∧
      (∀ a, H.alpha a = X.alpha (ref a)) ∧
      (∀ a b, H.c a b = X.c (ref a) (ref b)) ∧
      (∀ a b, H.a a b = X.a (ref a) (ref b)) ∧
      (∀ x ab1 ab2 z a, H.tau x ab1 ab2 z a = X.tau x ab1 ab2 z (ref a)) ∧
      H.e0 = X.e0 ∧ H.beta0 = X.beta0 ∧
      (∀ a b, IsAtlasHolOn H.O H.phi (B ×ˢ Set.univ)
        (fun y : MPt × (ℂ × ℂ) => H.Q y.1 a b y.2)) ∧
      (∀ x ∈ B, IsSkyAt H.O H.phi H.alpha H.c H.Q x) ∧
      (∀ x ∈ B, ∀ (a b : Bool) (z : ℂ × ℂ) (i : Fin n),
        AtlasInChart H.O (H.Q x a b z) i →
        AtlasInChart X.O (X.Q x a b z) (ref i) ∧
        atlasCoord H.phi (H.Q x a b z) i = atlasCoord X.phi (X.Q x a b z) (ref i)) ∧
      (∀ x ∈ B, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        (∃ a : Fin n, AtlasInChart H.O (H.Q x ab1 ab2 z) a ∧
          AtlasSame X.O X.phi (ref a, atlasCoord H.phi (H.Q x ab1 ab2 z) a) (X.Q x ab1 ab2 z)) ∧
        (∀ a : Fin n, AtlasInChart H.O (H.Q x ab1 ab2 z) a →
          AtlasSame X.O X.phi (ref a, atlasCoord H.phi (H.Q x ab1 ab2 z) a) (X.Q x ab1 ab2 z)) ∧
        (∀ a : Fin n, AtlasInChart H.O (H.Q x ab1 ab2 z) a ↔
          AtlasInChart X.O (X.Q x ab1 ab2 z) (ref a) ∧
            atlasCoord X.phi (X.Q x ab1 ab2 z) (ref a) ∈ U a)) ∧
      h_to.base = id ∧ h_from.base = id ∧
      (∀ i, h_to.Vsrc i = {y ∈ X.U i | ∃ a : Fin n, y ∈ X.O i (ref a) ∧ X.phi i (ref a) y ∈ U a}) ∧
      (∀ i a y, h_to.unit i a y = X.c i (ref a) y ∧ h_to.shift i a y = X.a i (ref a) y) ∧
      (∀ (p : K5Chart × P9Pt) (q : Fin n × P9Pt),
        AtlasMapsTo X.O X.phi H.O H.phi h_to.Vsrc h_to.f p q ↔
          ∃ a y, y ∈ U a ∧ AtlasSame X.O X.phi p (ref a, y) ∧ AtlasSame H.O H.phi (a, y) q) ∧
      IsCalibratedAffineComparison X H h_to ∧
      IsCalibratedAffineComparison H X h_from ∧
      CalibratedAffineComparisonGermEq X X
        (h4CompAffHom H h_to h_from) (idCalibratedAffineHom X) ∧
      CalibratedAffineComparisonGermEq H H
        (h4CompAffHom X h_from h_to) (idCalibratedAffineHom H)
  have good (s : F) (hs : s ∈ A) : ∃ H, Good s H := by
    obtain ⟨hc,hdar,hu,hhol,hsk⟩ := hC s hs
    obtain ⟨Z,f,g,ho,hdd,hother⟩ := shrink (C s) ref U B hc (fun j => (hdata j).1)
      (fun j => by rw [hu]; exact (hdata j).2.1) (ball_mem_nhds 0 hd) isOpen_ball
      hhol hsk (fun x hx => hcore (s,x) ⟨hs,hx⟩)
    exact ⟨Z,f,g,ho,hdd hdar,hother⟩
  have : Nonempty (CalibratedAffineTuple (Fin n)) := ⟨(good hne.some hne.some_mem).choose⟩
  choose! Z hZ using good
  have he (t) (ht : t ∈ P) (b e q j) :
      (AtlasInChart (Z t.1).O ((Z t.1).Q t.2 b e q) j ↔
        AtlasInChart (C t.1).O ((C t.1).Q t.2 b e q) (ref j) ∧
          atlasCoord (C t.1).phi ((C t.1).Q t.2 b e q) (ref j) ∈ U j) ∧
      (AtlasInChart (Z t.1).O ((Z t.1).Q t.2 b e q) j →
        atlasCoord (Z t.1).phi ((Z t.1).Q t.2 b e q) j =
          atlasCoord (C t.1).phi ((C t.1).Q t.2 b e q) (ref j)) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h₁,h₂,_⟩ := hZ t.1 ht.1
    exact ⟨(h₂ t.2 ht.2 b e q).2.2 j,fun h => (h₁ t.2 ht.2 b e q j h).2⟩
  have vis : ∀ t ∈ P, ∀ b e q j, let R := Z t.1
        (AtlasInChart R.O (R.Q t.2 b e q) j ↔
          ∃ w ∈ J, P1P1Same b e q (τ j).1 (τ j).2 w ∧ Y (ref j) t w ∈ U j) ∧
        (∀ w, P1P1Same b e q (τ j).1 (τ j).2 w → AtlasInChart R.O (R.Q t.2 b e q) j →
          w ∈ J ∧ Y (ref j) t w ∈ U j ∧ atlasCoord R.phi (R.Q t.2 b e q) j = Y (ref j) t w) := by
    intro t ht b e q j R
    obtain ⟨h₁,h₂⟩ := he t ht b e q j
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro h
      obtain ⟨h',hg⟩ := h₁.mp h
      obtain ⟨w,hw,hr',_⟩ := ((sky t ht).1 b e q (ref j)).mp h'
      exact ⟨w,hw,hr',((sky t ht).2 _ _ _ _ _ hr' h').2.2 ▸ hg⟩
    · rintro ⟨w,hw,hr',hu⟩
      have h' := ((sky t ht).1 b e q (ref j)).mpr ⟨w,hw,hr',(hdata j).2.1 hu⟩
      apply h₁.mpr
      exact ⟨h',by rw [((sky t ht).2 _ _ _ _ _ hr' h').2.2];exact hu⟩
    intro w hr' h
    obtain ⟨h',hg⟩ := h₁.mp h
    obtain ⟨hw,_,eq⟩ := (sky t ht).2 _ _ _ _ _ hr' h'
    exact ⟨hw,eq ▸ hg,(h₂ h).trans eq⟩
  let D := fun b e j => {z : (F × MPt) × (ℂ × ℂ) | z.1 ∈ P ∧
        AtlasInChart (Z z.1.1).O ((Z z.1.1).Q z.1.2 b e z.2) j}
  have hD : ∀ b e j, IsOpen (D b e j) ∧ AnalyticOnNhd ℂ (fun z => atlasCoord (Z z.1.1).phi
        ((Z z.1.1).Q z.1.2 b e z.2) j) (D b e j) := by
    intro b e j
    let X := {z : (F × MPt) × (ℂ × ℂ) | z.1 ∈ P ∧
        AtlasInChart (C z.1.1).O ((C z.1.1).Q z.1.2 b e z.2) (ref j)}
    let f := fun z : (F × MPt) × (ℂ × ℂ) => atlasCoord (C z.1.1).phi
      ((C z.1.1).Q z.1.2 b e z.2) (ref j)
    have hf : IsOpen X ∧ AnalyticOnNhd ℂ f X := han b e (ref j)
    have eq : D b e j = X ∩ f ⁻¹' U j := by
      ext z
      exact ⟨fun h => let k := (he z.1 h.1 b e z.2 j).1.mp h.2; ⟨⟨h.1,k.1⟩,k.2⟩,
        fun h => ⟨h.1.1,(he z.1 h.1.1 b e z.2 j).1.mpr ⟨h.1.2,h.2⟩⟩⟩
    have hdo : IsOpen (D b e j) := by
      rw [eq]
      exact hf.2.continuousOn.isOpen_inter_preimage hf.1 (hdata j).1
    refine ⟨hdo,fun z hz => ?_⟩
    apply (hf.2 _ ((show D b e j ⊆ X from eq ▸ inter_subset_left) hz)).congr
    filter_upwards [hdo.mem_nhds hz] with u hu
    exact ((he u.1 hu.1 b e u.2 j).2 hu.2).symm
  choose corner hcorner using fun σ : P1P1Chart => hcov (σ.2,σ.1) _ zer
  obtain ⟨j,hj,hj₁⟩ := hcov (false,false) _ one
  obtain ⟨frame,hframe⟩ := fr Z P τ corner j (hA.prod isOpen_ball) (by
    intro t ht H
    obtain ⟨_,_,hod,hdar,_,_,_,_,_,_,_,_,_,_,hsk,_,hq,_⟩ := hZ t.1 ht.1
    refine ⟨⟨_,hod⟩,hdar,hsk _ ht.2,fun b e z => ?_,fun σ => ?_,?_⟩
    · obtain ⟨l,hl,_⟩ := (hq t.2 ht.2 b e z).1
      exact ⟨l,hl⟩
    · obtain ⟨h₁,h₂⟩ := hcorner σ
      apply (he t ht _ _ _ _).1.mpr
      apply hv _ ht _ _ _ _ _ _ h₂
      simp only [τ,h₁]
      exact ⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩
    apply (he t ht _ _ _ _).1.mpr
    apply hv _ ht _ _ _ _ _ _ hj₁
    simp only [τ,hj]
    exact ⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩) hD
  exact ⟨Z,frame,hZ,vis,hD,hframe⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
