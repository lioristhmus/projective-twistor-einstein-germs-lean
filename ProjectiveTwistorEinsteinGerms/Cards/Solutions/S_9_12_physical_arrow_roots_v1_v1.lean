module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_physical_arrow_roots_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_all_designated_physical_hom_parents_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix

-- Extract the source data at its own mark, as in the real marked slices.
private lemma oldroot_cal {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) := hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma oldroot_at {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    IsHoloAtlas 5 O.UY O.OY O.phiY := (oldroot_cal hO).1.1

private lemma oldroot_locMod {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) :
    OpIsLocallyStandardModuleV2 O := hO.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma oldroot_sky0 {Lam : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Lam O) : h4HasLocalSkyModuleDataV1 O 0 := by
  rcases hO.2.2.2.2.2.2.2.2.1 with ⟨W1, hW1n, hW1o, hW1cov⟩
  rcases (oldroot_cal hO).1.2.2.1 with ⟨W2, hW2n, hW2hol⟩
  rcases oldroot_locMod hO with ⟨W3, hW3n, hW3o, hW3mod, _⟩
  rcases _root_.mem_nhds_iff.mp (Filter.inter_mem hW2n (oldroot_cal hO).1.2.2.2) with ⟨W4, hW4s, hW4o, h04⟩
  exact ⟨W1 ∩ W3 ∩ W4, Filter.inter_mem (Filter.inter_mem hW1n hW3n) (hW4o.mem_nhds h04),
    (hW1o.inter hW3o).inter hW4o, fun ab1 ab2 y hy => hW2hol ab1 ab2 y ⟨(hW4s hy.1.2).1, hy.2⟩,
    fun x hx => ⟨(hW4s hx.2).2, hW1cov x hx.1.1, hW3mod x hx.1.2⟩⟩

private lemma oldroot_modAt {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) : OpIsLocallyStandardModuleAtV2 O x := by
  rcases hSky with ⟨W, hWn, _, _, hW⟩
  exact (hW x (mem_of_mem_nhds hWn)).2.2

private lemma oldroot_id_cover {ι : Type} {O : IndependentOperatorTuple ι} {x : MPt}
    (hSky : h4HasLocalSkyModuleDataV1 O x) {V : ι → Set P9Pt}
    (hV : ∀ a b z i, AtlasInChart O.OY (O.Q x a b z) i → atlasCoord O.phiY (O.Q x a b z) i ∈ V i) :
    h4c2c_chartsCoverSky O x id V := fun a b z => by
  rcases (oldroot_modAt hSky).2.2.2.1 a b z with ⟨j, h1, h2, hIn⟩
  exact ⟨j, h1, h2, hIn, hV _ _ _ j hIn⟩

private lemma oldroot_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q : ι × P9Pt} (h : AtlasSame O phi p q) : AtlasSame O phi q p :=
  ⟨by rw [← h.2]; exact hAt.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma oldroot_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hq : phi p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [h1.2]; exact h2.1
  have h3 := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 hq
  exact ⟨h3.1, by rw [← h3.2, h1.2]; exact h2.2⟩

private lemma oldroot_eta (z : H3ModQ) : (![z 0,z 1] : H3ModQ) = z := by
  funext i
  fin_cases i <;> rfl

-- In a fixed patch of an embedded sky the angular coordinates of a
-- mapped point are unique. This works also for the inverse atlas map.
private lemma skyImageUnique {ι κ : Type} {O : IndependentOperatorTuple ι}
    {Q : IndependentOperatorTuple κ} {x : MPt}
    (hO : IsHoloAtlas 5 O.UY O.OY O.phiY)
    (hQ : IsHoloAtlas 5 Q.UY Q.OY Q.phiY)
    (hSky : IsSkyAt Q.OY Q.phiY Q.alphaY Q.cY Q.Q x)
    {U : ι → Set P9Pt} {f : ι × P9Pt → κ × P9Pt}
    (hf : IsAtlasMapOn O.OY O.phiY Q.OY Q.phiY U f)
    {p : ι × P9Pt} {a b : Bool} {r s : ℂ × ℂ}
    (hr : AtlasMapsTo O.OY O.phiY Q.OY Q.phiY U f p (Q.Q x a b r))
    (hs : AtlasMapsTo O.OY O.phiY Q.OY Q.phiY U f p (Q.Q x a b s)) :
    r = s := by
  obtain ⟨p₁,h₁,hu₁,hf₁⟩ := hr
  obtain ⟨p₂,h₂,hu₂,hf₂⟩ := hs
  have hp := oldroot_atlasSame_trans hO (oldroot_atlasSame_symm hO h₁) h₂
  have he := oldroot_atlasSame_trans hQ (oldroot_atlasSame_symm hQ hf₁)
    (oldroot_atlasSame_trans hQ (hf.1 p₁ p₂ hu₁ hu₂ hp) hf₂)
  have h := hSky.2.1.1 a b r a b s he
  exact Prod.ext (by simpa [P1Same] using h.1) (by simpa [P1Same] using h.2)

-- A pair on one open set identifies its image only as a set.
-- Removing one point from that open set forces the prescribed graph.
private lemma pairGraph {ι κ : Type} {O₁ : IndependentOperatorTuple ι}
    {O₂ : IndependentOperatorTuple κ} {h : CalibratedAffineHom ι κ}
    {j : ι} {i : κ} {χ : H3ModQ → H3ModQ} {V : Set H3ModQ}
    (h₁ : IsHoloAtlas 5 O₁.UY O₁.OY O₁.phiY)
    (h₂ : IsHoloAtlas 5 O₂.UY O₂.OY O₂.phiY)
    (hSky : IsSkyAt O₂.OY O₂.phiY O₂.alphaY O₂.cY O₂.Q (h.base 0))
    (hf : IsAtlasMapOn O₁.OY O₁.phiY O₂.OY O₂.phiY h.Vsrc h.f)
    (hV : IsOpen V) (hPair : ∀ Y, IsOpen Y → Y ⊆ V →
      OpCompModBiPair O₁ O₂ h j i (h1SymbolCone (χ '' Y)) (h1SymbolCone Y))
    (z : H3ModQ) (hz : z ∈ V) :
    AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY h.Vsrc h.f
      (O₁.Q 0 (O₁.modPatch j).1 (O₁.modPatch j).2 (χ z 0,χ z 1))
      (O₂.Q (h.base 0) (O₂.modPatch i).1 (O₂.modPatch i).2 (z 0,z 1)) := by
  have pick (Y : Set H3ModQ) (ho : IsOpen Y) (hY : Y ⊆ V) (hy : z ∈ Y) :
      ∃ s : ℂ × ℂ, (![s.1,s.2] : H3ModQ) ∈ Y ∧
        AtlasMapsTo O₁.OY O₁.phiY O₂.OY O₂.phiY h.Vsrc h.f
          (O₁.Q 0 (O₁.modPatch j).1 (O₁.modPatch j).2 (χ z 0,χ z 1))
          (O₂.Q (h.base 0) (O₂.modPatch i).1 (O₂.modPatch i).2 s) := by
    have hm : ((χ z 0,χ z 1),(1 : ℂ)) ∈ h1SymbolCone (χ '' Y) :=
      ⟨by rw [oldroot_eta]; exact mem_image_of_mem χ hy, one_ne_zero⟩
    obtain ⟨s,hs,hg⟩ := (hPair Y ho hY).2 _ hm
    exact ⟨s,hs.1,hg⟩
  obtain ⟨r,_,hr⟩ := pick V hV (Subset.refl _) hz
  have hz' : z = ![r.1,r.2] := by
    by_contra hne
    obtain ⟨s,hs,hg⟩ := pick (V ∩ {![r.1,r.2]}ᶜ)
      (hV.inter isClosed_singleton.isOpen_compl) inter_subset_left ⟨hz,hne⟩
    have e : s = r := skyImageUnique (O := O₁) (Q := O₂) h₁ h₂ hSky hf hg hr
    subst s
    exact hs.2 rfl
  have e : r = (z 0,z 1) := by rw [hz']; rfl
  rw [e] at hr
  exact hr

-- Use the actual quantizer and its overlap units at the designated
-- module point. Restrict this parent before reading either old marking.
theorem S_9_12_physical_arrow_roots_v1_v1
    (hAll : T_h_4c2c_all_designated_physical_hom_parents_v1) :
    T_9_12_physical_arrow_roots_v1 := by
  intro Λ ι κ α β _ _ O₁ O₂ ρ E ϕ ξ h rs rt Cs Ct h₁ h₂ hLoc hRoot
    B D _ _ _ _ Os Ot xs xt us ut As At u v d c χ V q x j i
    hV hq hPair hsX hsV htX htV hs ht
  obtain ⟨hsIndex,hsBase,hsAngle,hsStd,hsLine⟩ := hs
  obtain ⟨htIndex,htBase,htAngle,htStd,htLine⟩ := ht
  have hSrc := oldroot_sky0 h₁
  have hPhys := hRoot.1
  have hCoverS := oldroot_id_cover hSrc hRoot.2.2.1
  have hCoverT := oldroot_id_cover hLoc (V := h.affHom.Vtgt)
    (fun a b z l hl => (hRoot.2.2.2.1 a b z l hl).1)
  have ⟨hAn,_,_,_,_,_,hf,hInv,hBack,_,_,_,_,hGraph⟩ := hPhys
  have hParents := (hAll O₁ O₂ h.affHom h.spin h.kOp h₁ h₂ hPhys
    hRoot.2.2.2.2.1 hAn.continuousAt hGraph hSrc hLoc hCoverS hCoverT
    h.TOp hRoot.2.2.2.2.2.1).1
  have hqM : ((q 0,q 1),(1 : ℂ)) ∈ h1SymbolCone V :=
    ⟨by rw [oldroot_eta]; exact hq, one_ne_zero⟩
  have hqD : ((q 0,q 1),(1 : ℂ)) ∈ h4ModTgtAtV1 O₁ O₂ h.affHom 0 j i :=
    (hPair V hV (Subset.refl _)).1.2.2.2.2.2.1 hqM
  obtain ⟨P,hj,hi,hcenter⟩ := hParents j i (q 0,q 1) hqD
  have hqP : q ∈ P.target := by
    rw [H4FinitePhysicalParentV1.target, hcenter]
    change q ∈ Metric.ball ![q 0,q 1] P.radius
    rw [oldroot_eta]
    exact Metric.mem_ball_self P.spec.1
  have hSkyS : IsSkyAt O₁.OY O₁.phiY O₁.alphaY O₁.cY O₁.Q 0 :=
    (oldroot_cal h₁).1.2.2.2.self_of_nhds
  have hSkyT : IsSkyAt O₂.OY O₂.phiY O₂.alphaY O₂.cY O₂.Q x := by
    obtain ⟨W,hW,_,_,hData⟩ := hLoc
    exact (hData x (mem_of_mem_nhds hW)).1
  have hEqual (z : H3ModQ) (hz : z ∈ P.target) (hzV : z ∈ V) : P.angle z = χ z := by
    have hg := (P.spec.2.2.2.2.2.2.2.1 z hz).2.2
    rw [hj,hi] at hg
    have hc := pairGraph (O₁ := O₁) (O₂ := O₂) (h := h.affHom)
      (oldroot_at h₁) (oldroot_at h₂) hSkyT hf hV hPair z hzV
    have e : (P.angle z 0,P.angle z 1) = (χ z 0,χ z 1) :=
      skyImageUnique (O := O₂) (Q := O₁) (oldroot_at h₂) (oldroot_at h₁)
        hSkyS hInv (hBack _ _ hg) (hBack _ _ hc)
    simpa only [oldroot_eta] using congrArg (fun p : ℂ × ℂ => (![p.1,p.2] : H3ModQ)) e
  have hVS : P.angle q ∈ Cs.V d := by rw [hEqual q hqP hq,hsAngle]; exact hsV
  have hVT : q ∈ Ct.V c := by rw [htAngle]; exact htV
  have hA : ContinuousAt P.angle q :=
    (P.spec.2.2.2.2.2.1 q hqP).continuousAt
  have hN : (P.target ∩ V) ∩ (Ct.V c ∩ P.angle ⁻¹' Cs.V d) ∈ 𝓝 q :=
    inter_mem (inter_mem (Metric.isOpen_ball.mem_nhds hqP) (hV.mem_nhds hq))
      (inter_mem ((Ct.open_angle c).mem_nhds hVT)
        (hA.preimage_mem_nhds ((Cs.open_angle d).mem_nhds hVS)))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hN
  let R : H4RootedPhysicalSliceWindowV1 (h := h.affHom) (k := h.kOp) Cs Ct :=
    { P := P
      s := d
      t := c
      source_index := hsIndex.trans hj.symm
      target_index := htIndex.trans hi.symm
      source_base := hsBase.mpr hsX
      target_base := htBase.mpr htX
      center := q
      radius := r
      positive_radius := hr
      in_parent := fun _ hz => (hsub hz).1.1
      in_target := fun _ hz => (hsub hz).2.1
      in_source := fun _ hz => (hsub hz).2.2 }
  have hEq : EqOn R.P.angle χ R.window :=
    fun z hz => hEqual z (hsub hz).1.1 (hsub hz).1.2
  have hRq : q ∈ R.window := Metric.mem_ball_self hr
  have hGerm : ∀ᶠ z in 𝓝 q, R.P.angle z = χ z :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds q hr) (fun _ hz => hEq hz)
  refine ⟨R,rfl,rfl,fun _ hz => (hsub hz).1.2,hEq,hj,hi,hRq,hGerm,?_,?_,?_,?_⟩
  · exact congrArg (fun l : ℂ ≃ₗ[ℂ] ℂ => l 1) hsLine
  · exact congrArg (fun l : ℂ ≃ₗ[ℂ] ℂ => l 1) htLine
  · intro _ _ _ w _
    exact congrArg (fun A : OpModSec → OpModSec =>
      opModPrincipal 0 (A w) (χ q 0,χ q 1) 1) hsStd
  · intro _ _ _ w _
    exact congrArg (fun A : OpModSec → OpModSec =>
      opModPrincipal 0 (A w) (q 0,q 1) 1) htStd

end ProjectiveTwistorEinsteinGerms.Cards
end
