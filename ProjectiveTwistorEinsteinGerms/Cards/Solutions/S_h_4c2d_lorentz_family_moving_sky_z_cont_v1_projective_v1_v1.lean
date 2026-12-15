module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_moving_sky_z_cont_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1
import Mathlib.Tactic.FunProp

/-! # Proof of `T_h_4c2d_lorentz_family_moving_sky_z_cont_v1_projective_v1`
From the relative contact sky coordinates of `T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1`:
homogeneous reading gives an analytic chart `i₀` near the spinor lift of `(p_c, z₀)`, and the
transition `i₀ → i` (relatively open overlap, analytic transition) transports continuity. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology

private lemma s3xc_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hAt.2.2.2.2.1 p.1 q.1 h.1, by rw [← h.2, hAt.2.2.2.2.2.1 p.1 q.1 p.2 h.1]⟩

private lemma s3xc_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r :=
  have ht := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  ⟨ht.1, by rw [← ht.2, h1.2, h2.2]⟩

private lemma s3xc_atlasSame_coord {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {p : ι × P9Pt} {i : ι} (hp : AtlasInChart O p i) :
    AtlasSame O φ p (i, atlasCoord φ p i) := ⟨hp, rfl⟩

private lemma s3xc_atlasCoord_of_atlasSame {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} {i : ι}
    (hSame : AtlasSame O φ p q) (hp : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have htr := s3xc_atlasSame_trans hAt (s3xc_atlasSame_symm hAt hSame) (s3xc_atlasSame_coord hp)
  exact ⟨htr.1, htr.2⟩

private lemma s3xc_p1Spinor_ne_zero (a : Bool) (z : ℂ) : p1Spinor a z ≠ 0 := by
  intro h; have h1 := congrFun h (p1Hat a); simp [p1Spinor] at h1

private lemma s3xc_p1Spinor_cont (a : Bool) : Continuous (p1Spinor a) :=
  continuous_pi fun s => by dsimp only [p1Spinor]; split_ifs <;> fun_prop

private lemma s3xc_moving_cont {k : ℕ} {ι : Type}
    {B : Set (H1PassiveParameterV1 k)} {P : Set (H1PassivePointV1 k)}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    (hRel : H1RelativeContactSkyCoordinatesV1 B P
      (fun s => opToCalibratedAffine (O s.1 s.2)) (h1CanonicalHomogeneousSkyV1 O))
    {p_c : H1PassiveParameterV1 k} (hp_c : (p_c, (0 : MPt)) ∈ P) (ab1 ab2 : Bool) (z₀ : ℂ × ℂ) (i : ι)
    (hIn₀ : AtlasInChart (O p_c.1 p_c.2).OY ((O p_c.1 p_c.2).Q 0 ab1 ab2 z₀) i) :
    (∀ᶠ x : H1PassiveParameterV1 k × (ℂ × ℂ) in 𝓝 (p_c, z₀),
      AtlasInChart (O x.1.1 x.1.2).OY ((O x.1.1 x.1.2).Q 0 ab1 ab2 x.2) i) ∧
    ContinuousAt (fun x : H1PassiveParameterV1 k × (ℂ × ℂ) =>
      atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 ab1 ab2 x.2) i) (p_c, z₀) := by
  let ψ : H1PassiveParameterV1 k × (ℂ × ℂ) → H1SkyHomogeneousPtV1 (H1PassiveParameterV1 k) :=
    fun x => ((x.1, (0 : MPt)), (p1Spinor ab1 x.2.1, p1Spinor ab2 x.2.2))
  have hψ_cont : Continuous ψ :=
    (continuous_fst.prodMk continuous_const).prodMk
      (((s3xc_p1Spinor_cont ab1).comp (continuous_fst.comp continuous_snd)).prodMk
        ((s3xc_p1Spinor_cont ab2).comp (continuous_snd.comp continuous_snd)))
  obtain ⟨i₀, hEv_i₀, hAn_i₀⟩ := hRel.homogeneous_read (ψ (p_c, z₀)) hp_c
    (s3xc_p1Spinor_ne_zero ab1 _) (s3xc_p1Spinor_ne_zero ab2 _)
  have hSame_loc : ∀ x : H1PassiveParameterV1 k × (ℂ × ℂ), (x.1, (0 : MPt)) ∈ P →
      AtlasSame (O x.1.1 x.1.2).OY (O x.1.1 x.1.2).phiY (h1CanonicalHomogeneousSkyV1 O (ψ x))
        ((O x.1.1 x.1.2).Q 0 ab1 ab2 x.2) := fun x hxP => hRel.same_sky (x.1, 0) hxP ab1 ab2 x.2
  have hAt0 := hRel.atlas (p_c, 0) hp_c
  have hSame0 := hSame_loc (p_c, z₀) hp_c
  have hIn_i₀0 : AtlasInChart (O p_c.1 p_c.2).OY (h1CanonicalHomogeneousSkyV1 O (ψ (p_c, z₀))) i₀ :=
    hEv_i₀.self_of_nhds
  have hIn_i0_h : AtlasInChart (O p_c.1 p_c.2).OY (h1CanonicalHomogeneousSkyV1 O (ψ (p_c, z₀))) i :=
    (s3xc_atlasCoord_of_atlasSame hAt0 (s3xc_atlasSame_symm hAt0 hSame0) hIn₀).1
  have hOv0 : (p_c, atlasCoord (O p_c.1 p_c.2).phiY (h1CanonicalHomogeneousSkyV1 O (ψ (p_c, z₀))) i₀) ∈
      h1RelativeContactOverlapV1 B (fun s => opToCalibratedAffine (O s.1 s.2)) i₀ i :=
    ⟨(hRel.parent hp_c).1, (s3xc_atlasSame_trans hAt0 (s3xc_atlasSame_symm hAt0 (s3xc_atlasSame_coord hIn_i₀0))
      (s3xc_atlasSame_coord hIn_i0_h)).1⟩
  let coord0 : H1PassiveParameterV1 k × (ℂ × ℂ) → P9Pt :=
    fun x => atlasCoord (O x.1.1 x.1.2).phiY (h1CanonicalHomogeneousSkyV1 O (ψ x)) i₀
  have hPair_cont : ContinuousAt (fun x : H1PassiveParameterV1 k × (ℂ × ℂ) => (x.1, coord0 x)) (p_c, z₀) :=
    continuousAt_fst.prodMk (hAn_i₀.continuousAt.comp hψ_cont.continuousAt)
  have hEv_both : ∀ᶠ x : H1PassiveParameterV1 k × (ℂ × ℂ) in 𝓝 (p_c, z₀),
      AtlasInChart (O x.1.1 x.1.2).OY ((O x.1.1 x.1.2).Q 0 ab1 ab2 x.2) i ∧
      atlasCoord (O x.1.1 x.1.2).phiY ((O x.1.1 x.1.2).Q 0 ab1 ab2 x.2) i =
        (O x.1.1 x.1.2).phiY i₀ i (coord0 x) := by
    filter_upwards [(continuousAt_fst.prodMk continuousAt_const).eventually (hRel.open_base.mem_nhds hp_c),
      hψ_cont.continuousAt.eventually hEv_i₀, hPair_cont.eventually ((hRel.overlap_open i₀ i).mem_nhds hOv0)]
      with x hxP hxi₀ hxov
    have hAt := hRel.atlas (x.1, 0) hxP
    have htr := hAt.2.2.2.2.2.2.1 _ i₀ i _ hxi₀ hxov.2
    have hEq := s3xc_atlasCoord_of_atlasSame hAt (hSame_loc x hxP) htr.1
    exact ⟨hEq.1, hEq.2.trans htr.2.symm⟩
  refine ⟨hEv_both.mono fun _ h => h.1, ?_⟩
  have hT_cont : ContinuousAt (fun q : H1PassiveParameterV1 k × P9Pt => (O q.1.1 q.1.2).phiY i₀ i q.2)
      (p_c, coord0 (p_c, z₀)) :=
    (hRel.transition_an i₀ i (p_c, coord0 (p_c, z₀)) hOv0).continuousAt
  have hComp_cont : ContinuousAt (fun x : H1PassiveParameterV1 k × (ℂ × ℂ) =>
      (O x.1.1 x.1.2).phiY i₀ i (coord0 x)) (p_c, z₀) :=
    ContinuousAt.comp (g := fun q : H1PassiveParameterV1 k × P9Pt => (O q.1.1 q.1.2).phiY i₀ i q.2)
      (f := fun x : H1PassiveParameterV1 k × (ℂ × ℂ) => (x.1, coord0 x)) hT_cont hPair_cont
  exact hComp_cont.congr (hEv_both.mono fun _ h => h.2.symm)

/-- Final solution theorem for `T_h_4c2d_lorentz_family_moving_sky_z_cont_v1_projective_v1`. -/
theorem S_h_4c2d_lorentz_family_moving_sky_z_cont_v1_projective_v1_v1
    (hSkyBridge : T_h_1_bounded_family_relative_sky_torsor_bridge_v1_projective_v1) :
    T_h_4c2d_lorentz_family_moving_sky_z_cont_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F p_c hp_c
  obtain ⟨P_sky, _, hPcore, _, hRel, _⟩ := hSkyBridge a Tin Rrad D L O sites F
  have hP := hPcore hp_c
  refine ⟨fun ab1 ab2 z₀ i hIn => s3xc_moving_cont hRel hP ab1 ab2 z₀ i hIn, ?_⟩
  intro ab1 ab2 z ab1' ab2' z' i hS hIn
  exact s3xc_atlasCoord_of_atlasSame (hRel.atlas (p_c, 0) hP) ((hRel.sky (p_c, 0) hP).1 ab1 ab2 z ab1' ab2' z' hS) hIn

end ProjectiveTwistorEinsteinGerms.Cards

end
