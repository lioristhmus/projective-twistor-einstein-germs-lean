module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_traced_rooted_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_generated_clock_sky_retention_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_an49_joint_position_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_common_calibrated_sky_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_common_contact_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_joint_native_sky_descent_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_native_sky_calibrated_fibre_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_native_sky_chart_law_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_joint_sky_immersion_submersion_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_native_sky_geometry_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_uniform_native_sky_completeness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_joint_native_sky_legendrian_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_an49_open_calibrated_fibres_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_an49_joint_position_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_an49_position_matches_calibrated_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_central_sky_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_generated_same_packet_quantization_v1

import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped BigOperators Topology Matrix



set_option maxHeartbeats 2200000

private lemma gc_restrict (U V : Set P9Pt) (L : K5Chart → K5Chart → Set P9Pt)
    (φ : K5Chart → K5Chart → P9Pt → P9Pt)
    (α : K5Chart → P9Pt → P9Pt →L[ℂ] ℂ)
    (c d : K5Chart → K5Chart → P9Pt → ℂ)
    (hV : IsOpen V) (hv : V ⊆ U) :
    let O := fun i j => {z ∈ U | z ∈ L i j ∧ φ i j z ∈ U}
    let R := fun i j => {z ∈ V | z ∈ L i j ∧ φ i j z ∈ V}
    IsHoloAtlas 5 (fun _ => U) O φ →
    IsHoloContact (fun _ => U) O φ α c →
    IsCalibratedAffineTorsor (fun _ => U) O φ c d →
    IsHoloAtlas 5 (fun _ => V) R φ ∧
    IsHoloContact (fun _ => V) R φ α c ∧
    IsCalibratedAffineTorsor (fun _ => V) R φ c d := by
  intro O R hO hc hd
  obtain ⟨_,ho,hr,hdiff,hpair,hinv,hcomp,hcl⟩ := hO
  have hR (i j) : R i j ⊆ O i j := fun _ h => ⟨hv h.1,h.2.1,hv h.2.2⟩
  refine ⟨⟨fun _ => hV,?_,?_,fun i j => (hdiff i j).mono (hR i j),?_,?_,?_,?_⟩,?_,?_⟩
  · intro i j
    refine ⟨isOpen_iff_mem_nhds.mpr ?_,fun _ h => h.1⟩
    intro z hz
    have o := (ho i j).1.mem_nhds (hR i j hz)
    have f := ((hdiff i j).differentiableAt o).continuousAt
    filter_upwards [hV.mem_nhds hz.1,o,f.preimage_mem_nhds (hV.mem_nhds hz.2.2)] with r h1 h2 h3
    exact ⟨h1,h2.2.1,h3⟩
  · intro i
    refine ⟨Subset.antisymm (fun _ h => h.1) ?_,fun z hz => (hr i).2 z (hv hz)⟩
    intro z hz
    have h : z ∈ O i i := by rw [(hr i).1]; exact hv hz
    exact ⟨hz,h.2.1,by rw [(hr i).2 _ (hv hz)];exact hz⟩
  · intro i j z hz
    exact ⟨hz.2.2,(hpair i j (hR i j hz)).2.1,by rw [hinv i j z (hR i j hz)];exact hz.1⟩
  · exact fun i j z hz => hinv i j z (hR i j hz)
  · intro i j l z hz hw
    obtain ⟨h,e⟩ := hcomp i j l z (hR i j hz) (hR j l hw)
    exact ⟨⟨hz.1,h.2.1,by rw [← e];exact hw.2.2⟩,e⟩
  · intro i j z hz w hw
    rintro ⟨s,hs,ht,ht'⟩
    obtain ⟨h,e⟩ := hcl i j z (hv hz) w (hv hw) ⟨s,fun n => hR i j (hs n),ht,ht'⟩
    exact ⟨⟨hz,h.2.1,by rw [e];exact hw⟩,e⟩
  · obtain ⟨⟨hcd,hci,hcc⟩,had,han,hnd,hac⟩ := hc
    exact ⟨⟨fun i j => (hcd i j).mono (hR i j),
      fun i z hz => hci i z (hv hz),
      fun i j l z hz hx => hcc i j l z (hR i j hz) (hR j l hx)⟩,
      fun i => (had i).mono hv,fun i z hz => han i z (hv hz),
      fun i z hz => hnd i z (hv hz),fun i j z hz => hac i j z (hR i j hz)⟩
  · exact ⟨fun i j => (hd.1 i j).mono (hR i j),fun i z hz => hd.2.1 i z (hv hz),
      fun i j l z hz hw => hd.2.2 i j l z (hR i j hz) (hR j l hw)⟩

private lemma gc_recovers (Z : CalibratedAffineTuple K5Chart)
    (V : Set P9Pt) (R : K5Chart → K5Chart → Set P9Pt)
    (Q : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (d : K5Chart → K5Chart → P9Pt → ℂ)
    (g : MetricField) (hg : CalibratedAffineRecovers Z g)
    (ho : ∀ᶠ x in 𝓝 (0 : MPt), ∀ b e q i, AtlasInChart R (Q x b e q) i →
        ∀ᶠ t : MPt × (ℂ × ℂ) in 𝓝 (x,q), AtlasInChart R (Q t.1 b e t.2) i)
    (he : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b q i, AtlasInChart R (Q x a b q) i →
      AtlasInChart Z.O (Z.Q x a b q) i ∧
        atlasCoord Z.phi (Q x a b q) i = atlasCoord Z.phi (Z.Q x a b q) i) :
    CalibratedAffineRecovers {Z with U := fun _ => V, O := R, Q := Q, a := d} g := by
  refine ⟨hg.1,?_⟩
  filter_upwards [hg.2,he.eventually_nhds,ho] with x hx he' hq
  refine ⟨hx.1,hx.2.1,?_⟩
  intro a b z i hi v w hk u
  have hhi : AtlasInChart R (Q x a b z) i := hi
  have eq : (fun y : MPt × (ℂ × ℂ) => atlasCoord Z.phi (Q y.1 a b y.2) i)
      =ᶠ[𝓝 (x,z)] fun y => atlasCoord Z.phi (Z.Q y.1 a b y.2) i := by
    filter_upwards [hq a b z i hhi,continuousAt_fst.eventually he'] with y hy he''
    exact (he'' a b _ i hy).2
  have e := (he'.self_of_nhds a b z i hhi)
  rw [eq.fderiv_eq] at hk
  rw [hx.2.2 a b z i e.1 v w hk u]
  have eqv : (fun t => atlasCoord Z.phi (Q t a b z) i) =ᶠ[𝓝 x]
      fun t => atlasCoord Z.phi (Z.Q t a b z) i :=
    (continuousAt_id.prodMk (continuousAt_const (y := z))).eventually eq
  dsimp only [affineVerticalPairing,skyKod]
  rw [e.2,eqv.fderiv_eq]

private abbrev njProj (j : Fin 5) : P9Pt →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (ι := Fin 5) (φ := fun _ => ℂ) j
private def njPol : P9Pt →L[ℂ] H2ContactPt :=
  (njProj 0).prod
    ((ContinuousLinearMap.pi fun j : Fin 2 => match j with | 0 => njProj 1 | 1 => njProj 4).prod
      (ContinuousLinearMap.pi fun j : Fin 2 => match j with | 0 => njProj 2 | 1 => njProj 3))


private def gc_q : (ℂ × ℂ) →L[ℂ] K5Dir :=
  ContinuousLinearMap.pi fun j : Fin 2 => match j with
  | 0 => ContinuousLinearMap.fst ℂ ℂ ℂ
  | 1 => ContinuousLinearMap.snd ℂ ℂ ℂ

private lemma gc_lift {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    (M : Set A) (U : Set ((A × MPt) × K5Dir))
    (Z : (A × MPt) × K5Dir → P9Pt)
    (hU : IsOpen U) (hK : (M ×ˢ {(0 : MPt)}) ×ˢ closedBall (0 : K5Dir) 1 ⊆ U)
    (han : AnalyticOnNhd ℂ Z U)
    (hle : ∀ s ∈ U, ∀ w : K5Dir, h2Alpha (p9ToH2Pt (Z s))
      (fderiv ℂ (fun u => p9ToH2Pt (Z (s.1,u))) s.2 w) = 0) :
    let L : ((A × MPt) × (ℂ × ℂ)) → (A × MPt) × K5Dir := fun s => (s.1,gc_q s.2)
    let Y := fun p q => Z (p,gc_q q)
    IsOpen (L ⁻¹' U) ∧ (M ×ˢ {(0 : MPt)}) ×ˢ closedBall (0 : ℂ × ℂ) 1 ⊆ L ⁻¹' U ∧
    AnalyticOnNhd ℂ (fun t => Y t.1 t.2) (L ⁻¹' U) ∧
    ∀ s q, (s,q) ∈ L ⁻¹' U → ∀ w,
      p81ContactForm (Y s q) (fderiv ℂ (Y s) q w) = 0 := by
  intro L Y
  have hl : ∀ p, AnalyticAt ℂ L p := fun p =>
    analyticAt_fst.prod ((gc_q.analyticAt _).comp analyticAt_snd)
  refine ⟨hU.preimage (continuous_iff_continuousAt.mpr fun p => (hl p).continuousAt),?_,
    fun p hp => (han _ hp).comp (hl p),?_⟩
  · rintro ⟨s,q⟩ ⟨hs,hq⟩
    apply hK
    refine ⟨hs,?_⟩
    simp only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at hq
    change gc_q q ∈ closedBall 0 1
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    fin_cases j
    · exact hq.1
    · exact hq.2
  intro s q hu w
  have hpol : p9ToH2Pt = njPol := by
    funext z
    exact Prod.ext rfl (Prod.ext (by ext j; fin_cases j <;> rfl) (by ext j; fin_cases j <;> rfl))
  have hZ : AnalyticAt ℂ (fun u => Z (s,u)) (gc_q q) :=
    (han (s,gc_q q) hu).comp (f := fun u => (s,u)) (analyticAt_const.prod analyticAt_id)
  have he : (fun u => p9ToH2Pt (Z (s,u))) = njPol ∘ (fun u => Z (s,u)) := by rw [hpol];rfl
  have h := hle (s,gc_q q) hu (gc_q w)
  dsimp only at h
  rw [he,(njPol.hasFDerivAt.comp _ hZ.differentiableAt.hasFDerivAt).fderiv] at h
  have hd : HasFDerivAt (Y s) ((fderiv ℂ (fun u => Z (s,u)) (gc_q q)).comp gc_q) q :=
    hZ.differentiableAt.hasFDerivAt.comp _ gc_q.hasFDerivAt
  rw [hd.fderiv]
  exact h

private lemma gc_sub {ι : Type} {O : ι → ι → Set P9Pt} {φ : ι → ι → P9Pt → P9Pt}
    {α : ι → P9Pt → P9Pt →L[ℂ] ℂ} {c : ι → ι → P9Pt → ℂ}
    {Q : MPt → Bool → Bool → ℂ × ℂ → ι × P9Pt}
    (a b : Bool) (i : ι) (f : MPt × (ℂ × ℂ) → P9Pt) (q : ℂ × ℂ)
    (h : IsSkyAt O φ α c Q 0)
    (he : ∀ᶠ p in 𝓝 ((0 : MPt),q), AtlasSame O φ (Q p.1 a b p.2) (i,f p)) :
    Function.Surjective (fderiv ℂ f (0,q)) := by
  have eq : (fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p.1 a b p.2) i) =ᶠ[𝓝 (0,q)] f :=
    he.mono fun _ h' => h'.2
  rw [← eq.fderiv_eq]
  exact h.2.2.2.2.2.2 a b q i he.self_of_nhds.1

private lemma h4b1_atlas_same_symm {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) : AtlasSame O φ q p := by
  refine ⟨?_, ?_⟩
  · rw [← hpq.2]; exact hAtlas.2.2.2.2.1 p.1 q.1 hpq.1
  · rw [← hpq.2]; exact hAtlas.2.2.2.2.2.1 p.1 q.1 p.2 hpq.1

private lemma h4b1_atlas_same_trans {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have hcoc := hAtlas.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  exact ⟨hcoc.1, by rw [← hcoc.2, hpq.2, hqr.2]⟩

private lemma h4b1_atlas_inChart_trans {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j := by
  have h1 : AtlasSame O φ p (i, atlasCoord φ p i) := ⟨hi, rfl⟩
  have h2 : AtlasSame O φ (i, atlasCoord φ p i) p := h4b1_atlas_same_symm hAtlas h1
  have h3 : AtlasSame O φ p (j, atlasCoord φ p j) := ⟨hj, rfl⟩
  exact h4b1_atlas_same_trans hAtlas h2 h3
theorem S_9_12_generated_common_calibrated_sky_v1_v1
    (hatlas : T_9_12_generated_common_contact_atlas_v1)
    (hdescent : T_h_1_joint_native_sky_descent_v1)
    (hfibre : T_h_1_native_sky_calibrated_fibre_v1)
    (hcharts : T_h_1_native_sky_chart_law_v1)
    (hrank : T_h_1_joint_sky_immersion_submersion_v1)
    (hgeom : T_h_1_native_sky_geometry_v1)
    (hcomplete : T_h_1_uniform_native_sky_completeness_v1)
    (hsky : T_h_1_joint_native_sky_legendrian_v1)
    (hClock : T_h_5_an49_open_calibrated_fibres_v1)
    (hPos : T_h_5_an49_joint_position_readout_v1)
    (hMatch : T_h_5_an49_position_matches_calibrated_v1)
    (hCentral : T_9_7_stored_central_sky_core_v1)
    (hPacket : T_9_12_generated_same_packet_quantization_v1) :
    T_9_12_generated_common_calibrated_sky_v1 := by
  classical
  intro P hP src k a ha u v B D Ω F N M X φ α c d I
  obtain ⟨_,_,_,_,_,hW,_,hTc,hNorm,_⟩ := tracedRootedSourceNormalizationSpec src a ha u
  obtain ⟨ρX,ρ,cu,hTrace⟩ := tracedRootedSourceClock src a ha u
  have hSpec := tracedRootedSourceOverlapSpec src a ha u v
  obtain ⟨hAmp,hPar,_,_,hStructured⟩ := hPacket a u v B D ha hNorm.1 hTc hSpec
  obtain ⟨hΩ,hRet,hΩB,hO,h3,h4,_,hDes,hOn,_⟩ := hSpec
  obtain ⟨_,hBuffer,_,_,_,hStored,_,_,hNormalize⟩ := hNorm.1
  obtain ⟨_,_,hA,_,_,_,_,_,_,_,hCore⟩ := hBuffer
  have hN : IsOpen N := hΩ.prod isOpen_ball
  have hM : IsCompact M := ha.2.1.prod (isCompact_closedBall _ _)
  have hMN : M ⊆ N := fun _ h => ⟨hRet h.1,closedBall_subset_ball v.e_lt h.2⟩
  have hMne : M.Nonempty := ha.2.2.1.prod ⟨0,mem_closedBall_self zero_le_one⟩
  obtain ⟨s₀,hs₀⟩ := hMne
  have hsN := hMN hs₀
  have ht (s : F) (hs : s ∈ N) : s.2 ∈ closedBall 0 B.Tc := hAmp (s.2,s.1) ⟨hs.2,hs.1⟩
  let K := {z : P9Pt | CompactModelSky z}
  let O := fun s => (X s).2.1
  let Q0 := fun s => (X s).2.2.2.2.2.1
  have hInc (s : F) (hs : s ∈ N) :
      IsSkyIncidence (X s).1 (O s) (φ s) (α s) (c s) (Q0 s) := by
    have hObj : IsRayObjectT (s.2 * a.label s.1) (X s) :=
      (hNormalize _ (hΩB hs.1) _ (ht s hs)).2.2.2.2.2.2.2.2.1
    exact hObj.1.1
  have hAlpha (s : F) (hs : s ∈ N) (i) (z) (hz : z ∈ B.D.chart i) (w) :
      α s i z w = p81ContactForm z w := by
    have hn := hNormalize _ (hΩB hs.1) _ (ht s hs)
    have hu : (X s).1 = B.D.chart := hn.2.2.2.2.1.1
    have hv : z ∈ (X s).1 i := by rw [hu];exact hz
    have he : α s i z = k5AlphaCLM z := hn.2.2.1.1 i z hv
    rw [he];rfl
  have hTc' : 1 < B.Tc := hTc.symm ▸ u.one_lt
  obtain ⟨R₀,h₀,h₁⟩ := exists_between hTc'
  have hps := hPos P a u.W B u.Tb u.Tin ha hP u.witness hNorm.1 Ω hΩ hRet hΩB R₀ h₀ h₁
  have hc0 (s : F) (hs : s ∈ N) : ∃ Z : CalibratedAffineTuple K5Chart,
      IsCalibratedAffineObject (s.2 * a.label s.1) Z ∧
      Z.phi = φ s ∧ Z.alpha = α s ∧ Z.c = c s ∧ Z.e0 = 1 ∧ Z.beta0 = 1 ∧
      (∃ g, CalibratedAffineRecovers Z g ∧ RayRecoversT (X s) g ∧
        IsMarkedEinsteinGerm (s.2 * a.label s.1) g) ∧
      Z.O = (fun i j => O s i j ∩ Z.U i ∩ (φ s i j) ⁻¹' Z.U j) ∧
      (∀ a b q i, AtlasInChart (O s) (Q0 s 0 a b q) i →
        atlasCoord (φ s) (Q0 s 0 a b q) i ∈ Z.U i) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), ∀ a b q, AtlasSame (O s) (φ s) (Z.Q x a b q) (Q0 s x a b q)) ∧
      (∀ i j z, z ∈ Z.O i j → d s i j z = Z.a i j z) ∧
      (∀ (i : K5Chart) (q : ℂ × ℂ), ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 1 →
        AtlasInChart Z.O (Z.Q 0 i.2 i.1 q) i ∧ atlasCoord Z.phi (Z.Q 0 i.2 i.1 q) i = ![0,0,q.1,0,q.2]) ∧
      ∀ i, s ∈ M → ∀ q ∈ I, AnalyticAt ℂ (h5AN49PositionClock P u.W B i) (s,0,q) ∧
        (fun t : MPt × (ℂ × ℂ) => Z.tau t.1 i.2 i.1 t.2 i) =ᶠ[𝓝 (0,q)]
          fun t => h5AN49PositionClock P u.W B i (s,t) := by
    have hp := hΩB hs.1
    have he := ht s hs
    obtain ⟨hComplete,hCmp,hRead⟩ := hTrace s.1 hp s.2 he
    obtain ⟨_,Z,g,_,hZ,hg,hgr,hge,_,_,_,_,hModel,hMt,hExact⟩ :=
      hClock P a u.W B s.1 s.2 hW hNorm.1 hp he hComplete hCmp ρX ρ (cu s.1 s.2) hRead
    have hd : ∀ i j z, z ∈ Z.O i j → d s i j z = Z.a i j z := by
      intro i j z hz
      simpa only [mul_zero,zero_add] using
        congrArg Prod.snd (hExact i j z hz 0 (mem_ball_self hA))
    have hm := hMatch P a u.W B hW hNorm.1 s.1 hp s.2 he hComplete hCmp Z
    refine ⟨Z,hZ,?_,?_,?_,?_,?_,⟨g,hg,hgr,hge⟩,?_,?_,?_,hd,hModel,?_⟩
    · exact hMt.2.2.2.1
    · exact hMt.2.2.2.2.1
    · exact hMt.2.2.2.2.2.1
    · exact hMt.2.2.2.2.2.2.1
    · exact hMt.2.2.2.2.2.2.2.1
    · exact hMt.2.2.1
    · exact hMt.2.1
    · exact hMt.2.2.2.2.2.2.2.2.2.1
    intro i hsm q hq
    obtain ⟨U,hU,hKU,_,hClockA,hY⟩ := hps i
    have hsU : (s,(0 : MPt),q) ∈ U :=
      hKU ⟨⟨hsm.1,closedBall_subset_closedBall h₀.le hsm.2⟩,rfl,hq⟩
    refine ⟨hClockA _ hsU,?_⟩
    have hIn := (hModel i q ((max_le_iff.mp (show max ‖q.1‖ ‖q.2‖ ≤ 1 from
      (mem_closedBall_zero_iff.mp hq))).1)
      ((max_le_iff.mp (show max ‖q.1‖ ‖q.2‖ ≤ 1 from (mem_closedBall_zero_iff.mp hq))).2)).1
    have hVis : ∀ᶠ t : MPt × (ℂ × ℂ) in 𝓝 (0,q), AtlasInChart Z.O (Z.Q t.1 i.2 i.1 t.2) i := by
      obtain ⟨W',hW',hhol⟩ := hZ.1.2.2.1
      obtain ⟨j,hj,hjD⟩ := hhol i.2 i.1 (0,q) ⟨mem_of_mem_nhds hW',trivial⟩
      have hj0 := hj.self_of_nhds
      have htr := h4b1_atlas_inChart_trans hZ.1.1 hj0 hIn
      filter_upwards [hj,hjD.continuousAt.preimage_mem_nhds
        ((hZ.1.1.2.1 j i).1.mem_nhds htr.1)] with t ht' ht''
      exact (hZ.1.1.2.2.2.2.2.2.1 _ _ _ _ ht' ht'').1
    have hm' := hm hMt.2.2.2.2.2.2.2.2.2.1 hMt.2.2.2.2.2.2.2.2.2.2.2.2
    have hsT : ContinuousAt (fun t : MPt × (ℂ × ℂ) => (s,t)) (0,q) :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hsT.preimage_mem_nhds (hU.mem_nhds hsU),hVis,continuousAt_fst.eventually hm']
      with t ht' htvis hmt
    obtain ⟨_,_,_,_,hz,hsame,hw,hphys,htr⟩ := hY (s,t) ht'
    rw [hw] at hphys htr
    exact hmt i t.2 hz htvis hsame hphys htr

  obtain ⟨z₀⟩ : Nonempty (CalibratedAffineTuple K5Chart) := ⟨(hc0 s₀ hsN).choose⟩
  let _ : Nonempty (CalibratedAffineTuple K5Chart) := ⟨z₀⟩
  choose! Z hzcal hzφ hzα hzc hze hzb hzg hzO hzmem hzQ hzd hzModel hzt using hc0
  obtain ⟨U,V₀,L,hU,hMU,hUN,hV₀,hKV,hVD,hL,hAtlas⟩ := hatlas src a ha u v
  have hk := (hCentral _ _ (hzcal s₀ hsN) (hzModel s₀ hsN)).1
  choose V₁ Y₁ hV₁ hK₁ _hsub₁ han₁ hs₁ hz₁ hl₁ using hsky P a u.W B ha hNorm.1
  let A := F × MPt
  let V₂ : K5Chart → Set (A × (ℂ × ℂ)) :=
    fun i => (fun t => (t.1,gc_q t.2)) ⁻¹' V₁ i
  let Y : K5Chart → A → ℂ × ℂ → P9Pt := fun i t q => Y₁ i (t,gc_q q)
  have hY := fun i => gc_lift M (V₁ i) (Y₁ i) (hV₁ i) (hK₁ i) (han₁ i) (hl₁ i)
  have hyy (i : K5Chart) (t : A) (q) (hq : (t,q) ∈ V₂ i) :
      AtlasSame (O t.1) (φ t.1) (Q0 t.1 t.2 i.2 i.1 q) (i,Y i t q) := by
    have h := hs₁ i (t,gc_q q) hq
    exact ⟨h.1,h.2⟩
  have hz0 (i : K5Chart) (s : F) (q) (hq : ((s,0),q) ∈ V₂ i) :
      Y i (s,0) q = ![0,0,q.1,0,q.2] := hz₁ i s (gc_q q) hq
  have hcores (p : F) (hp : p ∈ U) :
      IsHoloAtlas 5 (X p).1 (O p) (φ p) ∧
      (∀ᶠ x in 𝓝 (0 : MPt), IsSkyChartCompatible (O p) (φ p) (Q0 p x)) ∧
      IsSkyEmbedding (O p) (φ p) (Q0 p 0) ∧
      ∀ i j z, z ∈ K → z ∈ O p i j → φ p i j z ∈ K → CompactModelSkyOverlap i j z := by
    have hn := hUN hp
    have h := hInc p hn
    refine ⟨h.1,h.2.2.2.mono fun _ hs => hs.1,h.2.2.2.self_of_nhds.2.1,?_⟩
    intro i j z hkz ho hky
    obtain ⟨_,hu,_,hv⟩ := hCentral _ _ (hzcal p hn) (hzModel p hn)
    refine hv i j z hkz ?_ ?_
    · rw [hzO p hn];exact ⟨⟨ho,hu i z hkz⟩,hu j _ hky⟩
    · rw [hzφ p hn];exact hky
  obtain ⟨S,V,r,hS,hMS,hSU,hV,hK,hVV,hr,hEq⟩ :=
    hdescent M U V₀ V₂ Y L (fun i j s => φ s i j) (fun t => (X t).1) O Q0
      hM hU hMU hk hV₀ hKV (fun i => by
        refine ⟨(hY i).1,(hY i).2.1,?_⟩
        rintro ⟨p,x⟩ q hq
        have ha' := (hY i).2.2.1 ((p,x),q) hq
        refine ⟨ha'.continuousAt,?_,?_,hyy i _ _ hq⟩
        · exact ha'.comp (f := fun y => ((p,y),q))
            ((analyticAt_const.prod analyticAt_id).prod analyticAt_const)
        · intro hx;change x = 0 at hx; subst x;exact hz0 i p q hq)
      (fun i j => by
        obtain ⟨ho,hk',hb,_,hφ,_⟩ := hL i j
        refine ⟨ho,hk',?_⟩
        intro p hp z hz
        have h := hφ (p,z) ⟨hUN hp,hz⟩
        exact ⟨hb p (hUN hp) hz,h.continuousAt,h.comp (f := fun z => (p,z))
          (analyticAt_const.prod analyticAt_id)⟩)
      hcores
  let R := fun (s : F) i j => {z ∈ V | z ∈ L i j ∧ φ s i j z ∈ V}
  have hAt (s : F) (hs : s ∈ U) := gc_restrict V₀ V L (φ s) (α s) (c s) (d s)
    hV hVV (hAtlas s hs).1 (hAtlas s hs).2.1 (hAtlas s hs).2.2.1
  let J := ball (0 : ℂ × ℂ) r
  let T := closedBall (0 : ℂ × ℂ) r
  have hJT : J ⊆ T := ball_subset_closedBall
  have hIJ : I ⊆ J := closedBall_subset_ball hr
  have hyan (i : K5Chart) (t : A) (ht' : t ∈ S) (q : ℂ × ℂ) (hq : q ∈ T) :
      AnalyticAt ℂ (fun z : A × (ℂ × ℂ) => Y i z.1 z.2) (t,q) :=
    (hY i).2.2.1 (t,q) ((hEq t ht' i).1 q hq)
  obtain ⟨Q,hQ,hqA⟩ := hcharts S V r Y L φ hS hV hr
    (fun t ht' i => ⟨fun q hq => hyan i t ht' q (hJT hq),(hEq t ht' i).2⟩)
  let π := (njProj 2).prod (njProj 4)
  obtain ⟨S',hS',hMS',hSS',hDiff⟩ := hrank M S r π Y hM hS hMS hyan (by
    intro i p hp q hq
    have h0 : (p,(0 : MPt)) ∈ S := hMS ⟨hp,rfl⟩
    have hq' : ((p,(0 : MPt)),q) ∈ V₂ i := (hEq _ h0 i).1 q hq
    constructor
    · have hu : ContinuousAt (fun w : ℂ × ℂ => ((p,(0 : MPt)),w)) q :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hu.preimage_mem_nhds ((hY i).1.mem_nhds hq')] with w hw
      rw [hz0 i p w hw];rfl
    · refine gc_sub i.2 i.1 i _ q (hInc p (hMN hp)).2.2.2.self_of_nhds ?_
      have hu : ContinuousAt (fun w : MPt × (ℂ × ℂ) => ((p,w.1),w.2)) (0,q) :=
        (continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd
      exact Filter.mem_of_superset (hu.preimage_mem_nhds ((hY i).1.mem_nhds hq'))
        fun t ht' => hyy i (p,t.1) t.2 ht')

  let S₀ := {s : F | (s,(0 : MPt)) ∈ S'}
  let E := S' ∩ (Prod.fst ⁻¹' S₀)
  have ho₀ : IsOpen S₀ := hS'.preimage (continuous_id.prodMk continuous_const)
  have ho : IsOpen E := hS'.inter (ho₀.preimage continuous_fst)
  have hME : M ×ˢ {(0 : MPt)} ⊆ E := fun t ht' =>
    ⟨hMS' ht',hMS' ⟨ht'.1,rfl⟩⟩
  have hES : E ⊆ S := fun _ h => hSS' h.1
  have hEU (t : A) (ht' : t ∈ E) : t.1 ∈ U := (hSU (hES ht')).1
  have hSN (s : F) (hs : s ∈ S₀) : s ∈ N := hUN (hSU (hSS' hs)).1
  have hver (t : A) (ht' : t ∈ E) (b e q) :
      ∃ i, AtlasInChart (R t.1) (Q t.1 t.2 b e q) i := by
    obtain ⟨hv,w,hw,hpair,heq⟩ := (hQ t (hES ht')).2.1 b e q
    exact ⟨(Q t.1 t.2 b e q).1, ((hQ t (hES ht')).2.2.1 _ _ _ _).mpr
      ⟨w,hIJ hw,hpair,heq ▸ hv⟩⟩
  have hunit (t : A) (ht' : t ∈ E) (i : K5Chart) (q) (hq : q ∈ I) :
      AtlasInChart (R t.1) (Q t.1 t.2 i.2 i.1 q) i :=
    ((hQ t (hES ht')).2.2.1 _ _ _ _).mpr
      ⟨q,hIJ hq,⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩,(hEq _ (hES ht') i).2.1 q hq⟩
  have hentry (t : A) (ht' : t ∈ S) (b e q i)
      (hi : AtlasInChart (R t.1) (Q t.1 t.2 b e q) i) :
      ∃ w ∈ T, P1P1Same b e q i.2 i.1 w ∧ atlasCoord (φ t.1) (Q t.1 t.2 b e q) i = Y i t w := by
    obtain ⟨w,hw,he,_⟩ := ((hQ t ht').2.2.1 _ _ _ _).mp hi
    exact ⟨w,hJT hw,he,((hQ t ht').2.2.2 _ _ _ _ _ he hi).2.2⟩
  have hvisible (t : A) (ht' : t ∈ S) (b e q i)
      (hi : AtlasInChart (R t.1) (Q t.1 t.2 b e q) i) :
      ∀ᶠ z : MPt × (ℂ × ℂ) in 𝓝 (t.2,q), AtlasInChart (R t.1) (Q t.1 z.1 b e z.2) i := by
    have hco : ContinuousAt (fun z : MPt × (ℂ × ℂ) => ((t.1,z.1),z.2)) (t.2,q) :=
      (continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd
    exact Filter.mem_of_superset
      (hco.preimage_mem_nhds ((hqA b e i).1.mem_nhds (x := (t,q)) ⟨ht',hi⟩)) fun _ h => h.2
  let W := fun (s : F) => {x : MPt | (s,x) ∈ E}
  have hWo (s : F) : IsOpen (W s) := ho.preimage (continuous_const.prodMk continuous_id)
  have hw₀ (s : F) (hs : s ∈ S₀) : W s ∈ 𝓝 (0 : MPt) := (hWo _).mem_nhds ⟨hs,hs⟩
  have hhol (s : F) (b e) : IsAtlasHolOn (R s) (φ s) (W s ×ˢ univ)
      (fun y : MPt × (ℂ × ℂ) => Q s y.1 b e y.2) := by
    rintro ⟨x,q⟩ ⟨hx,_⟩
    obtain ⟨i,hi⟩ := hver (s,x) hx b e q
    refine ⟨i,hvisible _ (hES hx) b e _ _ hi,?_⟩
    have h := (hqA b e i).2 ((s,x),q) ⟨hES hx,hi⟩
    exact (h.comp (x := (x,q)) (f := fun y : MPt × (ℂ × ℂ) => ((s,y.1),y.2))
      ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)).differentiableAt
  let C : F → CalibratedAffineTuple K5Chart := fun s =>
    {Z s with U := fun _ => V, O := R s, phi := φ s, alpha := α s, c := c s, a := d s, Q := Q s}
  have hcal (s : F) (hs : s ∈ S₀) :
      IsCalibratedAffineObject (s.2 * a.label s.1) (C s) ∧
      ∃ g, CalibratedAffineRecovers (C s) g ∧ RayRecoversT (X s) g ∧
        IsMarkedEinsteinGerm (s.2 * a.label s.1) g := by
    have hn := hSN s hs
    obtain ⟨hR,hCo,hT⟩ := hAt s (hSU (hSS' hs)).1
    have horig := hInc s hn
    have hwe : ∀ᶠ x in 𝓝 (0 : MPt), x ∈ W s := hw₀ _ hs
    have hvisible' := hwe.mono fun x hx => hvisible (s,x) (hES hx)
    have hform := hzφ s hn
    have hexc : C s = {Z s with U := fun _ => V, O := R s, a := d s, Q := Q s} := by
      unfold C
      rw [← hform,← hzα s hn,← hzc s hn]
    rw [hexc]
    have hf : IsCalibratedAffineObject (s.2 * a.label s.1)
        {Z s with U := fun _ => V, O := R s, a := d s, Q := Q s} ∧
        ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b q i, AtlasInChart (R s) (Q s x a b q) i →
          AtlasInChart (Z s).O ((Z s).Q x a b q) i ∧
          atlasCoord (Z s).phi (Q s x a b q) i = atlasCoord (Z s).phi ((Z s).Q x a b q) i := by
      apply hfibre _ _ (X s).1 (O s) (Q0 s) _ _ _ _ (W s) r (fun i x q => Y i (s,x) q) (hzcal s hn)
      · rw [hform];exact horig.1
      · rw [hform];exact horig.2.2.2.mono fun _ h => h.1
      · rw [hform];exact hzO s hn
      · rw [hform];exact hzmem s hn
      · rw [hform];exact hzQ s hn
      · exact hzd s hn
      · rw [hform];exact hR
      · rw [hform,hzα s hn,hzc s hn];exact hCo
      · rw [hform,hzc s hn];exact hT
      · exact hw₀ s hs
      · rw [hform];exact hhol s
      · intro i q hq
        exact (hyan i (s,0) (hSS' hs) q hq).continuousAt.comp
          (f := fun t : MPt × (ℂ × ℂ) => ((s,t.1),t.2)) (x := (0,q))
          ((continuousAt_const.prodMk continuousAt_fst).prodMk continuousAt_snd)
      · rw [hform]
        intro x hx
        exact ⟨(hQ (s,x) (hES hx)).1,
          fun i q hq => hyy _ _ _ ((hEq _ (hES hx) i).1 _ hq),hentry _ (hES hx)⟩
    obtain ⟨g,hg,hr',he⟩ := hzg s hn
    exact ⟨hf.1,g,gc_recovers _ _ _ _ _ g hg hvisible' hf.2,hr',he⟩
  have hdarb (s : F) (hs : s ∈ S₀) : h4IsDarbouxCalibratedAffine (C s) :=
    fun i z hz w => hAlpha _ (hSN _ hs) i z (hVD i (hVV hz)) w
  have hAn (G : Set A) (hGo : IsOpen G) (hGS : G ⊆ S) (b e i) :
      let H := {z : A × (ℂ × ℂ) | z.1 ∈ G ∧ AtlasInChart (R z.1.1) (Q z.1.1 z.1.2 b e z.2) i}
      IsOpen H ∧ AnalyticOnNhd ℂ (fun z => atlasCoord (φ z.1.1)
        (Q z.1.1 z.1.2 b e z.2) i) H := by
    intro H
    have h := hqA b e i
    exact ⟨isOpen_iff_mem_nhds.mpr fun z hz =>
      Filter.mem_of_superset (inter_mem ((hGo.preimage continuous_fst).mem_nhds hz.1)
        (h.1.mem_nhds (x := z) ⟨hGS hz.1,hz.2⟩)) fun _ hw => ⟨hw.1,hw.2.2⟩,
      fun z hz => h.2 z ⟨hGS hz.1,hz.2⟩⟩

  have hpartial (t : A) (ht' : t ∈ E) :
      IsSkyEmbedding (R t.1) (φ t.1) (Q t.1 t.2) ∧
      (∀ a b z j, AtlasInChart (R t.1) (Q t.1 t.2 a b z) j → ∀ w : ℂ × ℂ,
        α t.1 j (atlasCoord (φ t.1) (Q t.1 t.2 a b z) j)
          (fderiv ℂ (fun z' => atlasCoord (φ t.1) (Q t.1 t.2 a b z') j) z w) = 0) ∧
      (∀ a b z j, AtlasInChart (R t.1) (Q t.1 t.2 a b z) j →
        Function.Surjective (fderiv ℂ (fun y : MPt × (ℂ × ℂ) =>
          atlasCoord (φ t.1) (Q t.1 y.1 a b y.2) j) (t.2,z))) := by
    have htS := hES ht'
    have hθ := hEU _ ht'
    have hv := hDiff t ht'.1
    refine hgeom V (R t.1) (φ t.1) (α t.1) (Q t.1) (fun i x => Y i (t.1,x)) t.2 r
      (hAt _ hθ).1 (hver t ht') (hvisible t htS) ?_ ?_
    · have h : ContinuousAt (fun x : MPt => (t.1,x)) t.2 := continuousAt_const.prodMk continuousAt_id
      exact Filter.mem_of_superset (h.preimage_mem_nhds (hS.mem_nhds htS))
        fun x hx => hentry (t.1,x) hx
    intro i
    refine ⟨(hv i).1,?_⟩
    intro q hq
    have ha' := hyan i t htS q hq
    exact ⟨(ha'.comp (f := fun w => (t,w)) (analyticAt_const.prod analyticAt_id)).differentiableAt,
      (ha'.comp (x := (t.2,q)) (f := fun w : MPt × (ℂ × ℂ) => ((t.1,w.1),w.2))
        ((analyticAt_const.prod analyticAt_fst).prod analyticAt_snd)).differentiableAt,
      ((hv i).2 q hq).1,((hv i).2 q hq).2,fun w => by
        have hq' := (hEq t htS i).1 q hq
        have hmem : Y i t q ∈ (X t.1).1 i := by
          have h := hyy i t q hq'
          have hAt₀ := (hInc t.1 (hUN hθ)).1
          let z := Q0 t.1 t.2 i.2 i.1 q
          have ee : φ t.1 z.1 i z.2 = Y i t q := h.2
          rw [← ee]
          exact (hAt₀.2.1 i _).2 (hAt₀.2.2.2.2.1 _ _ h.1)
        have hu : (X t.1).1 = B.D.chart :=
          (hNormalize _ (hΩB (hUN hθ).1) _ (ht _ (hUN hθ))).2.2.2.2.1.1
        rw [hu] at hmem
        rw [hAlpha _ (hUN hθ) i _ hmem]
        exact (hY i).2.2.2 _ _ hq' w⟩
  obtain ⟨B',δ,hB',hMB',hδ,hBE,hSky⟩ := hcomplete C M E hM ho hME (hAn E ho hES)
    (fun t ht' => by
      obtain ⟨hem,hleg,hsub⟩ := hpartial t ht'
      exact ⟨(hcal _ ht'.2).1.1,hdarb _ ht'.2,(hQ t (hES ht')).1,hem,hleg,hsub,
        hver t ht',hunit t ht'⟩)
  have hb₀ (s : F) (hs : s ∈ B') : s ∈ S₀ := (hBE (show (s,0) ∈ B' ×ˢ ball (0 : MPt) δ
    from ⟨hs,mem_ball_self hδ⟩)).2
  refine ⟨B',δ,r,V,L,C,Y,hB',hMB',fun s hs => hSN s (hb₀ s hs),hδ,hr,hV,hK,
    fun i => hVV.trans (hVD i),?_,?_,?_,?_,hAn _ (hB'.prod isOpen_ball) (hBE.trans hES),?_,?_⟩
  · intro i j
    exact ⟨(hL i j).1,(hL i j).2.1,(hL i j).2.2.1,(hL i j).2.2.2.2⟩
  · intro s hs
    have h := hb₀ s hs
    have h' := hSN s h
    have hU' : s ∈ U := (hSU (hSS' h)).1
    have onto (i j) : R s i j ⊆ {z ∈ V₀ | z ∈ L i j ∧ φ s i j z ∈ V₀} :=
      fun _ hw => ⟨hVV hw.1,hw.2.1,hVV hw.2.2⟩
    refine ⟨(hcal s h).1,hdarb s h,rfl,rfl,rfl,rfl,rfl,rfl,hze s h',hzb s h',
      (hcal s h).2,fun i j => (onto i j).trans ((hAtlas s hU').2.2.2.1 i j),
      fun i j l m q hq hj hl hm => (hAtlas s hU').2.2.2.2 _ _ _ _ q hq
        (onto i j hj) (onto i l hl) (onto i m hm),
      fun b e y hy => hhol s b e y ⟨hBE (show (s,y.1) ∈ _ from ⟨hs,hy.1⟩),hy.2⟩,
      fun x hx => hSky (s,x) ⟨hs,hx⟩⟩
  · intro i
    refine ⟨fun z hz => hyan i z.1 (hES (hBE hz.1)) z.2 hz.2,?_,?_⟩
    · intro s hs q hq
      exact hz0 i s q ((hEq (s,0) (hES (hBE ⟨hs,mem_ball_self hδ⟩)) i).1 q hq)
    · intro t ht'
      exact ⟨(hDiff _ (hBE ht').1 i).1,fun q hq =>
        hyy i _ _ ((hEq t (hES (hBE ht')) i).1 _ hq)⟩
  · intro t ht'
    exact ⟨hver _ (hBE ht'),hunit _ (hBE ht'),(hQ _ (hES (hBE ht'))).2.2⟩
  · intro i t hte v hv w
    have eq (z : K5Dir) : gc_q (z 0,z 1) = z := by
      funext a;fin_cases a <;> rfl
    have hmem := (hEq t (hES (hBE hte)) i).1 _ hv
    change (t,gc_q (v 0,v 1)) ∈ V₁ i at hmem
    rw [eq] at hmem
    simp only [Y,eq]
    exact hl₁ i _ hmem w
  · exact fun i s hs => hzt s (hMN hs) i hs

end ProjectiveTwistorEinsteinGerms.Cards
end
