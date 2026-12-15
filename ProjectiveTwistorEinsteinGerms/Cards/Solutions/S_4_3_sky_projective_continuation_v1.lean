module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_projective_continuation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_atlas_angular_composition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_chart_identity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_segre_projective_bijection
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Filter
open scoped Topology Matrix

private theorem projective_atlas_refl {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p : ι × (Fin 5 → ℂ)} (hp : p.2 ∈ U p.1) : AtlasSame O φ p p :=
  ⟨(ha.2.2.1 p.1).1.symm ▸ hp,(ha.2.2.1 p.1).2 _ hp⟩

private theorem projective_atlas_symm {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q : ι × (Fin 5 → ℂ)} (h : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hp,he⟩ := h
  refine ⟨?_,?_⟩
  · rw [← he]; exact ha.2.2.2.2.1 _ _ hp
  · rw [← he]; exact ha.2.2.2.2.2.1 _ _ _ hp

private theorem projective_atlas_trans {ι : Type} {U O φ} (ha : IsHoloAtlas (ι := ι) 5 U O φ)
    {p q r : ι × (Fin 5 → ℂ)} (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  obtain ⟨hp,he⟩ := h₁
  obtain ⟨hq,hf⟩ := h₂
  obtain ⟨hm,hcomp⟩ := ha.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hp (by rwa [he])
  exact ⟨hm,hcomp.symm.trans (by rwa [he])⟩

private theorem projective_null_diff (c : Bool × Bool) : Differentiable ℂ (nullDir c) := by
  have hs : ∀ (a : Bool) (s : SpinIndex), Differentiable ℂ (fun ζ : ℂ => p1Spinor a ζ s) := by
    intro a s
    unfold p1Spinor
    split_ifs <;> fun_prop
  intro z
  rw [differentiableAt_pi]
  intro p
  exact ((hs c.1 p.1 z.1).comp z differentiableAt_fst).mul
    ((hs c.2 p.2 z.2).comp z differentiableAt_snd)

private theorem projective_same_chart_overlap (a b : Bool) {x : ℂ} (hx : x ≠ 0) :
    P1Same a x b (if a = b then x else x⁻¹) := by
  by_cases h : a = b
  · exact Or.inl ⟨h,by simp [h]⟩
  · exact Or.inr ⟨h,hx,by simp [h]⟩

theorem S_4_3_sky_projective_continuation_v1 (hAngular : T_4_3_atlas_angular_composition)
    (hId : T_4_3_sky_chart_identity) (hBij : T_4_3_segre_projective_bijection)
    (hNull : T_4_2_null_readout) : T_4_3_sky_projective_continuation := by
  intro ι κ U V O φ U' O' φ' ha ha' hopen f hf Q Q' hc hc' hq hq' hcover B R hR hseed
  classical
  have hj := (hBij B hR).2
  have same (s : Bool × Bool) (z : ℂ × ℂ) : P1P1Same s.1 s.2 z s.1 s.2 z :=
    ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  have compare {s t : Bool × Bool} {z v : ℂ × ℂ} (h : P1P1Same s.1 s.2 z t.1 t.2 v)
      {d e : Bool × Bool} {w u : ℂ × ℂ} (hd : R s z d w) (he : R t v e u) :
      AtlasSame O' φ' (Q' d.1 d.2 w) (Q' e.1 e.2 u) :=
    hc' _ _ _ _ _ _ ((hj s z d w t v e u hd he).mp h)
  have allChart (s : Bool × Bool)
      (seed : ∃ z₀, ∀ᶠ z in 𝓝 z₀, ∃ d w, R s z d w ∧
        AtlasMapsTo O φ O' φ' V f (Q s.1 s.2 z) (Q' d.1 d.2 w)) :
      ∀ z d w, R s z d w → AtlasMapsTo O φ O' φ' V f (Q s.1 s.2 z) (Q' d.1 d.2 w) := by
    choose p hp hpV using hcover s.1 s.2
    choose d w hw using hR s
    let L := fun z => f (p z)
    let A := fun z => Q' (d z).1 (d z).2 (w z)
    have mL : ∀ z, AtlasMapsTo O φ O' φ' V f (Q s.1 s.2 z) (L z) := by
      intro z
      obtain ⟨k,hk⟩ := hf.2 (p z) (hpV z)
      have hmem : (L z).2 ∈ U' (L z).1 := (ha'.2.1 _ k).2 hk.1.self_of_nhds
      exact ⟨p z,hp z,hpV z,projective_atlas_refl ha' hmem⟩
    have dL : ∀ z, ∃ j, IsAtlasHolAt O' φ' L z j := fun z =>
      hAngular.2 ι κ U V O φ U' O' φ' ha ha' hopen f hf (Q s.1 s.2) L z
        (hq s.1 s.2 z) (Eventually.of_forall mL)
    let N := fun z => B (nullDir s z)
    have dN (z : ℂ × ℂ) : DifferentiableAt ℂ N z :=
      B.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp z (projective_null_diff s z)
    have dA : ∀ z, ∃ j, IsAtlasHolAt O' φ' A z j := by
      intro z
      let e := d z
      let p := (p1Hat e.1,p1Hat e.2)
      let sp := fun v => N v p
      have hn : sp z ≠ 0 := by
        obtain ⟨k,hk,hval⟩ := hw z
        change N z p ≠ 0
        change N z = k • nullDir e (w z) at hval
        rw [hval]
        simpa [p,nullDir,p1Spinor] using hk
      let T := fun v => (N v (p1Other e.1,p1Hat e.2) / sp v, N v (p1Hat e.1,p1Other e.2) / sp v)
      have der := differentiableAt_pi.mp (dN z)
      have hInv : DifferentiableAt ℂ (fun v => (N v p)⁻¹) z := (der p).inv hn
      have divAt (i : Index) : DifferentiableAt ℂ (fun v => N v i / sp v) z := by
        have heq : (fun v => N v i / sp v) = (fun v => N v i) * (fun v => (N v p)⁻¹) := by
          funext v
          simp [sp,div_eq_mul_inv]
        rw [heq]
        exact (der i).mul hInv
      have dt : DifferentiableAt ℂ T z := (divAt _).prodMk (divAt _)
      have hn' := (der p).continuousAt.eventually_ne hn
      obtain ⟨j,hj⟩ := hq' e.1 e.2 (T z)
      let C := fun v => Q' e.1 e.2 (T v)
      have dC : IsAtlasHolAt O' φ' C z j := by
        have hD : DifferentiableAt ℂ (fun v => atlasCoord φ' (Q' e.1 e.2 v) j) (T z) := hj.2
        exact ⟨dt.continuousAt.tendsto.eventually hj.1,hD.comp z dt⟩
      have hrep : ∀ᶠ v in 𝓝 z, AtlasSame O' φ' (A v) (C v) := by
        filter_upwards [hn'] with v hne
        have hnull : metricPair metric (N v) (N v) = 0 := by
          obtain ⟨k,hk,hval⟩ := hw v
          change N v = k • nullDir (d v) (w v) at hval
          rw [hval]
          simp only [metricPair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
          change k • k • metricPair metric (nullDir (d v) (w v)) (nullDir (d v) (w v)) = 0
          rw [hNull.1,smul_zero,smul_zero]
        have hrt : R s v e (T v) := ⟨sp v,hne,hNull.2 e (N v) hnull hne⟩
        exact compare (same s v) (hw v) hrt
      exact ⟨j,hAngular.1 κ U' O' φ' ha' C A z j dC hrep⟩
    obtain ⟨z₀,hz₀⟩ := seed
    have equality : ∀ z, AtlasSame O' φ' (L z) (A z) := by
      apply hId κ U' O' φ' ha' L A dL dA
      refine ⟨z₀,?_⟩
      filter_upwards [hz₀] with z hz
      obtain ⟨e,u,he,r,hr,hrV,hfR⟩ := hz
      have hs := projective_atlas_trans ha (projective_atlas_symm ha (hp z)) hr
      exact projective_atlas_trans ha' (hf.1 _ _ (hpV z) hrV hs)
        (projective_atlas_trans ha' hfR (compare (same s z) he (hw z)))
    intro z e u he
    exact ⟨p z,hp z,hpV z,projective_atlas_trans ha' (equality z) (compare (same s z) (hw z) he)⟩
  obtain ⟨s,z₀,hz₀⟩ := hseed
  have first := allChart s ⟨z₀,hz₀⟩
  intro t z d w htw
  apply allChart t _ z d w htw
  refine ⟨(1,1),?_⟩
  have ne₁ : ∀ᶠ v : ℂ × ℂ in 𝓝 (1,1), v.1 ≠ 0 :=
    (continuous_fst.continuousAt (x := ((1,1) : ℂ × ℂ))).eventually_ne one_ne_zero
  have ne₂ : ∀ᶠ v : ℂ × ℂ in 𝓝 (1,1), v.2 ≠ 0 :=
    (continuous_snd.continuousAt (x := ((1,1) : ℂ × ℂ))).eventually_ne one_ne_zero
  filter_upwards [ne₁,ne₂] with v h₁ h₂
  let u := (if t.1 = s.1 then v.1 else v.1⁻¹, if t.2 = s.2 then v.2 else v.2⁻¹)
  have eq : P1P1Same t.1 t.2 v s.1 s.2 u :=
    ⟨projective_same_chart_overlap _ _ h₁,projective_same_chart_overlap _ _ h₂⟩
  obtain ⟨e,a,he⟩ := hR t v
  obtain ⟨b,c,hh⟩ := hR s u
  obtain ⟨p,hp,hpV,hm⟩ := first u b c hh
  refine ⟨e,a,he,p,projective_atlas_trans ha (hc _ _ _ _ _ _ eq) hp,hpV,?_⟩
  have e' := projective_atlas_symm ha' (compare eq he hh)
  exact projective_atlas_trans ha' hm e'

end ProjectiveTwistorEinsteinGerms.Cards
