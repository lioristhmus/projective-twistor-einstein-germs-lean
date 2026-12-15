module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_aff_near_match_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_symmetry_and_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_joint_holo_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_affine_recognition_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood

/-!
# Proof of S3.1b2b1a1: Pointwise Schwarz Hit-Flow Symmetry & Near-Origin Comparison Match
(`S_h_4c2d_lorentz_aff_near_match_v1_v1`)
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### 1. Conjugation, Atlas, and `nullDir` / `P1P1Same` Micro-Helpers -/

private lemma s31b2b1a1_conjVec_invol {n : ℕ} (v : Fin n → ℂ) : conjVec (conjVec v) = v := by
  funext i; simp [conjVec]

private lemma s31b2b1a1_sigma_invol (x : Point) : LorentzWavePair.sigma (LorentzWavePair.sigma x) = x := by
  funext ⟨a, b⟩; simp [LorentzWavePair.sigma]

private lemma s31b2b1a1_sigma_add (x y : Point) :
    LorentzWavePair.sigma (x + y) = LorentzWavePair.sigma x + LorentzWavePair.sigma y := by
  funext a; simp [LorentzWavePair.sigma]

private lemma s31b2b1a1_sigma_smul (c : ℂ) (x : Point) :
    LorentzWavePair.sigma (c • x) = star c • LorentzWavePair.sigma x := by
  funext a; simp [LorentzWavePair.sigma]

private lemma s31b2b1a1_sigma_norm (x : Point) : ‖LorentzWavePair.sigma x‖ = ‖x‖ := by
  simp only [Pi.norm_def]; congr 1
  refine le_antisymm (Finset.sup_le fun a _ => ?_) (Finset.sup_le fun a _ => ?_)
  · simpa [LorentzWavePair.sigma, nnnorm_star] using
      Finset.le_sup (f := fun b : Index => ‖x b‖₊) (Finset.mem_univ a.swap)
  · simpa [LorentzWavePair.sigma, nnnorm_star] using
      Finset.le_sup (f := fun b : Index => ‖LorentzWavePair.sigma x b‖₊) (Finset.mem_univ a.swap)

private lemma s31b2b1a1_sigma_cont : Continuous LorentzWavePair.sigma :=
  continuous_pi fun a => continuous_star.comp (continuous_apply a.swap)

private lemma s31b2b1a1_sigmaMatrix_invol (M : Matrix Index Index ℂ) :
    LorentzWavePair.sigmaMatrix (LorentzWavePair.sigmaMatrix M) = M := by
  ext a b; simp [LorentzWavePair.sigmaMatrix]

private lemma s31b2b1a1_sigmaMatrix_mulVec (M : Matrix Index Index ℂ) (v : Point) :
    (LorentzWavePair.sigmaMatrix M).mulVec (LorentzWavePair.sigma v) = LorentzWavePair.sigma (M.mulVec v) := by
  funext a
  simp only [Matrix.mulVec, dotProduct, LorentzWavePair.sigmaMatrix, LorentzWavePair.sigma,
    Fintype.sum_prod_type, Fin.sum_univ_two, Prod.swap, map_add, map_mul]
  ring

private lemma s31b2b1a1_metricPair_sigma (M : Matrix Index Index ℂ) (u v : Point) :
    metricPair (LorentzWavePair.sigmaMatrix M) (LorentzWavePair.sigma u) (LorentzWavePair.sigma v) =
      star (metricPair M u v) := by
  simp only [metricPair, s31b2b1a1_sigmaMatrix_mulVec, dotProduct, LorentzWavePair.sigma,
    Fintype.sum_prod_type, Fin.sum_univ_two, Prod.swap, Complex.star_def, map_add, map_mul]
  ring

private lemma s31b2b1a1_h4LorentzRayInv_invol (w : Fin 5 → ℂ) :
    h4LorentzRayInvV1 (h4LorentzRayInvV1 w) = w := by
  funext i; fin_cases i <;> simp [h4LorentzRayInvV1]

private lemma s31b2b1a1_hitBase_lorentzInv (c : Bool × Bool) (w : Fin 5 → ℂ) :
    hitBase c.swap (h4LorentzRayInvV1 w) = LorentzWavePair.sigma (hitBase c w) := by
  funext ⟨a, b⟩; rcases c with ⟨c1, c2⟩
  cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;>
    simp [hitBase, h4LorentzRayInvV1, LorentzWavePair.sigma, p1Hat, p1Other]

private lemma s31b2b1a1_nullDir_lorentzInv (c : Bool × Bool) (w : Fin 5 → ℂ) :
    nullDir c.swap (hitDir (h4LorentzRayInvV1 w)) = LorentzWavePair.sigma (nullDir c (hitDir w)) := by
  funext ⟨a, b⟩; rcases c with ⟨c1, c2⟩
  cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;>
    simp [nullDir, hitDir, h4LorentzRayInvV1, LorentzWavePair.sigma, p1Spinor, p1Hat, mul_comm]

private lemma s31b2b1a1_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) : AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s31b2b1a1_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hm, hc⟩ := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)
  exact ⟨hm, hc.symm.trans (h1.2.symm ▸ h2.2)⟩

private lemma s31b2b1a1_atlasSame_inChart {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt}
    (h : AtlasSame O φ p q) (j : ι) :
    (AtlasInChart O p j ↔ AtlasInChart O q j) ∧
      (AtlasInChart O p j → atlasCoord φ p j = atlasCoord φ q j) := by
  constructor
  · exact ⟨fun hp => (hA.2.2.2.2.2.2.1 q.1 p.1 j q.2 (s31b2b1a1_atlasSame_symm hA h).1
        ((s31b2b1a1_atlasSame_symm hA h).2.symm ▸ hp)).1,
      fun hq => (hA.2.2.2.2.2.2.1 p.1 q.1 j p.2 h.1 (h.2.symm ▸ hq)).1⟩
  · intro hp
    have hq := (hA.2.2.2.2.2.2.1 q.1 p.1 j q.2 (s31b2b1a1_atlasSame_symm hA h).1
      ((s31b2b1a1_atlasSame_symm hA h).2.symm ▸ hp)).1
    have h3 := hA.2.2.2.2.2.2.1 p.1 q.1 j p.2 h.1 (h.2.symm ▸ hq)
    unfold atlasCoord; rw [← h3.2, h.2]

private lemma s31b2b1a1_atlasSame_conj {ι : Type} {C : CalibratedAffineTuple ι} {p q : ι × P9Pt} :
    AtlasSame (conjCalibratedAffineTuple C).O (conjCalibratedAffineTuple C).phi
      (conjAtlasPt p) (conjAtlasPt q) ↔ AtlasSame C.O C.phi p q := by
  simp only [AtlasSame, conjCalibratedAffineTuple, conjAtlasPt, Set.mem_preimage, s31b2b1a1_conjVec_invol]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by simpa [s31b2b1a1_conjVec_invol] using congrArg conjVec h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1, by rw [h2]⟩⟩

private lemma s31b2b1a1_atlasInChart_conj {ι : Type} {C : CalibratedAffineTuple ι} {p : ι × P9Pt} {j : ι} :
    AtlasInChart (conjCalibratedAffineTuple C).O (conjAtlasPt p) j ↔ AtlasInChart C.O p j := by
  simp [AtlasInChart, conjCalibratedAffineTuple, conjAtlasPt, s31b2b1a1_conjVec_invol]

private lemma s31b2b1a1_atlasCoord_conj {ι : Type} {C : CalibratedAffineTuple ι} (p : ι × P9Pt) (j : ι) :
    atlasCoord (conjCalibratedAffineTuple C).phi (conjAtlasPt p) j = conjVec (atlasCoord C.phi p j) := by
  simp [atlasCoord, conjCalibratedAffineTuple, conjAtlasPt, s31b2b1a1_conjVec_invol]

private lemma s31b2b1a1_p1Same_of_spinor_prop {a1 a2 : Bool} {z1 z2 t : ℂ} (ht : t ≠ 0)
    (h : ∀ s : Fin 2, p1Spinor a1 z1 s = t * p1Spinor a2 z2 s) :
    P1Same a1 z1 a2 z2 := by
  have h0 := h 0; have h1 := h 1
  cases a1 <;> cases a2 <;> simp [p1Spinor, p1Hat] at h0 h1
  · exact Or.inl ⟨rfl, by rw [← h0, one_mul] at h1; exact h1⟩
  · have hz1 : z1 ≠ 0 := fun hz => by rw [hz] at h1; exact ht h1.symm
    exact Or.inr ⟨by decide, hz1, by rw [h1]; exact eq_inv_of_mul_eq_one_right h0.symm⟩
  · have hz1 : z1 ≠ 0 := fun hz => by rw [hz] at h0; exact ht h0.symm
    exact Or.inr ⟨by decide, hz1, by rw [h0]; exact eq_inv_of_mul_eq_one_right h1.symm⟩
  · exact Or.inl ⟨rfl, by rw [← h1, one_mul] at h0; exact h0⟩

private lemma s31b2b1a1_p1p1Same_of_nullDir_prop {a1 b1 a2 b2 : Bool} {z1 z2 : ℂ × ℂ} {t : ℂ} (ht : t ≠ 0)
    (h : ∀ q : Index, nullDir (a1, b1) z1 q = t * nullDir (a2, b2) z2 q) :
    P1P1Same a1 b1 z1 a2 b2 z2 := by
  have hhat2 : p1Spinor a2 z2.1 (p1Hat a2) = 1 := by cases a2 <;> simp [p1Spinor, p1Hat]
  have hhat2b : p1Spinor b2 z2.2 (p1Hat b2) = 1 := by cases b2 <;> simp [p1Spinor, p1Hat]
  have hhat1 : p1Spinor a1 z1.1 (p1Hat a1) = 1 := by cases a1 <;> simp [p1Spinor, p1Hat]
  have hhat1b : p1Spinor b1 z1.2 (p1Hat b1) = 1 := by cases b1 <;> simp [p1Spinor, p1Hat]
  have h2ne1 : p1Spinor a2 z2.1 (p1Hat a1) ≠ 0 := fun h0 => by
    have := h (p1Hat a1, p1Hat b1); simp [nullDir, hhat1, hhat1b, h0] at this
  have h2ne2 : p1Spinor b2 z2.2 (p1Hat b1) ≠ 0 := fun h0 => by
    have := h (p1Hat a1, p1Hat b1); simp [nullDir, hhat1, hhat1b, h0] at this
  refine ⟨s31b2b1a1_p1Same_of_spinor_prop (mul_ne_zero ht h2ne2) fun s => ?_,
    s31b2b1a1_p1Same_of_spinor_prop (mul_ne_zero ht h2ne1) fun s => ?_⟩
  · have := h (s, p1Hat b1); simp only [nullDir, hhat1b, mul_one] at this; rw [this]; ring
  · have := h (p1Hat a1, s); simp only [nullDir, hhat1, one_mul] at this; rw [this]; ring

private lemma s31b2b1a1_tau_eq_of_p1p1Same {ι : Type} {C : CalibratedAffineTuple ι} {x : MPt}
    (hA : IsHoloAtlas 5 C.U C.O C.phi) (hSky : IsSkyAt C.O C.phi C.alpha C.c C.Q x)
    (hFlip1 : ∀ (b : Bool) (z : ℂ × ℂ) (i : ι), z.1 ≠ 0 →
      AtlasInChart C.O (C.Q x false b z) i → AtlasInChart C.O (C.Q x true b (z.1⁻¹, z.2)) i →
      C.tau x false b z i = C.tau x true b (z.1⁻¹, z.2) i)
    (hFlip2 : ∀ (ab1 : Bool) (z : ℂ × ℂ) (i : ι), z.2 ≠ 0 →
      AtlasInChart C.O (C.Q x ab1 false z) i → AtlasInChart C.O (C.Q x ab1 true (z.1, z.2⁻¹)) i →
      C.tau x ab1 false z i = C.tau x ab1 true (z.1, z.2⁻¹) i)
    {a1 b1 a2 b2 : Bool} {z1 z2 : ℂ × ℂ} {i : ι}
    (hp : P1P1Same a1 b1 z1 a2 b2 z2)
    (hi1 : AtlasInChart C.O (C.Q x a1 b1 z1) i) :
    C.tau x a1 b1 z1 i = C.tau x a2 b2 z2 i := by
  have hmid : AtlasInChart C.O (C.Q x a2 b1 (z2.1, z1.2)) i :=
    (s31b2b1a1_atlasSame_inChart hA (hSky.1 a1 b1 z1 a2 b1 (z2.1, z1.2) ⟨hp.1, Or.inl ⟨rfl, rfl⟩⟩) i).1.mp hi1
  have hhi2 : AtlasInChart C.O (C.Q x a2 b2 z2) i :=
    (s31b2b1a1_atlasSame_inChart hA (hSky.1 a1 b1 z1 a2 b2 z2 hp) i).1.mp hi1
  have hstep1 : C.tau x a1 b1 z1 i = C.tau x a2 b1 (z2.1, z1.2) i := by
    rcases hp.1 with ⟨rfl, hz⟩ | ⟨hne, hz0, hz⟩
    · have hzeq : (z2.1, z1.2) = z1 := Prod.ext hz.symm rfl
      rw [hzeq]
    · cases a1 <;> cases a2
      · exact absurd rfl hne
      · rw [hz]; exact hFlip1 b1 z1 i hz0 hi1 (by rwa [← hz])
      · have hz20 : z2.1 ≠ 0 := by rw [hz]; exact inv_ne_zero hz0
        have hinv : z2.1⁻¹ = z1.1 := by rw [hz, inv_inv]
        have := hFlip1 b1 (z2.1, z1.2) i hz20 hmid (by simpa [hinv] using hi1)
        simpa [hinv] using this.symm
      · exact absurd rfl hne
  have hstep2 : C.tau x a2 b1 (z2.1, z1.2) i = C.tau x a2 b2 z2 i := by
    rcases hp.2 with ⟨rfl, hz⟩ | ⟨hne, hz0, hz⟩
    · have hzeq : (z2.1, z1.2) = z2 := Prod.ext rfl hz
      rw [hzeq]
    · cases b1 <;> cases b2
      · exact absurd rfl hne
      · have hzeq : (z2.1, z1.2⁻¹) = z2 := Prod.ext rfl hz.symm
        rw [← hzeq]; exact hFlip2 a2 (z2.1, z1.2) i hz0 hmid (by rwa [hzeq])
      · have hz20 : z2.2 ≠ 0 := by rw [hz]; exact inv_ne_zero hz0
        have hinv : z2.2⁻¹ = z1.2 := by rw [hz, inv_inv]
        have := hFlip2 a2 z2 i hz20 hhi2 (by simpa [hinv] using hmid)
        simpa [hinv] using this.symm
      · exact absurd rfl hne
  exact hstep1.trans hstep2

/-! ### 2. Conjugation Derivative & `skyKod` / Isometry Transport -/

private lemma s31b2b1a1_hasFDerivAt_conj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (cE : E → E) (hcE_add : ∀ x y, cE (x + y) = cE x + cE y)
    (hcE_smul : ∀ (a : ℂ) (x : E), cE (a • x) = star a • cE x)
    (hcE_norm : ∀ x, ‖cE x‖ = ‖x‖) (hcE_inv : ∀ x, cE (cE x) = x)
    (cF : F → F) (hcF_add : ∀ x y, cF (x + y) = cF x + cF y)
    (hcF_smul : ∀ (a : ℂ) (x : F), cF (a • x) = star a • cF x)
    (hcF_norm : ∀ x, ‖cF x‖ = ‖x‖)
    {g : E → F} {x : E} {L : E →L[ℂ] F} (hg : HasFDerivAt g L x) :
    let Lbar : E →L[ℂ] F :=
      { toFun := fun v => cF (L (cE v))
        map_add' := fun u v => by simp [hcE_add, map_add, hcF_add]
        map_smul' := fun a v => by simp [hcE_smul, map_smul, hcF_smul]
        cont := by
          have hcE_sub : ∀ u v, cE (u - v) = cE u - cE v := fun u v => by
            have := hcE_add (u - v) v; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
          have hcF_sub : ∀ u v, cF (u - v) = cF u - cF v := fun u v => by
            have := hcF_add (u - v) v; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
          have hcE_c : Continuous cE := continuous_iff_continuousAt.mpr fun u =>
            Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun v hv => by simpa [dist_eq_norm, ← hcE_sub, hcE_norm] using hv⟩
          have hcF_c : Continuous cF := continuous_iff_continuousAt.mpr fun u =>
            Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun v hv => by simpa [dist_eq_norm, ← hcF_sub, hcF_norm] using hv⟩
          exact hcF_c.comp (L.continuous.comp hcE_c) }
    HasFDerivAt (fun y => cF (g (cE y))) Lbar (cE x) := by
  intro Lbar
  have hcE_sub : ∀ u v, cE (u - v) = cE u - cE v := fun u v => by
    have := hcE_add (u - v) v; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
  have hcF_sub : ∀ u v, cF (u - v) = cF u - cF v := fun u v => by
    have := hcF_add (u - v) v; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
  have hcE_c : Continuous cE := continuous_iff_continuousAt.mpr fun u =>
    Metric.continuousAt_iff.mpr fun ε hε => ⟨ε, hε, fun v hv => by simpa [dist_eq_norm, ← hcE_sub, hcE_norm] using hv⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hcE0 : cE 0 = 0 := by simpa using hcE_smul 0 0
  have hComp := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg).comp_tendsto
    (by simpa [hcE0] using hcE_c.continuousAt (x := (0 : E)).tendsto)
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [Asymptotics.isLittleO_iff.mp hComp hε] with h hh
  have hnorm : ‖cF (g (cE (cE x + h))) - cF (g (cE (cE x))) - Lbar h‖ = ‖g (x + cE h) - g x - L (cE h)‖ := by
    change ‖cF (g (cE (cE x + h))) - cF (g (cE (cE x))) - cF (L (cE h))‖ = _
    rw [hcE_add, hcE_inv, ← hcF_sub, ← hcF_sub, hcF_norm]
  rw [hnorm, ← hcE_norm h]; exact hh

private lemma s31b2b1a1_fderiv_conjBaseMap {f : Point → Point} {x : Point} (hf : DifferentiableAt ℂ f x)
    (v : Point) :
    fderiv ℂ (conjBaseMap f) (LorentzWavePair.sigma x) (LorentzWavePair.sigma v) =
      LorentzWavePair.sigma (fderiv ℂ f x v) := by
  have hfd := s31b2b1a1_hasFDerivAt_conj LorentzWavePair.sigma s31b2b1a1_sigma_add s31b2b1a1_sigma_smul
    s31b2b1a1_sigma_norm s31b2b1a1_sigma_invol LorentzWavePair.sigma s31b2b1a1_sigma_add s31b2b1a1_sigma_smul
    s31b2b1a1_sigma_norm hf.hasFDerivAt
  change fderiv ℂ (fun y => LorentzWavePair.sigma (f (LorentzWavePair.sigma y))) (LorentzWavePair.sigma x) _ = _
  rw [hfd.fderiv]; change LorentzWavePair.sigma (fderiv ℂ f x (LorentzWavePair.sigma (LorentzWavePair.sigma v))) = _
  rw [s31b2b1a1_sigma_invol]

private lemma s31b2b1a1_skyKod_conj {ι : Type} {C : CalibratedAffineTuple ι} {y v : MPt}
    {a b : Bool} {z : ℂ × ℂ} {j : ι}
    (hdiff : DifferentiableAt ℂ (fun y' : MPt => atlasCoord C.phi (C.Q y' b a (conjAngular z)) j) y) :
    skyKod (conjCalibratedAffineTuple C).phi (conjCalibratedAffineTuple C).alpha
        (conjCalibratedAffineTuple C).Q (LorentzWavePair.sigma y) (LorentzWavePair.sigma v) a b z j =
      star (skyKod C.phi C.alpha C.Q y v b a (conjAngular z) j) := by
  have hc5_add : ∀ u w : P9Pt, conjVec (u + w) = conjVec u + conjVec w := fun u w => by ext i; simp [conjVec]
  have hc5_smul : ∀ (c : ℂ) (u : P9Pt), conjVec (c • u) = star c • conjVec u := fun c u => by ext i; simp [conjVec]
  have hc5_norm : ∀ u : P9Pt, ‖conjVec u‖ = ‖u‖ := fun u => by simp only [Pi.norm_def, conjVec, nnnorm_star]
  have hfd := s31b2b1a1_hasFDerivAt_conj LorentzWavePair.sigma s31b2b1a1_sigma_add s31b2b1a1_sigma_smul
    s31b2b1a1_sigma_norm s31b2b1a1_sigma_invol conjVec hc5_add hc5_smul hc5_norm hdiff.hasFDerivAt
  have heq_fun : (fun y' : MPt => atlasCoord (conjCalibratedAffineTuple C).phi
        ((conjCalibratedAffineTuple C).Q y' a b z) j) =
      (fun y' : MPt => conjVec (atlasCoord C.phi (C.Q (LorentzWavePair.sigma y') b a (conjAngular z)) j)) := by
    ext y' r; exact congrFun (s31b2b1a1_atlasCoord_conj (C.Q (LorentzWavePair.sigma y') b a (conjAngular z)) j) r
  have hconjCLM : ∀ (L : P9Pt →L[ℂ] ℂ) (w : P9Pt), conjCLM L (conjVec w) = star (L w) := fun L w => by
    have hw : w = ∑ r : Fin 5, w r • Pi.single r (1 : ℂ) := by
      funext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw, map_sum]
    simp [conjCLM, conjVec, map_smul, smul_eq_mul, mul_comm]
  unfold skyKod
  rw [heq_fun, hfd.fderiv]
  change conjCLM (C.alpha j (conjVec (atlasCoord (conjCalibratedAffineTuple C).phi ((conjCalibratedAffineTuple C).Q (LorentzWavePair.sigma y) a b z) j)))
      (conjVec (fderiv ℂ (fun y' => atlasCoord C.phi (C.Q y' b a (conjAngular z)) j) y (LorentzWavePair.sigma (LorentzWavePair.sigma v)))) = _
  rw [s31b2b1a1_sigma_invol,
    show (conjCalibratedAffineTuple C).Q (LorentzWavePair.sigma y) a b z = conjAtlasPt (C.Q y b a (conjAngular z)) by
      simp [conjCalibratedAffineTuple, s31b2b1a1_sigma_invol],
    s31b2b1a1_atlasCoord_conj, s31b2b1a1_conjVec_invol, hconjCLM]

private lemma s31b2b1a1_calRec_to_nullPair {ι : Type} {C : CalibratedAffineTuple ι}
    {x : MPt} {Gmat : Matrix Index Index ℂ}
    (hRec : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
      ∀ (v : MPt) (w : ℂ × ℂ),
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 ab1 ab2 y.2) i) (x, z) (v, w) = 0 →
        ∀ u : MPt, metricPair Gmat v u = affineVerticalPairing C x ab1 ab2 z i v w u)
    (hLeg : ∀ (a b : Bool) (z : ℂ × ℂ) (j : ι), AtlasInChart C.O (C.Q x a b z) j →
      ∀ w : ℂ × ℂ, C.alpha j (atlasCoord C.phi (C.Q x a b z) j)
        (fderiv ℂ (fun z' => atlasCoord C.phi (C.Q x a b z') j) z w) = 0)
    (hQdiff : ∀ (a b : Bool) (z : ℂ × ℂ) (j : ι), AtlasInChart C.O (C.Q x a b z) j →
      DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 a b y.2) j) (x, z))
    (hTauNz : ∀ (a b : Bool) (z : ℂ × ℂ) (j : ι), AtlasInChart C.O (C.Q x a b z) j →
      ∀ (v : MPt) (w : ℂ × ℂ),
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 a b y.2) j) (x, z) (v, w) = 0 →
        (v, w) ≠ 0 →
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 a b y.2 j) (x, z) (v, w) ≠ 0) :
    ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x a b z) i →
      ∃ c : ℂ, c ≠ 0 ∧ ∃ v : MPt, metricPair Gmat v v = 0 ∧
        ∀ u : MPt, metricPair Gmat v u = c * skyKod C.phi C.alpha C.Q x u a b z i := by
  intro a b z i hi
  let L : (MPt × (ℂ × ℂ)) →L[ℂ] P9Pt :=
    fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q y.1 a b y.2) i) (x, z)
  have hfr : Module.finrank ℂ P9Pt < Module.finrank ℂ (MPt × (ℂ × ℂ)) := by
    simp [Module.finrank_prod, Fintype.card_prod]
  have hker_ne : LinearMap.ker L.toLinearMap ≠ ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    have hrg : Module.finrank ℂ (LinearMap.range L.toLinearMap) ≤ Module.finrank ℂ P9Pt := Submodule.finrank_le _
    intro hbot; rw [hbot, finrank_bot, add_zero] at hrn; omega
  obtain ⟨vw, hvw_ker, hvw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hvw0 : L vw = 0 := hvw_ker
  refine ⟨_, hTauNz a b z i hi vw.1 vw.2 hvw0 hvw_ne, vw.1, ?_, fun u => hRec a b z i hi vw.1 vw.2 hvw0 u⟩
  rw [hRec a b z i hi vw.1 vw.2 hvw0 vw.1]; unfold affineVerticalPairing
  have hdiff := hQdiff a b z i hi
  have hsplit : fderiv ℂ (fun y => atlasCoord C.phi (C.Q y a b z) i) x vw.1 +
      fderiv ℂ (fun z' => atlasCoord C.phi (C.Q x a b z') i) z vw.2 = 0 := by
    have h1 : fderiv ℂ (fun y => atlasCoord C.phi (C.Q y a b z) i) x vw.1 = L (vw.1, 0) := by
      have hc := hdiff.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℂ) x z)
      rw [show (fun y : MPt => atlasCoord C.phi (C.Q y a b z) i) =
          (fun p : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q p.1 a b p.2) i) ∘ (fun y => (y, z)) from rfl, hc.fderiv]; rfl
    have h2 : fderiv ℂ (fun z' => atlasCoord C.phi (C.Q x a b z') i) z vw.2 = L (0, vw.2) := by
      have hc := hdiff.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℂ) x z)
      rw [show (fun z' : ℂ × ℂ => atlasCoord C.phi (C.Q x a b z') i) =
          (fun p : MPt × (ℂ × ℂ) => atlasCoord C.phi (C.Q p.1 a b p.2) i) ∘ (fun z' => (x, z')) from rfl, hc.fderiv]; rfl
    rw [h1, h2, ← map_add, show (vw.1, (0 : ℂ × ℂ)) + (0, vw.2) = vw from Prod.ext (add_zero _) (zero_add _)]
    exact hvw0
  have hsk0 : skyKod C.phi C.alpha C.Q x vw.1 a b z i = 0 := by
    unfold skyKod
    have hsum := congrArg (C.alpha i (atlasCoord C.phi (C.Q x a b z) i)) hsplit
    rw [map_add, map_zero, hLeg a b z i hi vw.2, add_zero] at hsum; exact hsum
  rw [hsk0, mul_zero]

private lemma s31b2b1a1_atlasHolAt_change {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hA : IsHoloAtlas 5 U O φ) {f : E → ι × P9Pt} {x : E} {k0 j : ι}
    (hk0 : IsAtlasHolAt O φ f x k0) (hj : AtlasInChart O (f x) j) :
    IsAtlasHolAt O φ f x j := by
  have hsym1 := hA.2.2.2.2.1 _ k0 hk0.1.self_of_nhds
  have hsym2 := hA.2.2.2.2.2.1 _ k0 _ hk0.1.self_of_nhds
  have hk0j : atlasCoord φ (f x) k0 ∈ O k0 j :=
    (hA.2.2.2.2.2.2.1 k0 _ j _ hsym1 (by rwa [hsym2])).1
  have hev : ∀ᶠ y in 𝓝 x, AtlasInChart O (f y) j ∧ atlasCoord φ (f y) j = φ k0 j (atlasCoord φ (f y) k0) := by
    filter_upwards [hk0.1, hk0.2.continuousAt.preimage_mem_nhds ((hA.2.1 k0 j).1.mem_nhds hk0j)] with y h1 h2
    have h3 := hA.2.2.2.2.2.2.1 _ k0 j _ h1 h2; exact ⟨h3.1, h3.2.symm⟩
  exact ⟨hev.mono fun _ h => h.1,
    (((hA.2.2.2.1 k0 j).differentiableAt ((hA.2.1 k0 j).1.mem_nhds hk0j)).comp x hk0.2).congr_of_eventuallyEq
      (hev.mono fun _ h => h.2)⟩

private lemma s31b2b1a1_pullback_metricPair (χ : Point → Point) (g : MetricField) (x u v : Point) :
    metricPair (ActualNonlinearMetricPullback.pullback χ g x) u v =
      metricPair (g (χ x)) (fderiv ℂ χ x u) (fderiv ℂ χ x v) := by
  have hmul : ∀ w : Point, (ActualNonlinearMetricPullback.jacobian χ x).mulVec w = fderiv ℂ χ x w := fun w => by
    simp [ActualNonlinearMetricPullback.jacobian]
  unfold ActualNonlinearMetricPullback.pullback metricPair
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, hmul u, hmul v]

private lemma s31b2b1a1_schwarz_point_an (hOsg : T_holo_osgood) {ρ : ℝ}
    {φ : Point → Point} (hφ : AnalyticOnNhd ℂ φ (Metric.ball (0 : Point) ρ)) :
    AnalyticOnNhd ℂ (conjBaseMap φ) (Metric.ball (0 : Point) ρ) := by
  have hcoord : ∀ a : Index, AnalyticOnNhd ℂ (fun x : Point => conjBaseMap φ x a) (Metric.ball (0 : Point) ρ) := by
    intro a
    refine hOsg Point (Metric.ball (0 : Point) ρ) (fun x => conjBaseMap φ x a) Metric.isOpen_ball fun x hx => ?_
    have hσx : LorentzWavePair.sigma x ∈ Metric.ball (0 : Point) ρ := by
      simpa [Metric.mem_ball, dist_zero_right, s31b2b1a1_sigma_norm] using hx
    have hfd := s31b2b1a1_hasFDerivAt_conj LorentzWavePair.sigma s31b2b1a1_sigma_add s31b2b1a1_sigma_smul
      s31b2b1a1_sigma_norm s31b2b1a1_sigma_invol LorentzWavePair.sigma s31b2b1a1_sigma_add s31b2b1a1_sigma_smul
      s31b2b1a1_sigma_norm (hφ _ hσx).differentiableAt.hasFDerivAt
    rw [s31b2b1a1_sigma_invol] at hfd
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).hasFDerivAt.comp x hfd).differentiableAt.differentiableWithinAt
  intro x hx; exact AnalyticAt.pi fun a => hcoord a x hx

/-! ### 3. Main Theorem Assembly -/

theorem S_h_4c2d_lorentz_aff_near_match_v1_v1
    (hB1 : T_h_4c2d_lorentz_hit_symmetry_and_readout_v1)
    (hA0b : T_h_4c2d_lorentz_hit_joint_holo_v1)
    (h57rec : T_5_7_affine_recognition_v1)
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hOsg : T_holo_osgood) :
    T_h_4c2d_lorentz_aff_near_match_v1 := by
  have hFwd : ∀ {ρ_N r_N Tm_N : ℝ} {gN_A gN_B F_A F_B : Point → Matrix Index Index ℂ}
      {γ_A γ_B : Point → Point → ℂ → Point},
      0 < ρ_N → 0 < r_N → 3 * r_N ≤ Tm_N → r_N < ρ_N →
      (∀ x ∈ Metric.ball (0 : Point) ρ_N, ∀ a b, AnalyticAt ℂ (fun y => gN_A y a b) x) →
      (∀ x ∈ Metric.ball (0 : Point) ρ_N, (gN_A x).det ≠ 0) →
      (∀ x ∈ Metric.ball (0 : Point) ρ_N, gN_B (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (gN_A x)) →
      IsHitFlowData gN_A F_A γ_A ρ_N r_N 5 Tm_N → IsHitFlowData gN_B F_B γ_B ρ_N r_N 5 Tm_N →
      ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ),
        ‖hitBase c w‖ < r_N → ‖hitBase d w'‖ < r_N →
        ‖w 3‖ < 3 / 2 → ‖w 4‖ < 3 / 2 → ‖w' 3‖ < 3 / 2 → ‖w' 4‖ < 3 / 2 →
        (∃ s τ : ℂ, canonHitAt F_A γ_A Tm_N (hitBase c w) (canonDir F_A c w) d w' s τ) →
        ∃ s' τ' : ℂ, canonHitAt F_B γ_B Tm_N
          (hitBase c.swap (h4LorentzRayInvV1 w)) (canonDir F_B c.swap (h4LorentzRayInvV1 w))
          d.swap (h4LorentzRayInvV1 w') s' τ' := by
    intro ρ_N r_N Tm_N gN_A gN_B F_A F_B γ_A γ_B hρ hR _ hRρ hg_an hg_det hg_sym hHitA hHitB
      c d w w' hhb hhb' hw3 hw4 _ _ ⟨s, τ, hτ, hpos, hvel⟩
    have hF_sym : ∀ y : Point, ‖y‖ < r_N → F_B (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (F_A y) :=
      hB1.1.2.1 (fun y hy => ⟨hg_an y (mem_ball_zero_iff.mpr (lt_trans hy hRρ)),
          hg_det y (mem_ball_zero_iff.mpr (lt_trans hy hRρ))⟩)
        (fun y hy => hg_sym y (mem_ball_zero_iff.mpr (lt_trans hy hRρ)))
        hHitA.2.2.2.2.2.1 hHitB.2.2.2.2.2.1
    have hkA_lt : ‖canonDir F_A c w‖ < 5 :=
      hHitA.2.2.2.2.2.2.2.1 c (hitBase c w) (hitDir w) hhb (by dsimp [hitDir]; linarith) (by dsimp [hitDir]; linarith)
    have hcd_sym : ∀ (e : Bool × Bool) (u : Fin 5 → ℂ), ‖hitBase e u‖ < r_N →
        canonDir F_B e.swap (h4LorentzRayInvV1 u) = LorentzWavePair.sigma (canonDir F_A e u) := fun e u hu => by
      unfold canonDir
      rw [s31b2b1a1_hitBase_lorentzInv, s31b2b1a1_nullDir_lorentzInv, hF_sym _ hu, s31b2b1a1_sigmaMatrix_mulVec]
    have hγeq := hB1.1.2.2.1 hHitA hHitB (fun y hy => hg_sym y (mem_ball_zero_iff.mpr hy)) hhb hkA_lt τ hτ
    refine ⟨star s, star τ, by simpa using hτ, ?_, ?_⟩
    · rw [s31b2b1a1_hitBase_lorentzInv, hcd_sym c w hhb, hγeq.1, hpos, s31b2b1a1_hitBase_lorentzInv]
    · rw [s31b2b1a1_hitBase_lorentzInv, hcd_sym c w hhb, hcd_sym d w' hhb', hγeq.2, hvel, s31b2b1a1_sigma_smul]
  constructor
  · intro ρ_N r_N Tm_N gN_A gN_B F_A F_B γ_A γ_B hρ hR h3R hRρ hg_an hg_det hg_sym hHitA hHitB
      c d w w' hhb hhb' hw3 hw4 hw'3 hw'4
    refine ⟨hFwd hρ hR h3R hRρ hg_an hg_det hg_sym hHitA hHitB c d w w' hhb hhb' hw3 hw4 hw'3 hw'4, fun h => ?_⟩
    have hgB_sym : ∀ x ∈ Metric.ball (0 : Point) ρ_N, gN_A (LorentzWavePair.sigma x) = LorentzWavePair.sigmaMatrix (gN_B x) := by
      intro x hx
      have h1 := hg_sym (LorentzWavePair.sigma x) (by simpa [Metric.mem_ball, dist_zero_right, s31b2b1a1_sigma_norm] using hx)
      rw [s31b2b1a1_sigma_invol] at h1; rw [h1, s31b2b1a1_sigmaMatrix_invol]
    have hgB_an : ∀ x ∈ Metric.ball (0 : Point) ρ_N, ∀ a b, AnalyticAt ℂ (fun y => gN_B y a b) x :=
      fun x hx a b => (hHitB.2.2.2.2.1 x (mem_ball_zero_iff.mp hx)).1 a b
    have hgB_det : ∀ x ∈ Metric.ball (0 : Point) ρ_N, (gN_B x).det ≠ 0 :=
      fun x hx => (hHitB.2.2.2.2.1 x (mem_ball_zero_iff.mp hx)).2.2
    have hback := hFwd hρ hR h3R hRρ hgB_an hgB_det hgB_sym hHitB hHitA
      c.swap d.swap (h4LorentzRayInvV1 w) (h4LorentzRayInvV1 w')
      (by rw [s31b2b1a1_hitBase_lorentzInv, s31b2b1a1_sigma_norm]; exact hhb)
      (by rw [s31b2b1a1_hitBase_lorentzInv, s31b2b1a1_sigma_norm]; exact hhb')
      (by simpa [h4LorentzRayInvV1] using hw4) (by simpa [h4LorentzRayInvV1] using hw3)
      (by simpa [h4LorentzRayInvV1] using hw'4) (by simpa [h4LorentzRayInvV1] using hw'3) h
    simpa only [Prod.swap_swap, s31b2b1a1_h4LorentzRayInv_invol] using hback
  -- Part (2): Pointwise near-origin comparison h_pt matching (H_A, τH_A) and (H_B_conj, τH_B_conj)
  · intro ι Λ O_A O_B r_G ρ_N r_N Tm_N r_loc G_A G_B gN_A gN_B F_A F_B φ_A ψ_A φ_B ψ_B γ_A γ_B
      H_A H_B τH_A τH_B C_A C_B C_Bbar hIndA hIndB _ hρN_pos hrN_pos _ hrN_lt hr_loc_pos hr_loc_lt
      hgA_an hgA_det hφA_an hψA_an hφB_an hψB_an hRecA hRecB _ _ hφA0 hφA_d0 hψA0 hψA_d0 hφB0 hφB_d0 _ _
      hIsoφA hIsoψA hIsoφB _ hψφA hφψA hψφB _ hHitA hHitB hg_sym hLocA hLocB
    have hObjA : IsCalibratedAffineObject Λ C_A := hIndA.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hObjB : IsCalibratedAffineObject (star Λ) C_B := hIndB.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hObjBbar : IsCalibratedAffineObject Λ C_Bbar := by
      have h := h57.2.2.2.2.1 (star Λ) ι C_B hObjB; rwa [star_star] at h
    have hRecBbar : CalibratedAffineRecovers C_Bbar (conjMetric G_B) := h57.2.2.2.2.2.1 ι C_B G_B hRecB
    -- Build IsFixedMarkIsometryVia (conjBaseMap φ_B ∘ ψ_A) G_A (conjMetric G_B)
    have hσ0 : LorentzWavePair.sigma (0 : Point) = 0 := by funext a; simp [LorentzWavePair.sigma]
    have hconjφB_an : AnalyticOnNhd ℂ (conjBaseMap φ_B) (Metric.ball (0 : Point) ρ_N) :=
      s31b2b1a1_schwarz_point_an hOsg hφB_an
    have hconjφB_0 : conjBaseMap φ_B 0 = 0 := by
      change LorentzWavePair.sigma (φ_B (LorentzWavePair.sigma 0)) = 0; rw [hσ0, hφB0, hσ0]
    have hconjφB_d0 : HasFDerivAt (conjBaseMap φ_B) (ContinuousLinearMap.id ℂ Point) 0 := by
      have h := s31b2b1a1_hasFDerivAt_conj LorentzWavePair.sigma s31b2b1a1_sigma_add s31b2b1a1_sigma_smul
        s31b2b1a1_sigma_norm s31b2b1a1_sigma_invol LorentzWavePair.sigma s31b2b1a1_sigma_add
        s31b2b1a1_sigma_smul s31b2b1a1_sigma_norm hφB_d0
      rw [hσ0] at h
      change HasFDerivAt (fun y => LorentzWavePair.sigma (φ_B (LorentzWavePair.sigma y)))
        (ContinuousLinearMap.id ℂ Point) 0
      convert h using 1
      ext v a; exact (congrFun (s31b2b1a1_sigma_invol v) a).symm
    have hIso_conjφB_pull : ActualNonlinearMetricPullback.pullback (conjBaseMap φ_B) (conjMetric G_B) =ᶠ[𝓝 (0 : Point)] gN_A := by
      have hσ_t : Tendsto LorentzWavePair.sigma (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
        simpa [hσ0] using s31b2b1a1_sigma_cont.continuousAt (x := (0 : Point)).tendsto
      filter_upwards [Metric.ball_mem_nhds (0 : Point) hρN_pos, hσ_t.eventually hIsoφB.2.2.2] with x hx hpullB
      have hσx : LorentzWavePair.sigma x ∈ Metric.ball (0 : Point) ρ_N := by
        simpa [Metric.mem_ball, dist_zero_right, s31b2b1a1_sigma_norm] using hx
      have hdiffB : DifferentiableAt ℂ φ_B (LorentzWavePair.sigma x) := (hφB_an _ hσx).differentiableAt
      ext a b
      have hmp : ∀ (M : Matrix Index Index ℂ) (a' b' : Index),
          M a' b' = metricPair M (Pi.single a' (1 : ℂ)) (Pi.single b' (1 : ℂ)) := fun M a' b' => by
        simp [metricPair, dotProduct, Matrix.mulVec, Pi.single_apply]
      have hσe : ∀ c : Index, LorentzWavePair.sigma (Pi.single c (1 : ℂ)) = Pi.single c.swap (1 : ℂ) := fun c => by
        funext d; simp only [LorentzWavePair.sigma, Pi.single_apply]
        by_cases h : d.swap = c
        · have h' : d = c.swap := by rw [← h, Prod.swap_swap]
          simp [h']
        · have h' : d ≠ c.swap := fun hc => h (by rw [hc, Prod.swap_swap])
          simp [h, h']
      rw [hmp (ActualNonlinearMetricPullback.pullback (conjBaseMap φ_B) (conjMetric G_B) x) a b, s31b2b1a1_pullback_metricPair]
      have hfd_a : fderiv ℂ (conjBaseMap φ_B) x (Pi.single a (1 : ℂ)) =
          LorentzWavePair.sigma (fderiv ℂ φ_B (LorentzWavePair.sigma x) (Pi.single a.swap (1 : ℂ))) := by
        have := s31b2b1a1_fderiv_conjBaseMap hdiffB (Pi.single a.swap (1 : ℂ))
        rwa [s31b2b1a1_sigma_invol, hσe a.swap, Prod.swap_swap] at this
      have hfd_b : fderiv ℂ (conjBaseMap φ_B) x (Pi.single b (1 : ℂ)) =
          LorentzWavePair.sigma (fderiv ℂ φ_B (LorentzWavePair.sigma x) (Pi.single b.swap (1 : ℂ))) := by
        have := s31b2b1a1_fderiv_conjBaseMap hdiffB (Pi.single b.swap (1 : ℂ))
        rwa [s31b2b1a1_sigma_invol, hσe b.swap, Prod.swap_swap] at this
      change metricPair (LorentzWavePair.sigmaMatrix (G_B (LorentzWavePair.sigma (LorentzWavePair.sigma (φ_B (LorentzWavePair.sigma x)))))) _ _ = _
      rw [s31b2b1a1_sigma_invol, hfd_a, hfd_b, s31b2b1a1_metricPair_sigma, ← s31b2b1a1_pullback_metricPair,
        hpullB, ← hmp (gN_B (LorentzWavePair.sigma x)) a.swap b.swap, hg_sym x hx]
      simp [LorentzWavePair.sigmaMatrix]
    have hIso_F : IsFixedMarkIsometryVia (fun x => conjBaseMap φ_B (ψ_A x)) G_A (conjMetric G_B) := by
      refine ⟨(hconjφB_an 0 (Metric.mem_ball_self hρN_pos)).comp_of_eq (hψA_an 0 (Metric.mem_ball_self hρN_pos)) hψA0,
        by dsimp only; rw [hψA0, hconjφB_0],
        by simpa using ((by rwa [hψA0] : HasFDerivAt (conjBaseMap φ_B) (ContinuousLinearMap.id ℂ Point) (ψ_A 0)).comp 0 hψA_d0), ?_⟩
      have hψ_t : Tendsto ψ_A (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
        simpa [hψA0] using (hψA_an 0 (Metric.mem_ball_self hρN_pos)).continuousAt.tendsto
      filter_upwards [Metric.ball_mem_nhds (0 : Point) hρN_pos, hψ_t.eventually (Metric.ball_mem_nhds (0 : Point) hρN_pos),
        hψ_t.eventually hIso_conjφB_pull, hIsoψA.2.2.2] with x hx hψx hpb1 hpb2
      ext a b
      have hmp : ∀ M : Matrix Index Index ℂ, M a b = metricPair M (Pi.single a (1 : ℂ)) (Pi.single b (1 : ℂ)) := fun M => by
        simp [metricPair, dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hmp (ActualNonlinearMetricPullback.pullback (fun y => conjBaseMap φ_B (ψ_A y)) (conjMetric G_B) x), s31b2b1a1_pullback_metricPair]
      have hfd_comp : fderiv ℂ (fun y => conjBaseMap φ_B (ψ_A y)) x =
          (fderiv ℂ (conjBaseMap φ_B) (ψ_A x)).comp (fderiv ℂ ψ_A x) :=
        ((hconjφB_an _ hψx).differentiableAt.hasFDerivAt.comp x (hψA_an _ hx).differentiableAt.hasFDerivAt).fderiv
      rw [hfd_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← s31b2b1a1_pullback_metricPair, hpb1, ← s31b2b1a1_pullback_metricPair, hpb2, ← hmp (G_A x)]
    -- Obtain pointwise comparison h_pt : C_A → C_Bbar over conjBaseMap φ_B ∘ ψ_A
    obtain ⟨h_pt, hhpt_comp, hhpt_base⟩ :=
      (h57rec.2.2.1 Λ ι ι C_A C_Bbar hObjA hObjBbar G_A (conjMetric G_B) hRecA hRecBbar).2.1 _ hIso_F
    have hhpt_iso : IsFixedMarkIsometryVia h_pt.base G_A (conjMetric G_B) :=
      (h57rec.2.2.1 Λ ι ι C_A C_Bbar hObjA hObjBbar G_A (conjMetric G_B) hRecA hRecBbar).1 h_pt hhpt_comp
    have hKodChain := hA0b.2.2.2 hObjA.1 hObjBbar.1 h_pt hhpt_comp
    -- Collect open eventually-true neighborhoods near 0 and pull back along φ_A and φ_B ∘ σ
    obtain ⟨W_Bhol, hWB_nhds, hWB_hol⟩ := hObjB.1.2.2.1
    have hφA_t : Tendsto φ_A (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
      simpa [hφA0] using (hφA_an 0 (Metric.mem_ball_self hρN_pos)).continuousAt.tendsto
    have hφBσ_t : Tendsto (fun x => φ_B (LorentzWavePair.sigma x)) (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
      have := (hφB_an 0 (Metric.mem_ball_self hρN_pos)).continuousAt.tendsto.comp
        (by simpa [hσ0] using s31b2b1a1_sigma_cont.continuousAt (x := (0 : Point)).tendsto)
      simpa [Function.comp_def, hφB0] using this
    have hbase_ev_eq : ∀ᶠ x in 𝓝 (0 : Point), h_pt.base (φ_A x) = conjBaseMap φ_B x := by
      filter_upwards [hφA_t.eventually hhpt_base, hψφA] with x h1 h2
      simpa [h2] using h1
    have hEv_x : ∀ᶠ x in 𝓝 (0 : Point),
        x ∈ Metric.ball (0 : Point) r_loc ∧
        (∀ᶠ x' in 𝓝 x, h_pt.base (φ_A x') = conjBaseMap φ_B x') ∧
        (∀ a b, AnalyticAt ℂ (fun z => G_B z a b) (φ_B (LorentzWavePair.sigma x))) ∧
        (∃ r1 r2 : Bool → ℂ → Bool × ℂ, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
          let a' := (r1 ab1 z.1).1; let b' := (r2 ab2 z.2).1; let z' := ((r1 ab1 z.1).2, (r2 ab2 z.2).2)
          AtlasMapsTo C_A.O C_A.phi C_Bbar.O C_Bbar.phi h_pt.Vsrc h_pt.f
            (C_A.Q (φ_A x) ab1 ab2 z) (C_Bbar.Q (h_pt.base (φ_A x)) a' b' z') ∧
          ∀ (i j : ι), AtlasInChart C_A.O (C_A.Q (φ_A x) ab1 ab2 z) i →
            let y := atlasCoord C_A.phi (C_A.Q (φ_A x) ab1 ab2 z) i
            y ∈ h_pt.Vsrc i → AtlasInChart C_Bbar.O (h_pt.f (i, y)) j →
            AtlasInChart C_Bbar.O (C_Bbar.Q (h_pt.base (φ_A x)) a' b' z') j →
            C_Bbar.tau (h_pt.base (φ_A x)) a' b' z' j = (h_pt.unit i j y)⁻¹ * C_A.tau (φ_A x) ab1 ab2 z i + h_pt.shift i j y) ∧
        (ActualNonlinearMetricPullback.pullback h_pt.base (conjMetric G_B) (φ_A x) = G_A (φ_A x)) ∧
        (G_A (φ_A x)).det ≠ 0 ∧
        AnalyticAt ℂ h_pt.base (φ_A x) ∧
        (∀ (a b : Bool) (z : ℂ × ℂ) (i j : ι),
          AtlasInChart C_A.O (C_A.Q (φ_A x) a b z) i →
          let y := atlasCoord C_A.phi (C_A.Q (φ_A x) a b z) i
          y ∈ h_pt.Vsrc i → AtlasInChart C_Bbar.O (h_pt.f (i, y)) j →
          ∀ (a' b' : Bool) (w : ℂ × ℂ),
            AtlasSame C_Bbar.O C_Bbar.phi (h_pt.f (i, y)) (C_Bbar.Q (h_pt.base (φ_A x)) a' b' w) →
            AtlasInChart C_Bbar.O (C_Bbar.Q (h_pt.base (φ_A x)) a' b' w) j →
            ∀ v : MPt,
              skyKod C_Bbar.phi C_Bbar.alpha C_Bbar.Q (h_pt.base (φ_A x)) (fderiv ℂ h_pt.base (φ_A x) v) a' b' w j =
                h_pt.unit i j y * skyKod C_A.phi C_A.alpha C_A.Q (φ_A x) v a b z i) ∧
        φ_B (LorentzWavePair.sigma x) ∈ W_Bhol ∧
        IsSkyAt C_B.O C_B.phi C_B.alpha C_B.c C_B.Q (φ_B (LorentzWavePair.sigma x)) ∧
        ((∀ p q, G_B (φ_B (LorentzWavePair.sigma x)) p q = G_B (φ_B (LorentzWavePair.sigma x)) q p) ∧
         (G_B (φ_B (LorentzWavePair.sigma x))).det ≠ 0 ∧
         ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C_B.O (C_B.Q (φ_B (LorentzWavePair.sigma x)) ab1 ab2 z) i →
           ∀ (v : MPt) (w : ℂ × ℂ),
             fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C_B.phi (C_B.Q q.1 ab1 ab2 q.2) i)
               (φ_B (LorentzWavePair.sigma x), z) (v, w) = 0 →
             ∀ u : MPt, metricPair (G_B (φ_B (LorentzWavePair.sigma x))) v u =
               affineVerticalPairing C_B (φ_B (LorentzWavePair.sigma x)) ab1 ab2 z i v w u) ∧
        ((∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C_B.O (C_B.Q (φ_B (LorentzWavePair.sigma x)) ab1 ab2 z) i →
            DifferentiableAt ℂ (fun q : MPt × (ℂ × ℂ) => C_B.tau q.1 ab1 ab2 q.2 i) (φ_B (LorentzWavePair.sigma x), z)) ∧
         (∀ (b : Bool) (z : ℂ × ℂ) (i : ι), z.1 ≠ 0 →
            AtlasInChart C_B.O (C_B.Q (φ_B (LorentzWavePair.sigma x)) false b z) i →
            AtlasInChart C_B.O (C_B.Q (φ_B (LorentzWavePair.sigma x)) true b (z.1⁻¹, z.2)) i →
            C_B.tau (φ_B (LorentzWavePair.sigma x)) false b z i = C_B.tau (φ_B (LorentzWavePair.sigma x)) true b (z.1⁻¹, z.2) i) ∧
         (∀ (ab1 : Bool) (z : ℂ × ℂ) (i : ι), z.2 ≠ 0 →
            AtlasInChart C_B.O (C_B.Q (φ_B (LorentzWavePair.sigma x)) ab1 false z) i →
            AtlasInChart C_B.O (C_B.Q (φ_B (LorentzWavePair.sigma x)) ab1 true (z.1, z.2⁻¹)) i →
            C_B.tau (φ_B (LorentzWavePair.sigma x)) ab1 false z i = C_B.tau (φ_B (LorentzWavePair.sigma x)) ab1 true (z.1, z.2⁻¹) i) ∧
         (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i j : ι),
            AtlasInChart C_B.O (C_B.Q (φ_B (LorentzWavePair.sigma x)) ab1 ab2 z) i →
            AtlasInChart C_B.O (C_B.Q (φ_B (LorentzWavePair.sigma x)) ab1 ab2 z) j →
            let y := atlasCoord C_B.phi (C_B.Q (φ_B (LorentzWavePair.sigma x)) ab1 ab2 z) i
            C_B.tau (φ_B (LorentzWavePair.sigma x)) ab1 ab2 z j = (C_B.c i j y)⁻¹ * C_B.tau (φ_B (LorentzWavePair.sigma x)) ab1 ab2 z i + C_B.a i j y) ∧
         (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C_B.O (C_B.Q (φ_B (LorentzWavePair.sigma x)) ab1 ab2 z) i →
            ∀ (v : MPt) (w : ℂ × ℂ),
              fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C_B.phi (C_B.Q q.1 ab1 ab2 q.2) i)
                (φ_B (LorentzWavePair.sigma x), z) (v, w) = 0 →
              (v, w) ≠ 0 →
              fderiv ℂ (fun q : MPt × (ℂ × ℂ) => C_B.tau q.1 ab1 ab2 q.2 i)
                (φ_B (LorentzWavePair.sigma x), z) (v, w) ≠ 0)) := by
      have hGB_ev : ∀ᶠ y in 𝓝 (0 : Point), ∀ a b, AnalyticAt ℂ (fun z => G_B z a b) y :=
        Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b => (hRecB.1 a b).eventually_analyticAt
      filter_upwards [Metric.ball_mem_nhds (0 : Point) hr_loc_pos,
        eventually_eventually_nhds.mpr hbase_ev_eq,
        hφBσ_t.eventually hGB_ev,
        hφA_t.eventually hhpt_comp.2.2.2.2.2.2.2.2.2.2.2.2,
        hφA_t.eventually hhpt_iso.2.2.2,
        hφA_t.eventually (hRecA.2.mono fun _ h => h.2.1),
        hφA_t.eventually hhpt_comp.1.eventually_analyticAt,
        hφA_t.eventually hKodChain,
        hφBσ_t.eventually hWB_nhds,
        hφBσ_t.eventually hObjB.1.2.2.2,
        hφBσ_t.eventually hRecB.2,
        hφBσ_t.eventually hObjB.2.2.2.2.1]
        with x h1 h2 h3 h4 h5 h5d h6 h7 h8 h9 h10 h11
      exact ⟨h1, h2, h3, h4, h5, h5d, h6, h7, h8, h9, h10, h11⟩
    obtain ⟨r_near, hr_near_pos, hr_near⟩ := Metric.eventually_nhds_iff.mp hEv_x
    have hr_near_le : min r_near r_loc ≤ r_loc := min_le_right _ _
    have hF_sym : ∀ y : Point, ‖y‖ < r_N → F_B (LorentzWavePair.sigma y) = LorentzWavePair.sigmaMatrix (F_A y) :=
      hB1.1.2.1 (fun y hy => ⟨hgA_an y (mem_ball_zero_iff.mpr (lt_trans hy hrN_lt)),
          hgA_det y (mem_ball_zero_iff.mpr (lt_trans hy hrN_lt))⟩)
        (fun y hy => hg_sym y (mem_ball_zero_iff.mpr (lt_trans hy hrN_lt)))
        hHitA.2.2.2.2.2.1 hHitB.2.2.2.2.2.1
    refine ⟨h_pt, min r_near r_loc, hhpt_comp, hhpt_base, lt_min hr_near_pos hr_loc_pos, hr_near_le, ?_⟩
    intro c w hhb hw3 hw4
    set x := hitBase c w
    have hx_nr : ‖x‖ < r_near := lt_of_lt_of_le hhb (min_le_left _ _)
    have hx_loc : ‖x‖ < r_loc := lt_of_lt_of_le hhb (min_le_right _ _)
    have hx_rN : ‖x‖ < r_N := lt_trans hx_loc (by linarith)
    have hx_ρN : ‖x‖ < ρ_N := lt_trans hx_rN hrN_lt
    have hEv := hr_near (y := x) (by simpa [dist_zero_right] using hx_nr)
    obtain ⟨_, hEv_base, _, hEv_skyMap, hEv_pull, hEv_detA, hEv_baseAn, hEv_kod, hEv_WB, hEv_Bsky, hEv_Brec, hEv_Btau⟩ := hEv
    set y_A := φ_A x
    set y_B := φ_B (LorentzWavePair.sigma x)
    have hbase_yA : h_pt.base y_A = LorentzWavePair.sigma y_B := hEv_base.self_of_nhds
    obtain ⟨a, b, z, hHA_Q, hτA_Q, hskA⟩ := hLocA c w hx_loc hw3 hw4
    obtain ⟨a_B, b_B, z_B, hHB_Q, hτB_Q, hskB⟩ := hLocB c.swap (h4LorentzRayInvV1 w)
      (by rw [s31b2b1a1_hitBase_lorentzInv, s31b2b1a1_sigma_norm]; exact hx_loc)
      (by simpa [h4LorentzRayInvV1] using hw4) (by simpa [h4LorentzRayInvV1] using hw3)
    rw [s31b2b1a1_hitBase_lorentzInv] at hHB_Q hτB_Q hskB
    obtain ⟨r1, r2, hr12⟩ := hEv_skyMap
    set a' := (r1 a z.1).1; set b' := (r2 b z.2).1; set z' := ((r1 a z.1).2, (r2 b z.2).2)
    have hmaps_Q := (hr12 a b z).1
    obtain ⟨p1, hp1_same, hp1_V, hp1_f⟩ := hmaps_Q
    set i0 := p1.1; set y0 := p1.2
    have hi0_Q : AtlasInChart C_A.O (C_A.Q y_A a b z) i0 := hp1_same.1
    have hy0_eq : atlasCoord C_A.phi (C_A.Q y_A a b z) i0 = y0 := hp1_same.2
    have hsame_f0 : AtlasSame C_Bbar.O C_Bbar.phi (h_pt.f (i0, y0)) (C_Bbar.Q (LorentzWavePair.sigma y_B) a' b' z') := by
      rwa [hbase_yA] at hp1_f
    -- Pick chart j0 containing C_Bbar.Q (σ y_B) a' b' z' (and hence h_pt.f (i0, y0))
    set j0 := (C_B.Q y_B b' a' (conjAngular z')).1
    have hj0_QB : AtlasInChart C_B.O (C_B.Q y_B b' a' (conjAngular z')) j0 :=
      (hEv_Bsky.1 b' a' (conjAngular z') b' a' (conjAngular z') ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    have hQbar_eq : C_Bbar.Q (LorentzWavePair.sigma y_B) a' b' z' = conjAtlasPt (C_B.Q y_B b' a' (conjAngular z')) := by
      simp [C_Bbar, conjCalibratedAffineTuple, s31b2b1a1_sigma_invol]
    have hj0_Qbar : AtlasInChart C_Bbar.O (C_Bbar.Q (LorentzWavePair.sigma y_B) a' b' z') j0 := by
      rw [hQbar_eq]; exact s31b2b1a1_atlasInChart_conj (C := C_B).mpr hj0_QB
    have hj0_f0 : AtlasInChart C_Bbar.O (h_pt.f (i0, y0)) j0 :=
      (s31b2b1a1_atlasSame_inChart hObjBbar.1.1 hsame_f0 j0).1.mpr hj0_Qbar
    -- Compare skyKod at y_B via hKodChain + s31b2b1a1_skyKod_conj
    obtain ⟨μ_A, hμA_ne, hμA⟩ := hskA i0 hi0_Q
    set j_B := (C_B.Q y_B a_B b_B z_B).1
    have hjB_Q : AtlasInChart C_B.O (C_B.Q y_B a_B b_B z_B) j_B :=
      (hEv_Bsky.1 a_B b_B z_B a_B b_B z_B ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    obtain ⟨μ_B, hμB_ne, hμB⟩ := hskB j_B hjB_Q
    have hcd_sym : canonDir F_B c.swap (h4LorentzRayInvV1 w) = LorentzWavePair.sigma (canonDir F_A c w) := by
      unfold canonDir
      rw [s31b2b1a1_hitBase_lorentzInv, s31b2b1a1_nullDir_lorentzInv, hF_sym x hx_rN, s31b2b1a1_sigmaMatrix_mulVec]
    have hfd_chain : fderiv ℂ h_pt.base y_A (fderiv ℂ φ_A x (canonDir F_A c w)) =
        LorentzWavePair.sigma (fderiv ℂ φ_B (LorentzWavePair.sigma x) (canonDir F_B c.swap (h4LorentzRayInvV1 w))) := by
      have h1 : fderiv ℂ (fun x' => h_pt.base (φ_A x')) x = (fderiv ℂ h_pt.base y_A).comp (fderiv ℂ φ_A x) :=
        (hEv_baseAn.differentiableAt.hasFDerivAt.comp x (hφA_an x (mem_ball_zero_iff.mpr hx_ρN)).differentiableAt.hasFDerivAt).fderiv
      have h2 : fderiv ℂ (fun x' => h_pt.base (φ_A x')) x = fderiv ℂ (conjBaseMap φ_B) x :=
        Filter.EventuallyEq.fderiv_eq hEv_base
      rw [← ContinuousLinearMap.comp_apply, ← h1, h2, hcd_sym]
      have h3 := s31b2b1a1_fderiv_conjBaseMap (hφB_an (LorentzWavePair.sigma x)
        (by simpa [Metric.mem_ball, dist_zero_right, s31b2b1a1_sigma_norm] using mem_ball_zero_iff.mpr hx_ρN)).differentiableAt
        (LorentzWavePair.sigma (canonDir F_A c w))
      rwa [s31b2b1a1_sigma_invol, s31b2b1a1_sigma_invol] at h3
    have hQ_B_diff : DifferentiableAt ℂ (fun y' : MPt => atlasCoord C_B.phi (C_B.Q y' b' a' (conjAngular z')) j0) y_B := by
      obtain ⟨k0, hk0⟩ := hWB_hol b' a' (y_B, conjAngular z') ⟨hEv_WB, mem_univ _⟩
      have hhol := s31b2b1a1_atlasHolAt_change hObjB.1.1 hk0 hj0_QB
      exact hhol.2.comp (f := fun y' : MPt => (y', conjAngular z')) y_B (differentiableAt_id.prodMk (differentiableAt_const _))
    have hfd_hpt_surj : Function.Surjective (fderiv ℂ h_pt.base y_A) := by
      let J := ActualNonlinearMetricPullback.jacobian h_pt.base y_A
      have hJdet : J.det ≠ 0 := by
        intro h0
        have hd := congrArg Matrix.det hEv_pull
        simp only [ActualNonlinearMetricPullback.pullback, Matrix.det_mul, Matrix.det_transpose] at hd
        rw [show ActualNonlinearMetricPullback.jacobian h_pt.base y_A = J from rfl, h0, zero_mul, mul_zero] at hd
        exact hEv_detA hd.symm
      have hinj : Function.Injective (fderiv ℂ h_pt.base y_A).toLinearMap := by
        intro u1 u2 heq
        have hmul : ∀ v : Point, J.mulVec v = fderiv ℂ h_pt.base y_A v := fun v => by
          simp [J, ActualNonlinearMetricPullback.jacobian]
        have h1 : J.mulVec u1 = J.mulVec u2 := by rw [hmul, hmul]; exact heq
        have h2 := congrArg (J⁻¹).mulVec h1
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJdet), Matrix.one_mulVec, Matrix.one_mulVec] at h2
        exact h2
      exact LinearMap.injective_iff_surjective.mp hinj
    -- Proportionality of skyKod at y_B
    have hu0_ne : h_pt.unit i0 j0 y0 ≠ 0 := (hhpt_comp.2.2.2.2.2.2.2.2.2.2.1 i0 y0 j0 hp1_V hj0_f0).1
    let κ : ℂ := star (h_pt.unit i0 j0 y0 * μ_A⁻¹) * μ_B
    have hκ_ne : κ ≠ 0 := mul_ne_zero (star_ne_zero.mpr (mul_ne_zero hu0_ne (inv_ne_zero hμA_ne))) hμB_ne
    have hsk_prop : ∀ v : MPt,
        skyKod C_B.phi C_B.alpha C_B.Q y_B v b' a' (conjAngular z') j0 =
          κ * skyKod C_B.phi C_B.alpha C_B.Q y_B v a_B b_B z_B j_B := by
      intro v
      obtain ⟨u, hu⟩ := hfd_hpt_surj (LorentzWavePair.sigma v)
      have h1 := s31b2b1a1_skyKod_conj (C := C_B) (y := y_B) (v := v) (a := a') (b := b') (z := z') (j := j0) hQ_B_diff
      have h2 := hEv_kod a b z i0 j0 hi0_Q (by rwa [hy0_eq]) (by rwa [hy0_eq]) a' b' z'
        (by rw [hy0_eq, hbase_yA]; exact hsame_f0) (by rw [hbase_yA]; exact hj0_Qbar) u
      rw [hy0_eq, hbase_yA, hu] at h2
      have h3 : skyKod C_A.phi C_A.alpha C_A.Q y_A u a b z i0 =
          μ_A⁻¹ * metricPair (G_A y_A) (fderiv ℂ φ_A x (canonDir F_A c w)) u := by
        rw [hμA u, inv_mul_cancel_left₀ hμA_ne]
      have h4 : metricPair (G_A y_A) (fderiv ℂ φ_A x (canonDir F_A c w)) u =
          star (μ_B * skyKod C_B.phi C_B.alpha C_B.Q y_B v a_B b_B z_B j_B) := by
        rw [← hEv_pull, s31b2b1a1_pullback_metricPair, hbase_yA, hfd_chain, hu]
        change metricPair (LorentzWavePair.sigmaMatrix (G_B (LorentzWavePair.sigma (LorentzWavePair.sigma y_B)))) _ _ = _
        rw [s31b2b1a1_sigma_invol, s31b2b1a1_metricPair_sigma, hμB v]
      have hstar : star (skyKod C_B.phi C_B.alpha C_B.Q y_B v b' a' (conjAngular z') j0) =
          (h_pt.unit i0 j0 y0 * μ_A⁻¹) * star (μ_B * skyKod C_B.phi C_B.alpha C_B.Q y_B v a_B b_B z_B j_B) := by
        rw [← h1, h2, h3, h4, mul_assoc]
      have hfinal := congrArg star hstar
      simp only [star_star, star_mul] at hfinal
      rw [hfinal]; dsimp only [κ]; rw [star_mul]; ring
    -- Apply hB1.2.1.1 to conclude P1P1Same b' a' (conjAngular z') a_B b_B z_B
    let corner : Index → ι := fun j => (C_B.Q y_B (decide (j.1 = 1)) (decide (j.2 = 1)) (0, 0)).1
    let ref : ι := (C_B.Q y_B false false (1, 1)).1
    have hcorner : ∀ j : Index, AtlasInChart C_B.O (C_B.Q y_B (decide (j.1 = 1)) (decide (j.2 = 1)) (0, 0)) (corner j) :=
      fun j => (hEv_Bsky.1 _ _ (0, 0) _ _ (0, 0) ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    have href : AtlasInChart C_B.O (C_B.Q y_B false false (1, 1)) ref :=
      (hEv_Bsky.1 _ _ (1, 1) _ _ (1, 1) ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    have hQdiff_B : ∀ (a1 b1 : Bool) (z1 : ℂ × ℂ) (j1 : ι), AtlasInChart C_B.O (C_B.Q y_B a1 b1 z1) j1 →
        DifferentiableAt ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord C_B.phi (C_B.Q q.1 a1 b1 q.2) j1) (y_B, z1) := by
      intro a1 b1 z1 j1 hj1
      obtain ⟨k0, hk0⟩ := hWB_hol a1 b1 (y_B, z1) ⟨hEv_WB, mem_univ _⟩
      exact (s31b2b1a1_atlasHolAt_change hObjB.1.1 hk0 hj1).2
    have hPolB := hB1.2.1.1 (C := C_B) (x := y_B) (Gmat := G_B y_B) (corner := corner) (ref := ref)
      hEv_Bsky hcorner href hEv_Brec.1 hEv_Brec.2.1
      (s31b2b1a1_calRec_to_nullPair hEv_Brec.2.2 hEv_Bsky.2.2.1 hQdiff_B hEv_Btau.2.2.2.2)
    obtain ⟨lam1, hlam1_ne, hlam1⟩ := hPolB.2.2.2.1 b' a' (conjAngular z') j0 hj0_QB
    obtain ⟨lam2, hlam2_ne, hlam2⟩ := hPolB.2.2.2.1 a_B b_B z_B j_B hjB_Q
    have hP1 : P1P1Same b' a' (conjAngular z') a_B b_B z_B := by
      refine s31b2b1a1_p1p1Same_of_nullDir_prop (mul_ne_zero (inv_ne_zero hlam1_ne) (mul_ne_zero hκ_ne hlam2_ne)) fun q => ?_
      have hlin : (fun u => skyKod C_B.phi C_B.alpha C_B.Q y_B (Pi.single u 1) b' a' (conjAngular z') j0) =
          κ • (fun u => skyKod C_B.phi C_B.alpha C_B.Q y_B (Pi.single u 1) a_B b_B z_B j_B) := by
        funext u; exact hsk_prop (Pi.single u 1)
      have hq1 := hlam1 q
      rw [hlin, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, hlam2 q] at hq1
      have hq2 := congrArg (lam1⁻¹ * ·) hq1
      simpa [mul_assoc, inv_mul_cancel_left₀ hlam1_ne] using hq2.symm
    -- Deduce AtlasSame C_Bbar (C_Bbar.Q (σ y_B) a' b' z') H_B_c and finish both conclusions
    have hsame_QB : AtlasSame C_B.O C_B.phi (C_B.Q y_B b' a' (conjAngular z')) (H_B c.swap (h4LorentzRayInvV1 w)) :=
      s31b2b1a1_atlasSame_trans hObjB.1.1 (hEv_Bsky.1 b' a' (conjAngular z') a_B b_B z_B hP1)
        (s31b2b1a1_atlasSame_symm hObjB.1.1 hHB_Q)
    have hsame_Qbar_HBc : AtlasSame C_Bbar.O C_Bbar.phi (C_Bbar.Q (LorentzWavePair.sigma y_B) a' b' z')
        (conjAtlasPt (H_B c.swap (h4LorentzRayInvV1 w))) := by
      have h1 := s31b2b1a1_atlasSame_conj (C := C_B).mpr hsame_QB
      simpa [C_Bbar, conjCalibratedAffineTuple, s31b2b1a1_sigma_invol] using h1
    refine ⟨⟨(i0, y0), s31b2b1a1_atlasSame_trans hObjA.1.1 hHA_Q hp1_same, hp1_V,
      s31b2b1a1_atlasSame_trans hObjBbar.1.1 hsame_f0 hsame_Qbar_HBc⟩, ?_⟩
    intro i hi y hyV
    have hsame_iy_0 : AtlasSame C_A.O C_A.phi (i, y) (i0, y0) :=
      s31b2b1a1_atlasSame_trans hObjA.1.1
        (s31b2b1a1_atlasSame_symm hObjA.1.1 (⟨hi, rfl⟩ : AtlasSame C_A.O C_A.phi (H_A c w) (i, y)))
        (s31b2b1a1_atlasSame_trans hObjA.1.1 hHA_Q hp1_same)
    have hsame_fiy_HBc : AtlasSame C_Bbar.O C_Bbar.phi (h_pt.f (i, y)) (conjAtlasPt (H_B c.swap (h4LorentzRayInvV1 w))) :=
      s31b2b1a1_atlasSame_trans hObjBbar.1.1
        (hhpt_comp.2.2.2.2.2.1.1 (i, y) (i0, y0) hyV hp1_V hsame_iy_0)
        (s31b2b1a1_atlasSame_trans hObjBbar.1.1 hsame_f0 hsame_Qbar_HBc)
    refine ⟨hsame_fiy_HBc, fun j hj => ?_⟩
    have hj_fiy : AtlasInChart C_Bbar.O (h_pt.f (i, y)) j :=
      (s31b2b1a1_atlasSame_inChart hObjBbar.1.1 hsame_fiy_HBc j).1.mpr hj
    have hj_Qbar : AtlasInChart C_Bbar.O (C_Bbar.Q (h_pt.base y_A) a' b' z') j := by
      rw [hbase_yA]; exact (s31b2b1a1_atlasSame_inChart hObjBbar.1.1 hsame_Qbar_HBc j).1.mpr hj
    have hi_QA : AtlasInChart C_A.O (C_A.Q y_A a b z) i :=
      (s31b2b1a1_atlasSame_inChart hObjA.1.1 hHA_Q i).1.mp hi
    have hy_QA : atlasCoord C_A.phi (C_A.Q y_A a b z) i = y :=
      ((s31b2b1a1_atlasSame_inChart hObjA.1.1 hHA_Q i).2 hi).symm
    have htau_eq := (hr12 a b z).2 i j hi_QA (by rwa [hy_QA]) (by rwa [hy_QA]) hj_Qbar
    rw [hy_QA, hbase_yA] at htau_eq
    have hj_HB : AtlasInChart C_B.O (H_B c.swap (h4LorentzRayInvV1 w)) j :=
      s31b2b1a1_atlasInChart_conj (C := C_B).mp hj
    have hj_QB_p : AtlasInChart C_B.O (C_B.Q y_B b' a' (conjAngular z')) j := by
      rw [hbase_yA, hQbar_eq] at hj_Qbar
      exact s31b2b1a1_atlasInChart_conj (C := C_B).mp hj_Qbar
    have htauB_same : C_B.tau y_B b' a' (conjAngular z') j = C_B.tau y_B a_B b_B z_B j :=
      s31b2b1a1_tau_eq_of_p1p1Same hObjB.1.1 hEv_Bsky hEv_Btau.2.1 hEv_Btau.2.2.1 hP1 hj_QB_p
    have htau_lhs : C_Bbar.tau (LorentzWavePair.sigma y_B) a' b' z' j = star (τH_B c.swap (h4LorentzRayInvV1 w) j) := by
      change star (C_B.tau (LorentzWavePair.sigma (LorentzWavePair.sigma y_B)) b' a' (conjAngular z') j) = _
      rw [s31b2b1a1_sigma_invol, htauB_same, ← hτB_Q j hj_HB]
    rw [htau_lhs, ← hτA_Q i hi] at htau_eq
    exact htau_eq

end ProjectiveTwistorEinsteinGerms.Cards

end
