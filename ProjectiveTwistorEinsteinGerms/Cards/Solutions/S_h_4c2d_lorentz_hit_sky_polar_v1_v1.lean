module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_sky_polar_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_symmetry_and_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_canon_kodaira_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_hit_joint_holo_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_relative_sky_polarization_application_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Proof of Appendix H.4 / S3 Helper Card S3.1b2a1a
(`S_h_4c2d_lorentz_hit_sky_polar_v1_v1`)

Constructs `(H, τH)` on `ball p₀ (2 * δ_b) ×ˢ {‖hitBase c w‖ < r_b}` from the five-point
relative sky polarization (`T_h_1_relative_sky_polarization_application_v1`), global quadratic
proportionality via the Identity Theorem, rank-1 corner independence
(`T_h_4c2d_lorentz_hit_joint_holo_v1`), near-origin `Q`/`tau`/`skyKod` characterization, central
sky coverage, and zero-time `canonHitAt` identification at `hitBase = 0`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### 1. Basic Atlas, Spinor, Matrix, and Sky-Lift Helpers -/

private lemma s31b2a1a_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s31b2a1a_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 (hpq.2.symm ▸ hqr.1)
  exact ⟨h1.1, by rw [← h1.2, hpq.2, hqr.2]⟩

private lemma s31b2a1a_atlasInChart_of_same {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {j : ι}
    (hpq : AtlasSame O φ p q) (hj : AtlasInChart O p j) :
    AtlasInChart O q j ∧ atlasCoord φ q j = atlasCoord φ p j := by
  have hqp := s31b2a1a_atlasSame_symm hA hpq
  have htr := hA.2.2.2.2.2.2.1 q.1 p.1 j q.2 hqp.1 (hqp.2.symm ▸ hj)
  exact ⟨htr.1, by simp only [atlasCoord, ← htr.2, hqp.2]⟩

private lemma s31b2a1a_atlasHolAt_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {U : ι → Set (Fin 5 → ℂ)} {O : ι → ι → Set (Fin 5 → ℂ)}
    {φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)} (hA : IsHoloAtlas 5 U O φ)
    {f : E → ι × (Fin 5 → ℂ)} {x : E} {k j : ι}
    (hk : IsAtlasHolAt O φ f x k) (hj : AtlasInChart O (f x) j) :
    IsAtlasHolAt O φ f x j := by
  have hmem : atlasCoord φ (f x) k ∈ O k j := by
    have hsym1 := hA.2.2.2.2.1 (f x).1 k hk.1.self_of_nhds
    have hsym2 := hA.2.2.2.2.2.1 (f x).1 k (f x).2 hk.1.self_of_nhds
    exact (hA.2.2.2.2.2.2.1 k (f x).1 j (atlasCoord φ (f x) k) hsym1 (by unfold atlasCoord; rwa [hsym2])).1
  have hev_O : ∀ᶠ y in 𝓝 x, atlasCoord φ (f y) k ∈ O k j :=
    hk.2.continuousAt.preimage_mem_nhds ((hA.2.1 k j).1.mem_nhds hmem)
  have hev_in : ∀ᶠ y in 𝓝 x, AtlasInChart O (f y) j := by
    filter_upwards [hk.1, hev_O] with y hyk hyO
    exact (hA.2.2.2.2.2.2.1 (f y).1 k j (f y).2 hyk hyO).1
  have hev_eq : (fun y => atlasCoord φ (f y) j) =ᶠ[𝓝 x] (fun y => φ k j (atlasCoord φ (f y) k)) := by
    filter_upwards [hk.1, hev_O] with y hyk hyO
    exact (hA.2.2.2.2.2.2.1 (f y).1 k j (f y).2 hyk hyO).2.symm
  exact ⟨hev_in, ((hA.2.2.2.1 k j).differentiableAt ((hA.2.1 k j).1.mem_nhds hmem) |>.comp x hk.2).congr_of_eventuallyEq hev_eq⟩

private lemma s31b2a1a_eta_det_ne : FixedTangent.metric.det ≠ 0 := by
  have hsq : FixedTangent.metric * FixedTangent.metric = 1 := by
    ext ⟨a1, a2⟩ ⟨b1, b2⟩; fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;>
      simp [FixedTangent.metric, FixedTangent.epsilonLower, Matrix.mul_apply,
        Fin.sum_univ_two, Fintype.sum_prod_type]
  exact (Matrix.isUnit_det_of_right_inverse hsq).ne_zero

private lemma s31b2a1a_nullDir_eta_null (c : Bool × Bool) (z : ℂ × ℂ) :
    metricPair FixedTangent.metric (nullDir c z) (nullDir c z) = 0 := by
  simp [metricPair, FixedTangent.metric, FixedTangent.epsilonLower, nullDir, p1Spinor,
    dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fintype.sum_prod_type]
  rcases c with ⟨c1, c2⟩; cases c1 <;> cases c2 <;> simp [p1Hat] <;> ring

private lemma s31b2a1a_nullDir_ne_zero (c : Bool × Bool) (z : ℂ × ℂ) : nullDir c z ≠ 0 := by
  intro h; have h1 := congrFun h (p1Hat c.1, p1Hat c.2); simp [nullDir, p1Spinor] at h1

private lemma s31b2a1a_p1p1Same_nullDir {a₁ b₁ a₂ b₂ : Bool} {z₁ z₂ : ℂ × ℂ}
    (h : P1P1Same a₁ b₁ z₁ a₂ b₂ z₂) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ q : Index, nullDir (a₁, b₁) z₁ q = t * nullDir (a₂, b₂) z₂ q := by
  have h1 : ∃ t1 : ℂ, t1 ≠ 0 ∧ ∀ s : SpinIndex, p1Spinor a₁ z₁.1 s = t1 * p1Spinor a₂ z₂.1 s := by
    rcases h.1 with ⟨rfl, hz⟩ | ⟨hne, hz, hinv⟩
    · exact ⟨1, one_ne_zero, fun _ => by rw [hz, one_mul]⟩
    · refine ⟨z₁.1, hz, fun s => ?_⟩
      cases a₁ <;> cases a₂ <;> simp_all [p1Spinor, p1Hat] <;> fin_cases s <;> simp
  have h2 : ∃ t2 : ℂ, t2 ≠ 0 ∧ ∀ s : SpinIndex, p1Spinor b₁ z₁.2 s = t2 * p1Spinor b₂ z₂.2 s := by
    rcases h.2 with ⟨rfl, hz⟩ | ⟨hne, hz, hinv⟩
    · exact ⟨1, one_ne_zero, fun _ => by rw [hz, one_mul]⟩
    · refine ⟨z₁.2, hz, fun s => ?_⟩
      cases b₁ <;> cases b₂ <;> simp_all [p1Spinor, p1Hat] <;> fin_cases s <;> simp
  obtain ⟨t1, ht1, hs1⟩ := h1; obtain ⟨t2, ht2, hs2⟩ := h2
  exact ⟨t1 * t2, mul_ne_zero ht1 ht2, fun q => by simp only [nullDir, hs1, hs2]; ring⟩

private def s31b2a1a_abOf (ξ : Index → ℂ) : Bool × Bool :=
  if ξ (0, 0) ≠ 0 then (false, false)
  else if ξ (0, 1) ≠ 0 then (false, true)
  else if ξ (1, 0) ≠ 0 then (true, false)
  else (true, true)

private lemma s31b2a1a_abOf_ne {ξ : Index → ℂ} (hξ : ξ ≠ 0) :
    ξ (p1Hat (s31b2a1a_abOf ξ).1, p1Hat (s31b2a1a_abOf ξ).2) ≠ 0 := by
  unfold s31b2a1a_abOf
  by_cases h00 : ξ (0, 0) ≠ 0
  · simp [h00, p1Hat]
  · by_cases h01 : ξ (0, 1) ≠ 0
    · simp [h00, h01, p1Hat]
    · by_cases h10 : ξ (1, 0) ≠ 0
      · simp [h00, h01, h10, p1Hat]
      · simp only [h00, h01, h10, ↓reduceIte, p1Hat]
        intro h11; apply hξ; ext ⟨a, b⟩; fin_cases a <;> fin_cases b
        · exact not_not.mp h00
        · exact not_not.mp h01
        · exact not_not.mp h10
        · exact h11

private def s31b2a1a_zOf (ξ : Index → ℂ) (ab : Bool × Bool) : ℂ × ℂ :=
  (ξ (p1Other ab.1, p1Hat ab.2) / ξ (p1Hat ab.1, p1Hat ab.2),
   ξ (p1Hat ab.1, p1Other ab.2) / ξ (p1Hat ab.1, p1Hat ab.2))

private lemma s31b2a1a_zOf_nullDir {lam : ℂ} (hlam : lam ≠ 0) (ab : Bool × Bool) (z : ℂ × ℂ) :
    let ξ : Index → ℂ := fun q => lam * nullDir ab z q
    ξ (p1Hat ab.1, p1Hat ab.2) ≠ 0 ∧ s31b2a1a_zOf ξ ab = z := by
  intro ξ
  have h1 : nullDir ab z (p1Hat ab.1, p1Hat ab.2) = 1 := by simp [nullDir, p1Spinor]
  have h2 : nullDir ab z (p1Other ab.1, p1Hat ab.2) = z.1 := by
    have hne : p1Other ab.1 ≠ p1Hat ab.1 := by cases ab.1 <;> decide
    simp [nullDir, p1Spinor, hne]
  have h3 : nullDir ab z (p1Hat ab.1, p1Other ab.2) = z.2 := by
    have hne : p1Other ab.2 ≠ p1Hat ab.2 := by cases ab.2 <;> decide
    simp [nullDir, p1Spinor, hne]
  exact ⟨by simp [ξ, h1, hlam], Prod.ext (by simp [s31b2a1a_zOf, ξ, h1, h2, hlam])
    (by simp [s31b2a1a_zOf, ξ, h1, h3, hlam])⟩

private lemma s31b2a1a_rank1_nullDir {ξ : Index → ℂ} (hdet : ξ (0, 0) * ξ (1, 1) = ξ (1, 0) * ξ (0, 1))
    (ab : Bool × Bool) (hhat : ξ (p1Hat ab.1, p1Hat ab.2) ≠ 0) :
    ∀ q : Index, ξ q = ξ (p1Hat ab.1, p1Hat ab.2) * nullDir ab (s31b2a1a_zOf ξ ab) q := by
  intro ⟨a, b⟩; rcases ab with ⟨d1, d2⟩
  by_cases ha : a = p1Hat d1 <;> by_cases hb : b = p1Hat d2
  · subst ha; subst hb; simp [nullDir, p1Spinor]
  · subst ha
    have hbo : b = p1Other d2 := by cases d2 <;> fin_cases b <;> simp_all [p1Hat, p1Other]
    subst hbo; have hne : p1Other d2 ≠ p1Hat d2 := by cases d2 <;> decide
    simp only [nullDir, p1Spinor, s31b2a1a_zOf, ↓reduceIte, hne, one_mul]; field_simp [hhat]
  · subst hb
    have hao : a = p1Other d1 := by cases d1 <;> fin_cases a <;> simp_all [p1Hat, p1Other]
    subst hao; have hne : p1Other d1 ≠ p1Hat d1 := by cases d1 <;> decide
    simp only [nullDir, p1Spinor, s31b2a1a_zOf, ↓reduceIte, hne, mul_one]; field_simp [hhat]
  · have hao : a = p1Other d1 := by cases d1 <;> fin_cases a <;> simp_all [p1Hat, p1Other]
    have hbo : b = p1Other d2 := by cases d2 <;> fin_cases b <;> simp_all [p1Hat, p1Other]
    subst hao; subst hbo
    have hne1 : p1Other d1 ≠ p1Hat d1 := by cases d1 <;> decide
    have hne2 : p1Other d2 ≠ p1Hat d2 := by cases d2 <;> decide
    simp only [nullDir, p1Spinor, s31b2a1a_zOf, hne1, hne2, ↓reduceIte]
    have hprod : ξ (p1Hat d1, p1Hat d2) * ξ (p1Other d1, p1Other d2) =
        ξ (p1Other d1, p1Hat d2) * ξ (p1Hat d1, p1Other d2) := by
      cases d1 <;> cases d2 <;> simp only [p1Hat, p1Other, Bool.false_eq_true, ↓reduceIte] <;>
        first | linear_combination hdet | linear_combination -hdet
    field_simp [hhat]; linear_combination hprod

private lemma s31b2a1a_vecMul_inv_an {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {q₀ : E} {M : E → Matrix Index Index ℂ} {v : E → Index → ℂ}
    (hM : ∀ a b, AnalyticAt ℂ (fun q => M q a b) q₀) (hdet : (M q₀).det ≠ 0)
    (hv : ∀ a, AnalyticAt ℂ (fun q => v q a) q₀) (b : Index) :
    AnalyticAt ℂ (fun q => (v q ᵥ* (M q)⁻¹) b) q₀ :=
  Finset.analyticAt_fun_sum Finset.univ fun a _ =>
    (hv a).fun_mul (AnalyticMatrixInverse.analyticAt_inverse_component M hM hdet a b)

private lemma s31b2a1a_hitBase_cont (c : Bool × Bool) : Continuous (hitBase c) := by
  refine continuous_pi fun q => ?_
  rcases c with ⟨c1, c2⟩; rcases q with ⟨a, b⟩
  cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;>
    dsimp [hitBase, p1Hat, p1Other] <;> fun_prop

private lemma s31b2a1a_fderiv_phi_entry_an {k : ℕ}
    {φ_exp : H1PassiveParameterV1 k × Point → Point}
    {c : Bool × Bool} {p : H1PassiveParameterV1 k} {w : Fin 5 → ℂ}
    (hfd_φ : AnalyticAt ℂ (fun u : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
      fderiv ℂ φ_exp (u.1, hitBase c u.2)) (p, w)) (a b : Index) :
    AnalyticAt ℂ (fun u : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
      fderiv ℂ φ_exp (u.1, hitBase c u.2) (0, (Pi.single b (1 : ℂ) : Point)) a) (p, w) := by
  let L := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) a).comp
    (ContinuousLinearMap.apply ℂ Point ((0 : H1PassiveParameterV1 k), (Pi.single b (1 : ℂ) : Point)))
  exact (L.analyticAt _).comp_of_eq hfd_φ rfl

private lemma s31b2a1a_dphi_vec_an {k : ℕ}
    {φ_exp : H1PassiveParameterV1 k × Point → Point}
    {v : H1PassiveParameterV1 k × (Fin 5 → ℂ) → Point}
    {c : Bool × Bool} {p : H1PassiveParameterV1 k} {w : Fin 5 → ℂ}
    (hφ_ev : ∀ᶠ u : H1PassiveParameterV1 k × (Fin 5 → ℂ) in 𝓝 (p, w),
      DifferentiableAt ℂ φ_exp (u.1, hitBase c u.2))
    (hfd_φ : AnalyticAt ℂ (fun u : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
      fderiv ℂ φ_exp (u.1, hitBase c u.2)) (p, w))
    (hv_an : ∀ b : Index, AnalyticAt ℂ (fun u => v u b) (p, w)) (a : Index) :
    AnalyticAt ℂ (fun u : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
      fderiv ℂ (fun x' => φ_exp (u.1, x')) (hitBase c u.2) (v u) a) (p, w) := by
  have heq_ev : (fun u : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
      fderiv ℂ (fun x' => φ_exp (u.1, x')) (hitBase c u.2) (v u) a) =ᶠ[𝓝 (p, w)]
      (fun u => ∑ b : Index, v u b * fderiv ℂ φ_exp (u.1, hitBase c u.2) (0, (Pi.single b (1 : ℂ) : Point)) a) := by
    filter_upwards [hφ_ev] with u hu
    have hcomp := hu.hasFDerivAt.comp (hitBase c u.2) (hasFDerivAt_prodMk_right (𝕜 := ℂ) u.1 (hitBase c u.2))
    have hfd_eq : fderiv ℂ (fun x' => φ_exp (u.1, x')) (hitBase c u.2) =
        (fderiv ℂ φ_exp (u.1, hitBase c u.2)).comp (ContinuousLinearMap.inr ℂ (H1PassiveParameterV1 k) Point) := by
      rw [show (fun x' => φ_exp (u.1, x')) = φ_exp ∘ (fun x' => (u.1, x')) from rfl, hcomp.fderiv]
    rw [hfd_eq, ContinuousLinearMap.comp_apply]
    have hv : v u = ∑ b : Index, v u b • (Pi.single b (1 : ℂ) : Point) := by ext r; simp [Pi.single_apply]
    have hinr : ContinuousLinearMap.inr ℂ (H1PassiveParameterV1 k) Point (v u) =
        ∑ b : Index, v u b • ((0 : H1PassiveParameterV1 k), (Pi.single b (1 : ℂ) : Point)) := by
      conv_lhs => rw [hv, map_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [map_smul]; rfl
    rw [hinr, map_sum]; simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  refine AnalyticAt.congr ?_ heq_ev.symm
  exact Finset.analyticAt_fun_sum Finset.univ fun b _ => (hv_an b).fun_mul (s31b2a1a_fderiv_phi_entry_an hfd_φ a b)

private lemma s31b2a1a_skyLift_at {ι : Type} {C : CalibratedAffineTuple ι} {x : MPt}
    (hA : IsHoloAtlas 5 C.U C.O C.phi) (hSky : IsSkyAt C.O C.phi C.alpha C.c C.Q x)
    (h1 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart C.O (C.Q x ab1 ab2 z) i →
      DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => C.tau y.1 ab1 ab2 y.2 i) (x, z))
    (h2 : ∀ (b : Bool) (z : ℂ × ℂ) (i : ι), z.1 ≠ 0 →
      AtlasInChart C.O (C.Q x false b z) i → AtlasInChart C.O (C.Q x true b (z.1⁻¹, z.2)) i →
      C.tau x false b z i = C.tau x true b (z.1⁻¹, z.2) i)
    (h3 : ∀ (ab1 : Bool) (z : ℂ × ℂ) (i : ι), z.2 ≠ 0 →
      AtlasInChart C.O (C.Q x ab1 false z) i → AtlasInChart C.O (C.Q x ab1 true (z.1, z.2⁻¹)) i →
      C.tau x ab1 false z i = C.tau x ab1 true (z.1, z.2⁻¹) i)
    (h4 : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i j : ι),
      AtlasInChart C.O (C.Q x ab1 ab2 z) i → AtlasInChart C.O (C.Q x ab1 ab2 z) j →
      let y := atlasCoord C.phi (C.Q x ab1 ab2 z) i
      C.tau x ab1 ab2 z j = (C.c i j y)⁻¹ * C.tau x ab1 ab2 z i + C.a i j y) :
    H1ActualAffineSkyLiftAtV1 C x (C.tau x) := by
  refine ⟨fun a b i z hz => ?_, fun b z i hz1 hi => ?_, fun a z i hz2 hi => ?_, h4⟩
  · exact ((h1 a b z i hz).comp (f := fun z' : ℂ × ℂ => (x, z')) z
      ((differentiableAt_const x).prodMk differentiableAt_id)).differentiableWithinAt
  · exact h2 b z i hz1 hi (s31b2a1a_atlasInChart_of_same hA
      (hSky.1 false b z true b (z.1⁻¹, z.2) ⟨Or.inr ⟨by decide, hz1, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩) hi).1
  · exact h3 a z i hz2 hi (s31b2a1a_atlasInChart_of_same hA
      (hSky.1 a false z a true (z.1, z.2⁻¹) ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨by decide, hz2, rfl⟩⟩) hi).1

private lemma s31b2a1a_calRec_to_nullPair {ι : Type} {C : CalibratedAffineTuple ι}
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

/-! ### 2. Top-Level Definitions of `(ξ, H, τH)` -/

private def s31b2a1a_xi {k : ℕ}
    (G F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (φ_exp : H1PassiveParameterV1 k × Point → Point)
    (R : H1PassivePointV1 k → Matrix Index Index ℂ)
    (d : H1PassivePointV1 k → Index → ℂ)
    (p : H1PassiveParameterV1 k) (c : Bool × Bool) (w : Fin 5 → ℂ) : Index → ℂ :=
  let x := hitBase c w
  let y := φ_exp (p, x)
  let kG := fderiv ℂ (fun x' => φ_exp (p, x')) x (canonDir (fun z' => F_N (p, z')) c w)
  fun q => ((fun u => metricPair (G (p, y)) kG (Pi.single u (1 : ℂ))) ᵥ* (R (p, y))⁻¹) q / d (p, y) q

private def s31b2a1a_H {k : ℕ} {ι : Type}
    (Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι)
    (G F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (φ_exp : H1PassiveParameterV1 k × Point → Point)
    (R : H1PassivePointV1 k → Matrix Index Index ℂ)
    (d : H1PassivePointV1 k → Index → ℂ)
    (p : H1PassiveParameterV1 k) (c : Bool × Bool) (w : Fin 5 → ℂ) : ι × P9Pt :=
  let ξ := s31b2a1a_xi G F_N φ_exp R d p c w
  let ab := s31b2a1a_abOf ξ
  (Cf p).Q (φ_exp (p, hitBase c w)) ab.1 ab.2 (s31b2a1a_zOf ξ ab)

private def s31b2a1a_tauH {k : ℕ} {ι : Type}
    (T : Bool → Bool → ι → H1PassivePointV1 k × (ℂ × ℂ) → ℂ)
    (G F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ)
    (φ_exp : H1PassiveParameterV1 k × Point → Point)
    (R : H1PassivePointV1 k → Matrix Index Index ℂ)
    (d : H1PassivePointV1 k → Index → ℂ)
    (p : H1PassiveParameterV1 k) (c : Bool × Bool) (w : Fin 5 → ℂ) (i : ι) : ℂ :=
  let ξ := s31b2a1a_xi G F_N φ_exp R d p c w
  let ab := s31b2a1a_abOf ξ
  T ab.1 ab.2 i ((p, φ_exp (p, hitBase c w)), s31b2a1a_zOf ξ ab)

/-! ### 3. Lemma 1: Five-Point Polarization Domain & Global Quadratic Identity -/

private lemma s31b2a1a_global_polar
    (hB1 : T_h_4c2d_lorentz_hit_symmetry_and_readout_v1)
    (hPol : T_h_1_relative_sky_polarization_application_v1)
    {k : ℕ} {ι : Type} [Fintype ι]
    {B Ω_cov : Set (H1PassiveParameterV1 k)} {P_open : Set (H1PassivePointV1 k)}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {r_G ρ_N r_N Tm_N : ℝ}
    {G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {φ_exp : H1PassiveParameterV1 k × Point → Point}
    {γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    (hΩ_open : IsOpen Ω_cov)
    (hRelSky : H1RelativeContactSkyCoordinatesV1 B P_open (fun p => opToCalibratedAffine (O p.1 p.2))
      (h1CanonicalHomogeneousSkyV1 O))
    (hIndOp : ∀ p ∈ Ω_cov, IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2))
    (hrG_pos : 0 < r_G) (hρN_pos : 0 < ρ_N) (hrN_pos : 0 < r_N) (hTm_ge : 3 * r_N ≤ Tm_N)
    (hΩrG_sub : Ω_cov ×ˢ Metric.ball (0 : Point) r_G ⊆ P_open)
    (hG_an : ∀ a b, AnalyticOnNhd ℂ (fun q => G q a b) (Ω_cov ×ˢ Metric.ball (0 : Point) r_G))
    (hG_sym : ∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) r_G, (G q).det ≠ 0 ∧ ∀ a b, G q a b = G q b a)
    (hφ_an : AnalyticOnNhd ℂ φ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N))
    (hPt : ∀ p ∈ Ω_cov,
      CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) (fun x => G (p, x)) ∧
      IsMarkedEinsteinGerm (L p.1 p.2) (fun x => gN (p, x)) ∧
      φ_exp (p, 0) = 0 ∧
      HasFDerivAt (fun x => φ_exp (p, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      IsFixedMarkIsometryVia (fun x => φ_exp (p, x)) (fun x => gN (p, x)) (fun x => G (p, x)) ∧
      IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
        (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N)
    {p₀ : H1PassiveParameterV1 k} (hp₀ : p₀ ∈ Ω_cov) :
    let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => opToCalibratedAffine (O p.1 p.2)
    let C' : H1PassivePointV1 k → CalibratedAffineTuple ι := fun s => Cf s.1
    ∃ (P' : Set (H1PassivePointV1 k)) (corner : Index → ι) (ref : ι)
      (T : Bool → Bool → ι → H1PassivePointV1 k × (ℂ × ℂ) → ℂ)
      (δ_b r_y r_b : ℝ),
      0 < δ_b ∧ Metric.ball p₀ (2 * δ_b) ⊆ Ω_cov ∧
      0 < r_y ∧ r_y ≤ r_G ∧ 0 < r_b ∧ r_b < r_N / 200 ∧ 20 * r_b < Tm_N ∧
      Metric.ball p₀ (2 * δ_b) ×ˢ Metric.ball (0 : Point) r_y ⊆ P' ∧
      (∀ p ∈ Metric.ball p₀ (2 * δ_b), ∀ x ∈ Metric.ball (0 : Point) r_b,
        φ_exp (p, x) ∈ Metric.ball (0 : Point) r_y) ∧
      (∀ s ∈ P', ∀ j : Index,
        AtlasInChart (Cf s.1).O ((Cf s.1).Q s.2 (decide (j.1 = 1)) (decide (j.2 = 1)) (0, 0)) (corner j)) ∧
      (∀ s ∈ P', AtlasInChart (Cf s.1).O ((Cf s.1).Q s.2 false false (1, 1)) ref) ∧
      (∀ a b i, AnalyticOnNhd ℂ (T a b i) (h1ActualAffineSkyWindowV1 P' C' Prod.snd a b i)) ∧
      (∀ s ∈ P', H1ActualAffineSkyLiftAtV1 (Cf s.1) s.2 (fun a b z i => T a b i (s, z))) ∧
      (∀ s ∈ P', H1ActualAffineSkyLiftAtV1 (Cf s.1) s.2 ((Cf s.1).tau s.2) →
        ∀ a b z i, AtlasInChart (Cf s.1).O ((Cf s.1).Q s.2 a b z) i →
          T a b i (s, z) = (Cf s.1).tau s.2 a b z i) ∧
      let R : H1PassivePointV1 k → Matrix Index Index ℂ := h1SkyKodCornersV1 C' Prod.snd corner
      let ell : H1PassivePointV1 k → Index → ℂ := h1SkyKodReferenceV1 C' Prod.snd ref
      let d : H1PassivePointV1 k → Index → ℂ := fun s => ell s ᵥ* (R s)⁻¹
      (∀ a b, AnalyticOnNhd ℂ (fun s => R s a b) (Metric.ball p₀ (2 * δ_b) ×ˢ Metric.ball 0 r_y)) ∧
      (∀ q, AnalyticOnNhd ℂ (fun s => d s q) (Metric.ball p₀ (2 * δ_b) ×ˢ Metric.ball 0 r_y)) ∧
      (∀ s ∈ Metric.ball p₀ (2 * δ_b) ×ˢ Metric.ball (0 : Point) r_y,
        (R s).det ≠ 0 ∧ (∀ q : Index, d s q ≠ 0) ∧
        let Qmat : Matrix Index Index ℂ := Matrix.diagonal (d s) * (R s * (G s)⁻¹ * (R s)ᵀ) * Matrix.diagonal (d s)
        ∀ a b : Index, Qmat a b = Qmat (0, 0) (1, 1) * FixedTangent.metric a b) := by
  intro Cf C'
  obtain ⟨P', corner, ref, hP'_open, hP'0, _, hCorner, hRef, hKodRow_an, _, _,
    T, hT_an, hT_lift, hT_eq_tau⟩ :=
    hPol B P_open Cf (h1CanonicalHomogeneousSkyV1 O) hRelSky (p₀, 0)
      (hΩrG_sub ⟨hp₀, Metric.mem_ball_self hrG_pos⟩)
  let R : H1PassivePointV1 k → Matrix Index Index ℂ := h1SkyKodCornersV1 C' Prod.snd corner
  let ell : H1PassivePointV1 k → Index → ℂ := h1SkyKodReferenceV1 C' Prod.snd ref
  let d : H1PassivePointV1 k → Index → ℂ := fun s => ell s ᵥ* (R s)⁻¹
  have hR_an_P' : ∀ a b, AnalyticOnNhd ℂ (fun s => R s a b) P' := fun a b s hs =>
    (hKodRow_an (decide (a.1 = 1)) (decide (a.2 = 1)) (corner a) b (s, (0, 0)) (hCorner s hs a)).comp_of_eq
      (analyticAt_id.prod analyticAt_const : AnalyticAt ℂ (fun s' : H1PassivePointV1 k => (s', ((0 : ℂ), (0 : ℂ)))) s) rfl
  have hell_an_P' : ∀ a, AnalyticOnNhd ℂ (fun s => ell s a) P' := fun a s hs =>
    (hKodRow_an false false ref a (s, (1, 1)) (hRef s hs)).comp_of_eq
      (analyticAt_id.prod analyticAt_const : AnalyticAt ℂ (fun s' : H1PassivePointV1 k => (s', ((1 : ℂ), (1 : ℂ)))) s) rfl
  have hB1_at : ∀ p ∈ Ω_cov, ∀ᶠ y in 𝓝 (0 : Point), (p, y) ∈ P' →
      (R (p, y)).det ≠ 0 ∧ (∀ q, d (p, y) q ≠ 0) ∧
      (∀ a b : Index,
        (Matrix.diagonal (d (p, y)) * (R (p, y) * (G (p, y))⁻¹ * (R (p, y))ᵀ) * Matrix.diagonal (d (p, y))) a b =
        (Matrix.diagonal (d (p, y)) * (R (p, y) * (G (p, y))⁻¹ * (R (p, y))ᵀ) * Matrix.diagonal (d (p, y))) (0, 0) (1, 1) *
          FixedTangent.metric a b) := by
    intro p hp
    have hCobj : IsCalibratedAffineObject (L p.1 p.2) (Cf p) :=
      (hIndOp p hp).2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨W_hol, hW_nhds, hW_hol⟩ := hCobj.1.2.2.1
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrG_pos),
      hW_nhds, (hPt p hp).1.2, hCobj.1.2.2.2, hCobj.2.2.2.2.1] with y hyG hyW hrec hsky hlift hyP'
    have hGsym := hG_sym (p, y) ⟨hp, hyG⟩
    have hQdiff : ∀ (a b : Bool) (z : ℂ × ℂ) (j : ι), AtlasInChart (Cf p).O ((Cf p).Q y a b z) j →
        DifferentiableAt ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord (Cf p).phi ((Cf p).Q q.1 a b q.2) j) (y, z) :=
      fun a b z j hj => by
        obtain ⟨k0, hk0⟩ := hW_hol a b (y, z) ⟨hyW, mem_univ _⟩
        exact (s31b2a1a_atlasHolAt_change hCobj.1.1 hk0 hj).2
    have hres := hB1.2.1.1 hsky (fun j => (hCorner (p, y) hyP' j).2) (hRef (p, y) hyP').2
      hGsym.2 hGsym.1 (s31b2a1a_calRec_to_nullPair hrec.2.2 hsky.2.2.1 hQdiff hlift.2.2.2.2)
    exact ⟨hres.1, hres.2.1, hres.2.2.1⟩
  have hB1_0 := (hB1_at p₀ hp₀).self_of_nhds hP'0
  have hRdet_an0 : AnalyticAt ℂ (fun s => (R s).det) (p₀, 0) :=
    AnalyticMatrixInverse.analyticAt_det R (fun a b => hR_an_P' a b (p₀, 0) hP'0)
  have hd_an0 : ∀ q, AnalyticAt ℂ (fun s => d s q) (p₀, 0) := fun q =>
    s31b2a1a_vecMul_inv_an (fun a b => hR_an_P' a b (p₀, 0) hP'0) hB1_0.1
      (fun a => hell_an_P' a (p₀, 0) hP'0) q
  have hgood_nhds : ∀ᶠ s : H1PassivePointV1 k in 𝓝 (p₀, 0),
      s.1 ∈ Ω_cov ∧ s.2 ∈ Metric.ball (0 : Point) r_G ∧ s ∈ P' ∧
      (R s).det ≠ 0 ∧ ∀ q : Index, d s q ≠ 0 := by
    have h4 : ∀ᶠ s : H1PassivePointV1 k in 𝓝 (p₀, 0), ∀ q : Index, d s q ≠ 0 := by
      rw [eventually_all]; exact fun q => (hd_an0 q).continuousAt.eventually_ne (hB1_0.2.1 q)
    filter_upwards [(hΩ_open.prod Metric.isOpen_ball).mem_nhds ⟨hp₀, Metric.mem_ball_self hrG_pos⟩,
      hP'_open.mem_nhds hP'0, hRdet_an0.continuousAt.eventually_ne hB1_0.1, h4] with s hs1 hs2 hs3 hs4
    exact ⟨hs1.1, hs1.2, hs2, hs3, hs4⟩
  obtain ⟨δ_a, hδ_a_pos, hδ_a⟩ := Metric.eventually_nhds_iff.mp hgood_nhds
  let δ_a' : ℝ := δ_a / 2; let r_y : ℝ := min δ_a r_G
  have hUs_good : ∀ s ∈ Metric.ball p₀ (2 * δ_a') ×ˢ Metric.ball (0 : Point) r_y,
      s.1 ∈ Ω_cov ∧ s.2 ∈ Metric.ball (0 : Point) r_G ∧ s ∈ P' ∧
      (R s).det ≠ 0 ∧ ∀ q : Index, d s q ≠ 0 := fun s ⟨hs1, hs2⟩ => by
    apply hδ_a; rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · have h1 : dist s.1 p₀ < 2 * (δ_a / 2) := hs1; linarith
    · rw [dist_zero_right]; exact lt_of_lt_of_le (mem_ball_zero_iff.mp hs2) (min_le_left _ _)
  obtain ⟨δ_φ, hδ_φ_pos, hδ_φ⟩ := Metric.eventually_nhds_iff.mp
    ((hφ_an (p₀, 0) ⟨hp₀, Metric.mem_ball_self hρN_pos⟩).continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by rw [(hPt p₀ hp₀).2.2.1]; exact Metric.mem_ball_self (lt_min hδ_a_pos hrG_pos))))
  let δ_b : ℝ := min δ_a' (δ_φ / 2); let r_b : ℝ := min (min δ_φ (r_N / 400)) (Tm_N / 40)
  have hUs_sub : Metric.ball p₀ (2 * δ_b) ×ˢ Metric.ball (0 : Point) r_y ⊆
      Metric.ball p₀ (2 * δ_a') ×ˢ Metric.ball (0 : Point) r_y :=
    prod_mono (Metric.ball_subset_ball (by dsimp [δ_b]; linarith [min_le_left δ_a' (δ_φ / 2)])) Subset.rfl
  have hd_an_Us : ∀ q, AnalyticOnNhd ℂ (fun s => d s q) (Metric.ball p₀ (2 * δ_b) ×ˢ Metric.ball 0 r_y) :=
    fun q s hs =>
      let hsg := hUs_good s (hUs_sub hs)
      s31b2a1a_vecMul_inv_an (fun a b => hR_an_P' a b s hsg.2.2.1) hsg.2.2.2.1
        (fun a => hell_an_P' a s hsg.2.2.1) q
  have hQ_glob : ∀ s ∈ Metric.ball p₀ (2 * δ_b) ×ˢ Metric.ball (0 : Point) r_y,
      let Qmat : Matrix Index Index ℂ := Matrix.diagonal (d s) * (R s * (G s)⁻¹ * (R s)ᵀ) * Matrix.diagonal (d s)
      ∀ a b : Index, Qmat a b = Qmat (0, 0) (1, 1) * FixedTangent.metric a b := by
    intro ⟨p, y⟩ ⟨hp, hy⟩ Qmat a b
    have hr_y_pos : 0 < r_y := lt_min hδ_a_pos hrG_pos
    have hpΩ : p ∈ Ω_cov := (hUs_good (p, 0) (hUs_sub ⟨hp, Metric.mem_ball_self hr_y_pos⟩)).1
    let Qfn : Point → Matrix Index Index ℂ := fun y' =>
      Matrix.diagonal (d (p, y')) * (R (p, y') * (G (p, y'))⁻¹ * (R (p, y'))ᵀ) * Matrix.diagonal (d (p, y'))
    have hQfn_an : ∀ u v : Index, AnalyticOnNhd ℂ (fun y' => Qfn y' u v) (Metric.ball (0 : Point) r_y) := by
      intro u v y' hy'
      have hsg := hUs_good (p, y') (hUs_sub ⟨hp, hy'⟩)
      have hinc : AnalyticAt ℂ (fun x : Point => (p, x)) y' := analyticAt_const.prod analyticAt_id
      have hR' : ∀ i j, AnalyticAt ℂ (fun x => R (p, x) i j) y' := fun i j =>
        (hR_an_P' i j (p, y') hsg.2.2.1).comp_of_eq hinc rfl
      have hd' : ∀ i, AnalyticAt ℂ (fun x => d (p, x) i) y' := fun i =>
        (hd_an_Us i (p, y') ⟨hp, hy'⟩).comp_of_eq hinc rfl
      have hG' : ∀ i j, AnalyticAt ℂ (fun x => G (p, x) i j) y' := fun i j =>
        (hG_an i j (p, y') ⟨hsg.1, hsg.2.1⟩).comp_of_eq hinc rfl
      have hGinv' : ∀ i j, AnalyticAt ℂ (fun x => (G (p, x))⁻¹ i j) y' := fun i j =>
        AnalyticMatrixInverse.analyticAt_inverse_component (fun x => G (p, x)) hG'
          (hG_sym (p, y') ⟨hsg.1, hsg.2.1⟩).1 i j
      have hQ_eq : (fun x => Qfn x u v) =
          fun x => d (p, x) u * (∑ i : Index, ∑ j : Index, R (p, x) u i * (G (p, x))⁻¹ i j * R (p, x) v j) * d (p, x) v := by
        ext x; simp [Qfn, Matrix.mul_apply, Matrix.diagonal_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [hQ_eq]
      exact ((hd' u).fun_mul (Finset.analyticAt_fun_sum Finset.univ fun i _ =>
        Finset.analyticAt_fun_sum Finset.univ fun j _ =>
          ((hR' u i).fun_mul (hGinv' i j)).fun_mul (hR' v j))).fun_mul (hd' v)
    let diff : Point → ℂ := fun y' => Qfn y' a b - Qfn y' (0, 0) (1, 1) * FixedTangent.metric a b
    have hdiff_0 : diff =ᶠ[𝓝 (0 : Point)] 0 := by
      filter_upwards [hB1_at p hpΩ, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_y_pos)] with y' hy' hby'
      simp only [diff, Pi.zero_apply, sub_eq_zero]
      exact (hy' (hUs_good (p, y') (hUs_sub ⟨hp, hby'⟩)).2.2.1).2.2 a b
    exact sub_eq_zero.mp (((hQfn_an a b).sub ((hQfn_an (0, 0) (1, 1)).mul analyticOnNhd_const)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : Point) r_y).isPreconnected (Metric.mem_ball_self hr_y_pos) hdiff_0 hy)
  have hφ_map_b : ∀ p ∈ Metric.ball p₀ (2 * δ_b), ∀ x ∈ Metric.ball (0 : Point) r_b,
      φ_exp (p, x) ∈ Metric.ball (0 : Point) r_y := fun p hp x hx => by
    apply hδ_φ; rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · have h1 : dist p p₀ < 2 * δ_b := hp
      have h2 : δ_b ≤ δ_φ / 2 := min_le_right _ _; linarith
    · rw [dist_zero_right]
      exact lt_of_lt_of_le (mem_ball_zero_iff.mp hx) (le_trans (min_le_left _ _) (min_le_left _ _))
  refine ⟨P', corner, ref, T, δ_b, r_y, r_b, lt_min (half_pos hδ_a_pos) (half_pos hδ_φ_pos),
    fun p hp => (hUs_good (p, 0) (hUs_sub ⟨hp, Metric.mem_ball_self (lt_min hδ_a_pos hrG_pos)⟩)).1,
    lt_min hδ_a_pos hrG_pos, min_le_right _ _, lt_min (lt_min hδ_φ_pos (by linarith)) (by linarith),
    lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith),
    by have : r_b ≤ Tm_N / 40 := min_le_right _ _; linarith,
    fun s hs => (hUs_good s (hUs_sub hs)).2.2.1, hφ_map_b,
    fun s hs j => (hCorner s hs j).2, fun s hs => (hRef s hs).2, hT_an, hT_lift, hT_eq_tau,
    fun a b s hs => hR_an_P' a b s (hUs_good s (hUs_sub hs)).2.2.1, hd_an_Us,
    fun s hs => ⟨(hUs_good s (hUs_sub hs)).2.2.2.1, (hUs_good s (hUs_sub hs)).2.2.2.2, hQ_glob s hs⟩⟩

/-! ### 4. Lemma 2: Joint Analyticity of `(ξ, H, τH)`, Corner Independence & Exact `τH` Torsor Law -/

private lemma s31b2a1a_H_tauH_holo
    (hB1 : T_h_4c2d_lorentz_hit_symmetry_and_readout_v1)
    (hA0a : T_h_4c2d_lorentz_canon_kodaira_v1)
    (hA0b : T_h_4c2d_lorentz_hit_joint_holo_v1)
    {k : ℕ} {ι : Type} [Fintype ι]
    {B Ω_cov : Set (H1PassiveParameterV1 k)} {P_open P' : Set (H1PassivePointV1 k)}
    {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {r_G ρ_N r_N Tm_N δ_b r_y r_b : ℝ}
    {G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {φ_exp : H1PassiveParameterV1 k × Point → Point}
    {γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    {R : H1PassivePointV1 k → Matrix Index Index ℂ}
    {d : H1PassivePointV1 k → Index → ℂ}
    {T : Bool → Bool → ι → H1PassivePointV1 k × (ℂ × ℂ) → ℂ}
    {p₀ : H1PassiveParameterV1 k}
    (hΩ_sub_B : Ω_cov ⊆ B)
    (hRelSky : H1RelativeContactSkyCoordinatesV1 B P_open (fun p => opToCalibratedAffine (O p.1 p.2))
      (h1CanonicalHomogeneousSkyV1 O))
    (hρN_pos : 0 < ρ_N) (hrN_lt : r_N < ρ_N)
    (hΩrG_sub : Ω_cov ×ˢ Metric.ball (0 : Point) r_G ⊆ P_open)
    (hG_an : ∀ a b, AnalyticOnNhd ℂ (fun q => G q a b) (Ω_cov ×ˢ Metric.ball (0 : Point) r_G))
    (hG_sym : ∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) r_G, (G q).det ≠ 0 ∧ ∀ a b, G q a b = G q b a)
    (hgN_an : ∀ a b, AnalyticOnNhd ℂ (fun q => gN q a b) (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N))
    (hF_an : ∀ a b, AnalyticOnNhd ℂ (fun q => F_N q a b) (Ω_cov ×ˢ Metric.ball (0 : Point) r_N))
    (hφ_an : AnalyticOnNhd ℂ φ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N))
    (hφ_maps : ∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N, φ_exp q ∈ Metric.ball (0 : Point) r_G)
    (hPt : ∀ p ∈ Ω_cov,
      IsFixedMarkIsometryVia (fun x => φ_exp (p, x)) (fun x => gN (p, x)) (fun x => G (p, x)) ∧
      IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
        (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N)
    (hball_sub : Metric.ball p₀ (2 * δ_b) ⊆ Ω_cov)
    (hr_y_le : r_y ≤ r_G) (hr_b_pos : 0 < r_b) (hr_b_lt : r_b < r_N / 200)
    (hUs_P' : Metric.ball p₀ (2 * δ_b) ×ˢ Metric.ball (0 : Point) r_y ⊆ P')
    (hφ_ry : ∀ p ∈ Metric.ball p₀ (2 * δ_b), ∀ x ∈ Metric.ball (0 : Point) r_b,
      φ_exp (p, x) ∈ Metric.ball (0 : Point) r_y)
    (hT_an : ∀ a b i, AnalyticOnNhd ℂ (T a b i)
      (h1ActualAffineSkyWindowV1 P' (fun s => opToCalibratedAffine (O s.1.1 s.1.2)) Prod.snd a b i))
    (hT_lift : ∀ s ∈ P', H1ActualAffineSkyLiftAtV1 (opToCalibratedAffine (O s.1.1 s.1.2)) s.2
      (fun a b z i => T a b i (s, z)))
    (hR_an : ∀ a b, AnalyticOnNhd ℂ (fun s => R s a b) (Metric.ball p₀ (2 * δ_b) ×ˢ Metric.ball 0 r_y))
    (hd_an : ∀ q, AnalyticOnNhd ℂ (fun s => d s q) (Metric.ball p₀ (2 * δ_b) ×ˢ Metric.ball 0 r_y))
    (hGood : ∀ s ∈ Metric.ball p₀ (2 * δ_b) ×ˢ Metric.ball (0 : Point) r_y,
      (R s).det ≠ 0 ∧ (∀ q : Index, d s q ≠ 0) ∧
      let Qmat : Matrix Index Index ℂ := Matrix.diagonal (d s) * (R s * (G s)⁻¹ * (R s)ᵀ) * Matrix.diagonal (d s)
      ∀ a b : Index, Qmat a b = Qmat (0, 0) (1, 1) * FixedTangent.metric a b) :
    let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => opToCalibratedAffine (O p.1 p.2)
    let ξ := s31b2a1a_xi G F_N φ_exp R d
    let H := s31b2a1a_H Cf G F_N φ_exp R d
    let τH := s31b2a1a_tauH T G F_N φ_exp R d
    (∀ p ∈ Metric.ball p₀ (2 * δ_b), ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), ‖hitBase c w‖ < r_b →
      ξ p c w ≠ 0 ∧ ξ p c w (0, 0) * ξ p c w (1, 1) = ξ p c w (1, 0) * ξ p c w (0, 1) ∧
      (∀ (a b : Bool), ξ p c w (p1Hat a, p1Hat b) ≠ 0 →
        AtlasSame (Cf p).O (Cf p).phi (H p c w)
          ((Cf p).Q (φ_exp (p, hitBase c w)) a b (s31b2a1a_zOf (ξ p c w) (a, b))) ∧
        ∀ i : ι, AtlasInChart (Cf p).O (H p c w) i →
          τH p c w i = T a b i ((p, φ_exp (p, hitBase c w)), s31b2a1a_zOf (ξ p c w) (a, b)))) ∧
    (∀ p ∈ Metric.ball p₀ (2 * δ_b), ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), ‖hitBase c w‖ < r_b →
      (H p c w).2 ∈ (Cf p).U (H p c w).1 ∧
      (∀ i : ι, AtlasInChart (Cf p).O (H p c w) i →
        (∀ᶠ q in 𝓝 (p, w), AtlasInChart (Cf q.1).O (H q.1 c q.2) i) ∧
        AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) =>
          atlasCoord (Cf q.1).phi (H q.1 c q.2) i) (p, w) ∧
        AnalyticAt ℂ (fun q : H1PassiveParameterV1 k × (Fin 5 → ℂ) => τH q.1 c q.2 i) (p, w)) ∧
      (∀ i j : ι, AtlasInChart (Cf p).O (H p c w) i → AtlasInChart (Cf p).O (H p c w) j →
        let y := atlasCoord (Cf p).phi (H p c w) i
        τH p c w j = ((Cf p).c i j y)⁻¹ * τH p c w i + (Cf p).a i j y)) := by
  intro Cf ξ H τH
  have hr_b_lt_rN : r_b < r_N := by linarith
  have hr_b_lt_ρN : r_b < ρ_N := lt_trans hr_b_lt_rN hrN_lt
  have hhb_an : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), AnalyticAt ℂ (hitBase c) w := fun c w =>
    AnalyticAt.pi fun q => by
      unfold hitBase; split_ifs
      · exact analyticAt_const
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).analyticAt w
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1).analyticAt w
      · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt w
  have hnd_an : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ) (b : Index),
      AnalyticAt ℂ (fun u => nullDir c (hitDir u) b) w := fun c w b => by
    unfold nullDir hitDir p1Spinor
    split_ifs <;> first
      | exact analyticAt_const
      | exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 3).analyticAt w).fun_mul analyticAt_const
      | exact analyticAt_const.fun_mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4).analyticAt w)
      | exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 3).analyticAt w).fun_mul
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4).analyticAt w)
  have hPart1_full : ∀ p ∈ Metric.ball p₀ (2 * δ_b), ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), ‖hitBase c w‖ < r_b →
      ξ p c w ≠ 0 ∧ ξ p c w (0, 0) * ξ p c w (1, 1) = ξ p c w (1, 0) * ξ p c w (0, 1) ∧
      (∀ q : Index, AnalyticAt ℂ (fun u : H1PassiveParameterV1 k × (Fin 5 → ℂ) => ξ u.1 c u.2 q) (p, w)) ∧
      (∀ (a b : Bool), ξ p c w (p1Hat a, p1Hat b) ≠ 0 →
        AtlasSame (Cf p).O (Cf p).phi (H p c w)
          ((Cf p).Q (φ_exp (p, hitBase c w)) a b (s31b2a1a_zOf (ξ p c w) (a, b))) ∧
        ∀ i : ι, AtlasInChart (Cf p).O (H p c w) i →
          τH p c w i = T a b i ((p, φ_exp (p, hitBase c w)), s31b2a1a_zOf (ξ p c w) (a, b))) := by
    intro p hp c w hhb
    have hpΩ : p ∈ Ω_cov := hball_sub hp
    set x := hitBase c w
    have hx_rN : x ∈ Metric.ball (0 : Point) r_N := mem_ball_zero_iff.mpr (lt_trans hhb hr_b_lt_rN)
    have hx_ρN : x ∈ Metric.ball (0 : Point) ρ_N := mem_ball_zero_iff.mpr (lt_trans hhb hr_b_lt_ρN)
    set y := φ_exp (p, x)
    have hy_ry : y ∈ Metric.ball (0 : Point) r_y := hφ_ry p hp x (mem_ball_zero_iff.mpr hhb)
    have hy_rG : y ∈ Metric.ball (0 : Point) r_G := Metric.ball_subset_ball hr_y_le hy_ry
    have hpy_P : (p, y) ∈ P_open := hΩrG_sub ⟨hpΩ, hy_rG⟩
    have hpy_P' : (p, y) ∈ P' := hUs_P' ⟨hp, hy_ry⟩
    have hHit := (hPt p hpΩ).2
    have hiso := hA0a.1 (G := fun z => G (p, z)) (gN := fun z => gN (p, z)) (φ := fun z => φ_exp (p, z)) hρN_pos
      (fun a b z hz => (hG_an a b (p, z) ⟨hpΩ, hz⟩).comp_of_eq (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun z' : Point => (p, z')) z) rfl)
      (fun a b z hz => (hgN_an a b (p, z) ⟨hpΩ, hz⟩).comp_of_eq (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun z' : Point => (p, z')) z) rfl)
      (fun z hz => (hHit.2.2.2.2.1 z (mem_ball_zero_iff.mp hz)).2.2)
      (fun z hz => (hφ_an (p, z) ⟨hpΩ, hz⟩).comp_of_eq (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun z' : Point => (p, z')) z) rfl)
      (fun z hz => hφ_maps (p, z) ⟨hpΩ, hz⟩) (hPt p hpΩ).1
    have hF_orth := (hHit.2.2.2.2.2.1.2 x hx_rN).2.1
    have hF_det : (F_N (p, x)).det ≠ 0 := fun h0 => by
      have hdet := congrArg Matrix.det hF_orth
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hdet
      exact s31b2a1a_eta_det_ne hdet.symm
    set kN := canonDir (fun z' => F_N (p, z')) c w
    have hkN_ne : kN ≠ 0 := fun h0 => by
      have h0' : (F_N (p, x)).mulVec (nullDir c (hitDir w)) = 0 := h0
      have hmul := congrArg (F_N (p, x))⁻¹.mulVec h0'
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF_det),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
      exact s31b2a1a_nullDir_ne_zero c (hitDir w) hmul
    have hkN_null : metricPair (gN (p, x)) kN kN = 0 := by
      rw [← s31b2a1a_nullDir_eta_null c (hitDir w), ← hF_orth]; unfold kN canonDir metricPair
      conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    set kG := fderiv ℂ (fun x' => φ_exp (p, x')) x kN
    have hkG_ne : kG ≠ 0 := fun h0 => hkN_ne (hiso.2 x hx_ρN kN h0)
    have hkG_null : metricPair (G (p, y)) kG kG = 0 := by rw [hiso.1 x hx_ρN kN kN]; exact hkN_null
    have hgs := hG_sym (p, y) ⟨hpΩ, hy_rG⟩; have hgd := hGood (p, y) ⟨hp, hy_ry⟩
    have hrank1 := hB1.2.1.2 hgs.2 hgs.1 hgd.1 hgd.2.1 hgd.2.2 kG hkG_ne hkG_null
    have hξ_an : ∀ q : Index,
        AnalyticAt ℂ (fun u : H1PassiveParameterV1 k × (Fin 5 → ℂ) => ξ u.1 c u.2 q) (p, w) := by
      let E := H1PassiveParameterV1 k × (Fin 5 → ℂ)
      have hpx_an : AnalyticAt ℂ (fun u : E => (u.1, hitBase c u.2)) (p, w) :=
        analyticAt_fst.prod ((hhb_an c w).comp_of_eq (analyticAt_snd (p := (p, w))) rfl)
      have hpy_an : AnalyticAt ℂ (fun u : E => (u.1, φ_exp (u.1, hitBase c u.2))) (p, w) :=
        analyticAt_fst.prod ((hφ_an (p, x) ⟨hpΩ, hx_ρN⟩).comp_of_eq hpx_an rfl)
      have hcd_an : ∀ a : Index, AnalyticAt ℂ (fun u : E => canonDir (fun z' => F_N (u.1, z')) c u.2 a) (p, w) := by
        intro a; unfold canonDir; simp only [Matrix.mulVec, dotProduct]
        exact Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          ((hF_an a b (p, x) ⟨hpΩ, hx_rN⟩).comp_of_eq hpx_an rfl).fun_mul
            ((hnd_an c w b).comp_of_eq (analyticAt_snd (p := (p, w))) rfl)
      have hfd_φ : AnalyticAt ℂ (fun u : E => fderiv ℂ φ_exp (u.1, hitBase c u.2)) (p, w) :=
        ((hφ_an (p, x) ⟨hpΩ, hx_ρN⟩).fderiv).comp_of_eq hpx_an rfl
      have hφ_ev : ∀ᶠ u : E in 𝓝 (p, w), DifferentiableAt ℂ φ_exp (u.1, hitBase c u.2) :=
        hpx_an.continuousAt.tendsto.eventually
          ((hφ_an (p, x) ⟨hpΩ, hx_ρN⟩).eventually_analyticAt.mono fun _ h => h.differentiableAt)
      have hkG_an : ∀ a : Index, AnalyticAt ℂ (fun u : E =>
          fderiv ℂ (fun x' => φ_exp (u.1, x')) (hitBase c u.2) (canonDir (fun z' => F_N (u.1, z')) c u.2) a) (p, w) :=
        s31b2a1a_dphi_vec_an hφ_ev hfd_φ hcd_an
      have hmp_an : ∀ u_idx : Index, AnalyticAt ℂ (fun u : E =>
          metricPair (G (u.1, φ_exp (u.1, hitBase c u.2)))
            (fderiv ℂ (fun x' => φ_exp (u.1, x')) (hitBase c u.2) (canonDir (fun z' => F_N (u.1, z')) c u.2))
            (Pi.single u_idx (1 : ℂ))) (p, w) := by
        intro u_idx; unfold metricPair dotProduct
        refine Finset.analyticAt_fun_sum Finset.univ fun a _ => (hkG_an a).fun_mul ?_
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.analyticAt_fun_sum Finset.univ fun b _ =>
          ((hG_an a b (p, y) ⟨hpΩ, hy_rG⟩).comp_of_eq hpy_an rfl).fun_mul analyticAt_const
      intro q
      exact (s31b2a1a_vecMul_inv_an (fun a b => (hR_an a b (p, y) ⟨hp, hy_ry⟩).comp_of_eq hpy_an rfl)
        hgd.1 hmp_an q).div ((hd_an q (p, y) ⟨hp, hy_ry⟩).comp_of_eq hpy_an rfl) (hgd.2.1 q)
    refine ⟨hrank1.1, hrank1.2, hξ_an, fun a b hab => ?_⟩
    have h1 := hA0b.2.2.1 (hRelSky.atlas (p, y) hpy_P) (hRelSky.sky (p, y) hpy_P) hrank1.2 (s31b2a1a_abOf_ne hrank1.1) hab
    exact ⟨h1.1, fun i hi => h1.2 (fun a' b' z' j => T a' b' j ((p, y), z')) (hT_lift (p, y) hpy_P') i hi⟩
  refine ⟨fun p hp c w hhb => let h := hPart1_full p hp c w hhb; ⟨h.1, h.2.1, h.2.2.2⟩,
    fun p hp c w hhb => ?_⟩
  have hpΩ : p ∈ Ω_cov := hball_sub hp
  set x := hitBase c w; set y := φ_exp (p, x)
  have hy_ry : y ∈ Metric.ball (0 : Point) r_y := hφ_ry p hp x (mem_ball_zero_iff.mpr hhb)
  have hpy_P : (p, y) ∈ P_open := hΩrG_sub ⟨hpΩ, Metric.ball_subset_ball hr_y_le hy_ry⟩
  have hpy_P' : (p, y) ∈ P' := hUs_P' ⟨hp, hy_ry⟩
  have hA_p := hRelSky.atlas (p, y) hpy_P
  have hP1 := hPart1_full p hp c w hhb
  set ab₀ := s31b2a1a_abOf (ξ p c w)
  have hab₀_ne : ξ p c w (p1Hat ab₀.1, p1Hat ab₀.2) ≠ 0 := s31b2a1a_abOf_ne hP1.1
  have hHU : (H p c w).2 ∈ (Cf p).U (H p c w).1 :=
    (hA_p.2.1 _ _).2 ((hRelSky.sky (p, y) hpy_P).1 ab₀.1 ab₀.2 (s31b2a1a_zOf (ξ p c w) ab₀)
      ab₀.1 ab₀.2 (s31b2a1a_zOf (ξ p c w) ab₀) ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
  refine ⟨hHU, fun i hi => ?_, fun i j hi hj =>
    (hT_lift (p, y) hpy_P').overlap ab₀.1 ab₀.2 (s31b2a1a_zOf (ξ p c w) ab₀) i j hi hj⟩
  let E := H1PassiveParameterV1 k × (Fin 5 → ℂ)
  have hz_an : AnalyticAt ℂ (fun u : E => s31b2a1a_zOf (ξ u.1 c u.2) ab₀) (p, w) :=
    ((hP1.2.2.1 _).div (hP1.2.2.1 _) hab₀_ne).prod ((hP1.2.2.1 _).div (hP1.2.2.1 _) hab₀_ne)
  have hpx_an : AnalyticAt ℂ (fun u : E => (u.1, hitBase c u.2)) (p, w) :=
    analyticAt_fst.prod ((hhb_an c w).comp_of_eq (analyticAt_snd (p := (p, w))) rfl)
  have hpy_an : AnalyticAt ℂ (fun u : E => (u.1, φ_exp (u.1, hitBase c u.2))) (p, w) :=
    analyticAt_fst.prod ((hφ_an (p, x) ⟨hpΩ, mem_ball_zero_iff.mpr (lt_trans hhb hr_b_lt_ρN)⟩).comp_of_eq hpx_an rfl)
  let fHom : E → H1SkyHomogeneousPtV1 (H1PassiveParameterV1 k) := fun u =>
    ((u.1, φ_exp (u.1, hitBase c u.2)),
      (p1Spinor ab₀.1 (s31b2a1a_zOf (ξ u.1 c u.2) ab₀).1,
       p1Spinor ab₀.2 (s31b2a1a_zOf (ξ u.1 c u.2) ab₀).2))
  have hfHom_an : AnalyticAt ℂ fHom (p, w) := by
    have hsp1_an : AnalyticAt ℂ (fun u : E => p1Spinor ab₀.1 (s31b2a1a_zOf (ξ u.1 c u.2) ab₀).1) (p, w) :=
      AnalyticAt.pi fun s => by
        unfold p1Spinor; split_ifs
        · exact analyticAt_const
        · exact (analyticAt_fst (p := s31b2a1a_zOf (ξ p c w) ab₀)).comp_of_eq hz_an rfl
    have hsp2_an : AnalyticAt ℂ (fun u : E => p1Spinor ab₀.2 (s31b2a1a_zOf (ξ u.1 c u.2) ab₀).2) (p, w) :=
      AnalyticAt.pi fun s => by
        unfold p1Spinor; split_ifs
        · exact analyticAt_const
        · exact (analyticAt_snd (p := s31b2a1a_zOf (ξ p c w) ab₀)).comp_of_eq hz_an rfl
    exact hpy_an.prod (hsp1_an.prod hsp2_an)
  have hsp1_ne : p1Spinor ab₀.1 (s31b2a1a_zOf (ξ p c w) ab₀).1 ≠ 0 := fun h0 => by
    have := congrFun h0 (p1Hat ab₀.1); simp [p1Spinor] at this
  have hsp2_ne : p1Spinor ab₀.2 (s31b2a1a_zOf (ξ p c w) ab₀).2 ≠ 0 := fun h0 => by
    have := congrFun h0 (p1Hat ab₀.2); simp [p1Spinor] at this
  obtain ⟨j₀, hj₀_ev, hj₀_an⟩ := hRelSky.homogeneous_read (fHom (p, w)) hpy_P hsp1_ne hsp2_ne
  have hsame_hom_0 : AtlasSame (Cf p).O (Cf p).phi (h1CanonicalHomogeneousSkyV1 O (fHom (p, w))) (H p c w) :=
    hRelSky.same_sky (p, y) hpy_P ab₀.1 ab₀.2 (s31b2a1a_zOf (ξ p c w) ab₀)
  have hcoord_j₀_O : (p, atlasCoord (Cf p).phi (h1CanonicalHomogeneousSkyV1 O (fHom (p, w))) j₀) ∈
      h1RelativeContactOverlapV1 B Cf j₀ i := by
    refine ⟨hΩ_sub_B hpΩ, ?_⟩
    have hi_hom := (s31b2a1a_atlasInChart_of_same hA_p (s31b2a1a_atlasSame_symm hA_p hsame_hom_0) hi).1
    have hsym1 := hA_p.2.2.2.2.1 _ j₀ hj₀_ev.self_of_nhds
    have hsym2 := hA_p.2.2.2.2.2.1 _ j₀ _ hj₀_ev.self_of_nhds
    exact (hA_p.2.2.2.2.2.2.1 j₀ _ i _ hsym1 (by rwa [hsym2])).1
  have hpair_an : AnalyticAt ℂ (fun u : E =>
      (u.1, atlasCoord (Cf u.1).phi (h1CanonicalHomogeneousSkyV1 O (fHom u)) j₀)) (p, w) :=
    analyticAt_fst.prod (hj₀_an.comp_of_eq hfHom_an rfl)
  have hev_H : ∀ᶠ u : E in 𝓝 (p, w),
      AtlasInChart (Cf u.1).O (H u.1 c u.2) i ∧
      atlasCoord (Cf u.1).phi (H u.1 c u.2) i =
        (Cf u.1).phi j₀ i (atlasCoord (Cf u.1).phi (h1CanonicalHomogeneousSkyV1 O (fHom u)) j₀) ∧
      τH u.1 c u.2 i = T ab₀.1 ab₀.2 i ((u.1, φ_exp (u.1, hitBase c u.2)), s31b2a1a_zOf (ξ u.1 c u.2) ab₀) := by
    filter_upwards [(continuous_fst.continuousAt (x := (p, w))).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hp),
      (continuous_norm.comp ((s31b2a1a_hitBase_cont c).comp continuous_snd)).continuousAt.preimage_mem_nhds
        (isOpen_Iio.mem_nhds hhb),
      (hP1.2.2.1 _).continuousAt.eventually_ne hab₀_ne,
      hfHom_an.continuousAt.tendsto.eventually hj₀_ev,
      hpair_an.continuousAt.preimage_mem_nhds ((hRelSky.overlap_open j₀ i).mem_nhds hcoord_j₀_O)] with u hu1 hu2 hu3 hu4 hu5
    have huy : (u.1, φ_exp (u.1, hitBase c u.2)) ∈ P_open :=
      hΩrG_sub ⟨hball_sub hu1, Metric.ball_subset_ball hr_y_le (hφ_ry u.1 hu1 _ (mem_ball_zero_iff.mpr hu2))⟩
    have hAu := hRelSky.atlas _ huy
    have hsame_HQ := (hPart1_full u.1 hu1 c u.2 hu2).2.2.2 ab₀.1 ab₀.2 hu3
    have hsame_all := s31b2a1a_atlasSame_trans hAu (hRelSky.same_sky _ huy ab₀.1 ab₀.2 _) (s31b2a1a_atlasSame_symm hAu hsame_HQ.1)
    have htr := hAu.2.2.2.2.2.2.1 _ j₀ i _ hu4 hu5.2
    have hconv := s31b2a1a_atlasInChart_of_same hAu hsame_all htr.1
    exact ⟨hconv.1, by rw [hconv.2]; exact htr.2.symm, hsame_HQ.2 i hconv.1⟩
  exact ⟨hev_H.mono fun u hu => hu.1,
    ((hRelSky.transition_an j₀ i _ hcoord_j₀_O).comp_of_eq hpair_an rfl).congr (hev_H.mono fun u hu => hu.2.1.symm),
    ((hT_an ab₀.1 ab₀.2 i ((p, y), s31b2a1a_zOf (ξ p c w) ab₀) ⟨hpy_P', hi⟩).comp_of_eq (hpy_an.prod hz_an) rfl).congr
      (hev_H.mono fun u hu => hu.2.2.symm)⟩

/-! ### 5. Lemma 3: Near-Origin Characterization, Central Sky Coverage & Zero-Time `canonHitAt` -/

private lemma s31b2a1a_near_origin_and_central
    (hB1 : T_h_4c2d_lorentz_hit_symmetry_and_readout_v1)
    (hA0a : T_h_4c2d_lorentz_canon_kodaira_v1)
    {k : ℕ} {ι : Type} [Fintype ι]
    {B Ω_cov : Set (H1PassiveParameterV1 k)} {P_open P' : Set (H1PassivePointV1 k)}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {r_G ρ_N r_N Tm_N δ_b r_y r_b : ℝ}
    {G gN F_N : H1PassiveParameterV1 k × Point → Matrix Index Index ℂ}
    {φ_exp : H1PassiveParameterV1 k × Point → Point}
    {γ_N : H1PassiveParameterV1 k × (Point × Point × ℂ) → Point}
    {corner : Index → ι} {ref : ι}
    {T : Bool → Bool → ι → H1PassivePointV1 k × (ℂ × ℂ) → ℂ}
    {p₀ : H1PassiveParameterV1 k}
    (hRelSky : H1RelativeContactSkyCoordinatesV1 B P_open (fun p => opToCalibratedAffine (O p.1 p.2))
      (h1CanonicalHomogeneousSkyV1 O))
    (hIndOp : ∀ p ∈ Ω_cov, IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2))
    (hrG_pos : 0 < r_G) (hρN_pos : 0 < ρ_N) (hrN_lt : r_N < ρ_N)
    (hΩrG_sub : Ω_cov ×ˢ Metric.ball (0 : Point) r_G ⊆ P_open)
    (hG_an : ∀ a b, AnalyticOnNhd ℂ (fun q => G q a b) (Ω_cov ×ˢ Metric.ball (0 : Point) r_G))
    (hG_sym : ∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) r_G, (G q).det ≠ 0 ∧ ∀ a b, G q a b = G q b a)
    (hgN_an : ∀ a b, AnalyticOnNhd ℂ (fun q => gN q a b) (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N))
    (hφ_an : AnalyticOnNhd ℂ φ_exp (Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N))
    (hφ_maps : ∀ q ∈ Ω_cov ×ˢ Metric.ball (0 : Point) ρ_N, φ_exp q ∈ Metric.ball (0 : Point) r_G)
    (hPt : ∀ p ∈ Ω_cov,
      CalibratedAffineRecovers (opToCalibratedAffine (O p.1 p.2)) (fun x => G (p, x)) ∧
      IsMarkedEinsteinGerm (L p.1 p.2) (fun x => gN (p, x)) ∧
      φ_exp (p, 0) = 0 ∧
      HasFDerivAt (fun x => φ_exp (p, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      IsFixedMarkIsometryVia (fun x => φ_exp (p, x)) (fun x => gN (p, x)) (fun x => G (p, x)) ∧
      IsHitFlowData (fun x => gN (p, x)) (fun x => F_N (p, x))
        (fun x k t => γ_N (p, x, k, t)) ρ_N r_N 5 Tm_N)
    (hball_sub : Metric.ball p₀ (2 * δ_b) ⊆ Ω_cov)
    (hr_y_pos : 0 < r_y) (hr_b_pos : 0 < r_b) (hr_b_lt : r_b < r_N / 200) (hTm_gt : 20 * r_b < Tm_N)
    (hUs_P' : Metric.ball p₀ (2 * δ_b) ×ˢ Metric.ball (0 : Point) r_y ⊆ P')
    (hCorner : ∀ s ∈ P', ∀ j : Index,
      AtlasInChart (opToCalibratedAffine (O s.1.1 s.1.2)).O
        ((opToCalibratedAffine (O s.1.1 s.1.2)).Q s.2 (decide (j.1 = 1)) (decide (j.2 = 1)) (0, 0)) (corner j))
    (hRef : ∀ s ∈ P', AtlasInChart (opToCalibratedAffine (O s.1.1 s.1.2)).O
      ((opToCalibratedAffine (O s.1.1 s.1.2)).Q s.2 false false (1, 1)) ref)
    (hT_eq_tau : ∀ s ∈ P',
      H1ActualAffineSkyLiftAtV1 (opToCalibratedAffine (O s.1.1 s.1.2)) s.2
        ((opToCalibratedAffine (O s.1.1 s.1.2)).tau s.2) →
      ∀ a b z i, AtlasInChart (opToCalibratedAffine (O s.1.1 s.1.2)).O
        ((opToCalibratedAffine (O s.1.1 s.1.2)).Q s.2 a b z) i →
        T a b i (s, z) = (opToCalibratedAffine (O s.1.1 s.1.2)).tau s.2 a b z i)
    (hH_corner : ∀ p ∈ Metric.ball p₀ (2 * δ_b), ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), ‖hitBase c w‖ < r_b →
      let Cf := fun q : H1PassiveParameterV1 k => opToCalibratedAffine (O q.1 q.2)
      let R := h1SkyKodCornersV1 (fun s : H1PassivePointV1 k => Cf s.1) Prod.snd corner
      let d := fun s : H1PassivePointV1 k => h1SkyKodReferenceV1 (fun s' : H1PassivePointV1 k => Cf s'.1) Prod.snd ref s ᵥ* (R s)⁻¹
      let ξ := s31b2a1a_xi G F_N φ_exp R d
      ξ p c w ≠ 0 ∧ ξ p c w (0, 0) * ξ p c w (1, 1) = ξ p c w (1, 0) * ξ p c w (0, 1) ∧
      ∀ a b : Bool, ξ p c w (p1Hat a, p1Hat b) ≠ 0 →
        AtlasSame (Cf p).O (Cf p).phi (s31b2a1a_H Cf G F_N φ_exp R d p c w)
          ((Cf p).Q (φ_exp (p, hitBase c w)) a b (s31b2a1a_zOf (ξ p c w) (a, b))))
    {p : H1PassiveParameterV1 k} (hp : p ∈ Metric.ball p₀ (2 * δ_b)) :
    let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun q => opToCalibratedAffine (O q.1 q.2)
    let R := h1SkyKodCornersV1 (fun s : H1PassivePointV1 k => Cf s.1) Prod.snd corner
    let d := fun s : H1PassivePointV1 k => h1SkyKodReferenceV1 (fun s' : H1PassivePointV1 k => Cf s'.1) Prod.snd ref s ᵥ* (R s)⁻¹
    let H := s31b2a1a_H Cf G F_N φ_exp R d
    let τH := s31b2a1a_tauH T G F_N φ_exp R d
    let V74 : ℝ → Bool × Bool → Set (Fin 5 → ℂ) :=
      fun r c => {w | ‖hitBase c w‖ < r ∧ ‖w 3‖ < 7 / 4 ∧ ‖w 4‖ < 7 / 4}
    (∃ r_loc : ℝ, 0 < r_loc ∧ r_loc ≤ r_b ∧
      ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), ‖hitBase c w‖ < r_loc →
        let x := hitBase c w; let y := φ_exp (p, x)
        let kG := fderiv ℂ (fun x' => φ_exp (p, x')) x (canonDir (fun z' => F_N (p, z')) c w)
        (∃ (a b : Bool) (z : ℂ × ℂ),
          AtlasSame (Cf p).O (Cf p).phi (H p c w) ((Cf p).Q y a b z) ∧
          (∀ i : ι, AtlasInChart (Cf p).O (H p c w) i → τH p c w i = (Cf p).tau y a b z i) ∧
          (∀ i : ι, AtlasInChart (Cf p).O ((Cf p).Q y a b z) i →
            ∃ μ : ℂ, μ ≠ 0 ∧ ∀ u : MPt,
              metricPair (G (p, y)) kG u = μ * skyKod (Cf p).phi (Cf p).alpha (Cf p).Q y u a b z i)) ∧
        (∀ (a' b' : Bool) (z' : ℂ × ℂ) (j : ι), AtlasInChart (Cf p).O ((Cf p).Q y a' b' z') j →
          (∃ μ : ℂ, μ ≠ 0 ∧ ∀ u : MPt,
            skyKod (Cf p).phi (Cf p).alpha (Cf p).Q y u a' b' z' j = μ * metricPair (G (p, y)) kG u) →
          AtlasSame (Cf p).O (Cf p).phi (H p c w) ((Cf p).Q y a' b' z'))) ∧
    (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      ∃ (c : Bool × Bool) (w : Fin 5 → ℂ),
        w ∈ V74 r_b c ∧ hitBase c w = 0 ∧ ‖w 3‖ ≤ 1 ∧ ‖w 4‖ ≤ 1 ∧
        AtlasSame (Cf p).O (Cf p).phi (H p c w) ((Cf p).Q 0 ab1 ab2 z)) ∧
    (∀ (c d_ch : Bool × Bool) (w w' : Fin 5 → ℂ),
      w ∈ V74 r_b c → w' ∈ V74 r_b d_ch → hitBase c w = 0 → hitBase d_ch w' = 0 →
      AtlasSame (Cf p).O (Cf p).phi (H p c w) (H p d_ch w') →
      ∃ s : ℂ, canonHitAt (fun x => F_N (p, x)) (fun x k t => γ_N (p, x, k, t)) Tm_N
        (hitBase c w) (canonDir (fun x => F_N (p, x)) c w) d_ch w' s 0) := by
  intro Cf R d H τH V74
  have hpΩ : p ∈ Ω_cov := hball_sub hp
  have hPt_p := hPt p hpΩ
  have hCobj : IsCalibratedAffineObject (L p.1 p.2) (Cf p) :=
    (hIndOp p hpΩ).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hr_b_lt_rN : r_b < r_N := by linarith
  have hr_b_lt_ρN : r_b < ρ_N := lt_trans hr_b_lt_rN hrN_lt
  obtain ⟨W_hol, hW_nhds, hW_hol⟩ := hCobj.1.2.2.1
  have hiso := hA0a.1 (G := fun z => G (p, z)) (gN := fun z => gN (p, z)) (φ := fun z => φ_exp (p, z)) hρN_pos
    (fun a b z hz => (hG_an a b (p, z) ⟨hpΩ, hz⟩).comp_of_eq (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun z' : Point => (p, z')) z) rfl)
    (fun a b z hz => (hgN_an a b (p, z) ⟨hpΩ, hz⟩).comp_of_eq (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun z' : Point => (p, z')) z) rfl)
    (fun z hz => (hPt_p.2.2.2.2.2.2.2.2.2.1 z (mem_ball_zero_iff.mp hz)).2.2)
    (fun z hz => (hφ_an (p, z) ⟨hpΩ, hz⟩).comp_of_eq (analyticAt_const.prod analyticAt_id : AnalyticAt ℂ (fun z' : Point => (p, z')) z) rfl)
    (fun z hz => hφ_maps (p, z) ⟨hpΩ, hz⟩) hPt_p.2.2.2.2.1
  have hEv_y : ∀ᶠ y in 𝓝 (0 : Point),
      y ∈ W_hol ∧ y ∈ Metric.ball (0 : Point) r_y ∧
      (∀ p' q' : Index, G (p, y) p' q' = G (p, y) q' p') ∧ (G (p, y)).det ≠ 0 ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart (Cf p).O ((Cf p).Q y ab1 ab2 z) i →
        ∀ (v : MPt) (w : ℂ × ℂ),
          fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord (Cf p).phi ((Cf p).Q q.1 ab1 ab2 q.2) i) (y, z) (v, w) = 0 →
          ∀ u : MPt, metricPair (G (p, y)) v u = affineVerticalPairing (Cf p) y ab1 ab2 z i v w u) ∧
      IsSkyAt (Cf p).O (Cf p).phi (Cf p).alpha (Cf p).c (Cf p).Q y ∧
      H1ActualAffineSkyLiftAtV1 (Cf p) y ((Cf p).tau y) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart (Cf p).O ((Cf p).Q y ab1 ab2 z) i →
        ∀ (v : MPt) (w : ℂ × ℂ),
          fderiv ℂ (fun q : MPt × (ℂ × ℂ) => atlasCoord (Cf p).phi ((Cf p).Q q.1 ab1 ab2 q.2) i) (y, z) (v, w) = 0 →
          (v, w) ≠ 0 →
          fderiv ℂ (fun q : MPt × (ℂ × ℂ) => (Cf p).tau q.1 ab1 ab2 q.2 i) (y, z) (v, w) ≠ 0) := by
    filter_upwards [hW_nhds, Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_y_pos),
      hPt_p.1.2, hCobj.1.2.2.2, hCobj.2.2.2.2.1] with y hyW hyry hrec hsky hlift
    exact ⟨hyW, hyry, hrec.1, hrec.2.1, hrec.2.2, hsky,
      s31b2a1a_skyLift_at hCobj.1.1 hsky hlift.1 hlift.2.1 hlift.2.2.1 hlift.2.2.2.1, hlift.2.2.2.2⟩
  have hφ_cont0 : ContinuousAt (fun x => φ_exp (p, x)) 0 :=
    ((hφ_an (p, 0) ⟨hpΩ, Metric.mem_ball_self hρN_pos⟩).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl).continuousAt
  obtain ⟨r_x, hr_x_pos, hr_x⟩ := Metric.eventually_nhds_iff.mp
    (hφ_cont0.tendsto.eventually (by rw [hPt_p.2.2.1]; exact hEv_y))
  let r_loc : ℝ := min r_b r_x
  have hP0 : (p, (0 : Point)) ∈ P_open := hΩrG_sub ⟨hpΩ, Metric.mem_ball_self hrG_pos⟩
  have hP'0 : (p, (0 : Point)) ∈ P' := hUs_P' ⟨hp, Metric.mem_ball_self hr_y_pos⟩
  have hSky0 := hRelSky.sky (p, 0) hP0
  have hG0 : G (p, 0) = FixedTangent.metric := by
    have hpull := hPt_p.2.2.2.2.1.2.2.2.self_of_nhds
    have hfd0 : ActualNonlinearMetricPullback.jacobian (fun x => φ_exp (p, x)) 0 = 1 := by
      ext a b; simp [ActualNonlinearMetricPullback.jacobian, hPt_p.2.2.2.1.fderiv, Pi.single_apply, Matrix.one_apply]
    rw [← hPt_p.2.1.2.2.1]
    simpa [ActualNonlinearMetricPullback.pullback, hPt_p.2.2.1, hfd0] using hpull
  have hF0 : F_N (p, 0) = 1 := hPt_p.2.2.2.2.2.2.2.2.2.2.1.1
  have hGsym0 := hG_sym (p, 0) ⟨hpΩ, Metric.mem_ball_self hrG_pos⟩
  have hNP0 := s31b2a1a_calRec_to_nullPair hPt_p.1.2.self_of_nhds.2.2 hSky0.2.2.1
    (fun a b z j hj => by
      obtain ⟨k0, hk0⟩ := hW_hol a b (0, z) ⟨mem_of_mem_nhds hW_nhds, mem_univ _⟩
      exact (s31b2a1a_atlasHolAt_change hCobj.1.1 hk0 hj).2)
    hCobj.2.2.2.2.1.self_of_nhds.2.2.2.2
  have hB1_0 := hB1.2.1.1 hSky0 (hCorner (p, 0) hP'0) (hRef (p, 0) hP'0) hGsym0.2 hGsym0.1 hNP0
  have hξ_at0 : ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), hitBase c w = 0 →
      s31b2a1a_xi G F_N φ_exp R d p c w = fun q =>
        ((fun u => metricPair (G (p, 0)) (nullDir c (hitDir w)) (Pi.single u (1 : ℂ))) ᵥ* (R (p, 0))⁻¹) q / d (p, 0) q := by
    intro c w hhb0; ext q
    simp only [s31b2a1a_xi, hhb0, hPt_p.2.2.1, canonDir, hF0, Matrix.one_mulVec, hPt_p.2.2.2.1.fderiv,
      ContinuousLinearMap.id_apply]
  refine ⟨⟨r_loc, lt_min hr_b_pos hr_x_pos, min_le_left _ _, fun c w hhb => ?_⟩, ?_, ?_⟩
  · set x := hitBase c w; set y := φ_exp (p, x)
    have hx_rb : ‖x‖ < r_b := lt_of_lt_of_le hhb (min_le_left _ _)
    have hy_ev := hr_x (by rw [dist_zero_right]; exact lt_of_lt_of_le hhb (min_le_right _ _))
    have hpy_P' : (p, y) ∈ P' := hUs_P' ⟨hp, hy_ev.2.1⟩
    have hHc := hH_corner p hp c w hx_rb
    have hNP_y := s31b2a1a_calRec_to_nullPair hy_ev.2.2.2.2.1 hy_ev.2.2.2.2.2.1.2.2.1
      (fun a' b' z' i' hi' => by
        obtain ⟨k0, hk0⟩ := hW_hol a' b' (y, z') ⟨hy_ev.1, mem_univ _⟩
        exact (s31b2a1a_atlasHolAt_change hCobj.1.1 hk0 hi').2) hy_ev.2.2.2.2.2.2.2
    have hB1_y := hB1.2.1.1 hy_ev.2.2.2.2.2.1 (hCorner (p, y) hpy_P') (hRef (p, y) hpy_P')
      hy_ev.2.2.1 hy_ev.2.2.2.1 hNP_y
    set ξ0 := s31b2a1a_xi G F_N φ_exp R d p c w
    set ab := s31b2a1a_abOf ξ0; set z := s31b2a1a_zOf ξ0 ab
    have hab_ne : ξ0 (p1Hat ab.1, p1Hat ab.2) ≠ 0 := s31b2a1a_abOf_ne hHc.1
    refine ⟨⟨ab.1, ab.2, z, hHc.2.2 ab.1 ab.2 hab_ne,
      fun i hi => hT_eq_tau (p, y) hpy_P' hy_ev.2.2.2.2.2.2.1 ab.1 ab.2 z i hi, fun i hi => ?_⟩, ?_⟩
    · have hF_orth := (hPt_p.2.2.2.2.2.2.2.2.2.2.1.2 x (mem_ball_zero_iff.mpr (lt_trans hx_rb hr_b_lt_rN))).2.1
      have hF_det : (F_N (p, x)).det ≠ 0 := fun h0 => by
        have hdet := congrArg Matrix.det hF_orth
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul] at hdet
        exact s31b2a1a_eta_det_ne hdet.symm
      set kN := canonDir (fun z' => F_N (p, z')) c w
      have hkN_ne : kN ≠ 0 := fun h0 => by
        have h0' : (F_N (p, x)).mulVec (nullDir c (hitDir w)) = 0 := h0
        have hmul := congrArg (F_N (p, x))⁻¹.mulVec h0'
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF_det),
          Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
        exact s31b2a1a_nullDir_ne_zero c (hitDir w) hmul
      have hkN_null : metricPair (gN (p, x)) kN kN = 0 := by
        rw [← s31b2a1a_nullDir_eta_null c (hitDir w), ← hF_orth]; unfold kN canonDir metricPair
        conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      set kG := fderiv ℂ (fun x' => φ_exp (p, x')) x kN
      exact (hB1_y.2.2.2.2 kG (fun h0 => hkN_ne (hiso.2 x (mem_ball_zero_iff.mpr (lt_trans hx_rb hr_b_lt_ρN)) kN h0))
        (by rw [hiso.1 x (mem_ball_zero_iff.mpr (lt_trans hx_rb hr_b_lt_ρN)) kN kN]; exact hkN_null)).2.2 ab.1 ab.2 hab_ne i hi
    · intro a' b' z' j hj ⟨μ, hμ_ne, hμ_eq⟩
      obtain ⟨lam, hlam_ne, hlam_eq⟩ := hB1_y.2.2.2.1 a' b' z' j hj
      have hξ_eq : ξ0 = fun q => (μ⁻¹ * lam) * nullDir (a', b') z' q := by
        ext q
        have hvec : (fun u => skyKod (Cf p).phi (Cf p).alpha (Cf p).Q y (Pi.single u 1) a' b' z' j) =
            μ • (fun u => metricPair (G (p, y)) (fderiv ℂ (fun x' => φ_exp (p, x')) x (canonDir (fun z'' => F_N (p, z'')) c w))
              (Pi.single u 1)) := by ext u; simp only [Pi.smul_apply, smul_eq_mul]; exact hμ_eq (Pi.single u 1)
        have hlq := hlam_eq q
        rw [hvec, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc] at hlq
        have hmul := congrArg (μ⁻¹ * ·) hlq
        simp only [← mul_assoc, inv_mul_cancel₀ hμ_ne, one_mul] at hmul
        exact hmul
      have hzn := s31b2a1a_zOf_nullDir (mul_ne_zero (inv_ne_zero hμ_ne) hlam_ne) (a', b') z'
      have hsame_H : AtlasSame (Cf p).O (Cf p).phi (H p c w) ((Cf p).Q y a' b' (s31b2a1a_zOf ξ0 (a', b'))) :=
        hHc.2.2 a' b' (show ξ0 (p1Hat a', p1Hat b') ≠ 0 by rw [hξ_eq]; exact hzn.1)
      rwa [hξ_eq, hzn.2] at hsame_H
  · intro ab1 ab2 z
    let i₀ : ι := ((Cf p).Q 0 ab1 ab2 z).1
    have hi₀ : AtlasInChart (Cf p).O ((Cf p).Q 0 ab1 ab2 z) i₀ :=
      (hSky0.1 ab1 ab2 z ab1 ab2 z ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩).1
    obtain ⟨cs, hcs_ne, v, hv_null, hv_pair⟩ := hNP0 ab1 ab2 z i₀ hi₀
    obtain ⟨lam, hlam_ne, hlam_eq⟩ := hB1_0.2.2.2.1 ab1 ab2 z i₀ hi₀
    have hv_ne : v ≠ 0 := fun hv0 => by
      have h0 := hlam_eq (p1Hat ab1, p1Hat ab2)
      have hsk0 : ∀ u, skyKod (Cf p).phi (Cf p).alpha (Cf p).Q 0 (Pi.single u 1) ab1 ab2 z i₀ = 0 := fun u => by
        have hp := hv_pair (Pi.single u 1); rw [hv0] at hp; simp [metricPair] at hp
        exact hp.resolve_left hcs_ne
      simp only [Cf] at hsk0
      simp [hsk0, Matrix.vecMul, dotProduct, nullDir, p1Spinor] at h0; exact hlam_ne h0.symm
    have hη_null : v (0, 0) * v (1, 1) = v (1, 0) * v (0, 1) := by
      change metricPair (G (p, 0)) v v = 0 at hv_null
      rw [hG0] at hv_null
      simp [metricPair, FixedTangent.metric, FixedTangent.epsilonLower, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two, Fintype.sum_prod_type] at hv_null
      linear_combination (1 / 2 : ℂ) * hv_null
    obtain ⟨qmax, _, hqmax⟩ := Finset.exists_max_image Finset.univ (fun q : Index => ‖v q‖) Finset.univ_nonempty
    let c : Bool × Bool := (decide (qmax.1 = 1), decide (qmax.2 = 1))
    have hc_hat : (p1Hat c.1, p1Hat c.2) = qmax := by
      rcases qmax with ⟨q1, q2⟩; fin_cases q1 <;> fin_cases q2 <;> rfl
    have hvmax_ne : v qmax ≠ 0 := fun h0 => hv_ne <| by
      ext q; have hle := hqmax q (Finset.mem_univ q); rw [h0, norm_zero] at hle; exact norm_le_zero_iff.mp hle
    let w : Fin 5 → ℂ := ![0, 0, 0, v (p1Other c.1, p1Hat c.2) / v qmax, v (p1Hat c.1, p1Other c.2) / v qmax]
    have hhb0 : hitBase c w = 0 := by
      ext ⟨a, b⟩; rcases c with ⟨c1, c2⟩
      cases c1 <;> cases c2 <;> fin_cases a <;> fin_cases b <;> simp [hitBase, w, p1Hat, p1Other]
    have hw3 : ‖w 3‖ ≤ 1 := by
      change ‖v (p1Other c.1, p1Hat c.2) / v qmax‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.mpr hvmax_ne)]; exact hqmax _ (Finset.mem_univ _)
    have hw4 : ‖w 4‖ ≤ 1 := by
      change ‖v (p1Hat c.1, p1Other c.2) / v qmax‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.mpr hvmax_ne)]; exact hqmax _ (Finset.mem_univ _)
    have hwV : w ∈ V74 r_b c := ⟨by rw [hhb0, norm_zero]; exact hr_b_pos, by linarith, by linarith⟩
    have hnd_v : nullDir c (hitDir w) = (v qmax)⁻¹ • v := by
      ext q
      have h1 := s31b2a1a_rank1_nullDir hη_null c (by rwa [hc_hat]) q
      rw [hc_hat, show s31b2a1a_zOf v c = hitDir w from by simp [s31b2a1a_zOf, hitDir, w, hc_hat]] at h1
      simp only [Pi.smul_apply, smul_eq_mul]; rw [h1, ← mul_assoc, inv_mul_cancel₀ hvmax_ne, one_mul]
    have hξ_eq : s31b2a1a_xi G F_N φ_exp R d p c w = fun q => ((v qmax)⁻¹ * cs * lam) * nullDir (ab1, ab2) z q := by
      rw [hξ_at0 c w hhb0, hnd_v]; ext q
      have hmp : (fun u => metricPair (G (p, 0)) ((v qmax)⁻¹ • v) (Pi.single u (1 : ℂ))) =
          ((v qmax)⁻¹ * cs) • (fun u => skyKod (Cf p).phi (Cf p).alpha (Cf p).Q 0 (Pi.single u (1 : ℂ)) ab1 ab2 z i₀) := by
        ext u; simp only [Pi.smul_apply, smul_eq_mul, metricPair, dotProduct, mul_assoc]
        rw [← Finset.mul_sum]; change (v qmax)⁻¹ * metricPair (G (p, 0)) v (Pi.single u 1) = _
        have hp1 := hv_pair (Pi.single u 1); change metricPair (G (p, 0)) v (Pi.single u 1) = _ at hp1
        rw [hp1]
      have hlq : ((fun u => skyKod (Cf p).phi (Cf p).alpha (Cf p).Q 0 (Pi.single u 1) ab1 ab2 z i₀) ᵥ* (R (p, 0))⁻¹) q /
          d (p, 0) q = lam * nullDir (ab1, ab2) z q := hlam_eq q
      rw [hmp, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, hlq]; ring
    have hzn := s31b2a1a_zOf_nullDir (mul_ne_zero (mul_ne_zero (inv_ne_zero hvmax_ne) hcs_ne) hlam_ne) (ab1, ab2) z
    have hsame := (hH_corner p hp c w hwV.1).2.2 ab1 ab2 (by rw [hξ_eq]; exact hzn.1)
    rw [hhb0, hPt_p.2.2.1, hξ_eq, hzn.2] at hsame
    exact ⟨c, w, hwV, hhb0, hw3, hw4, hsame⟩
  · intro c d_ch w w' hw hw' hhb hhb' hsame
    have h1 := hH_corner p hp c w hw.1; have h2 := hH_corner p hp d_ch w' hw'.1
    set ξ1 := s31b2a1a_xi G F_N φ_exp R d p c w; set ξ2 := s31b2a1a_xi G F_N φ_exp R d p d_ch w'
    set ab1 := s31b2a1a_abOf ξ1; set ab2 := s31b2a1a_abOf ξ2
    have hsameQ : AtlasSame (Cf p).O (Cf p).phi ((Cf p).Q 0 ab1.1 ab1.2 (s31b2a1a_zOf ξ1 ab1))
        ((Cf p).Q 0 ab2.1 ab2.2 (s31b2a1a_zOf ξ2 ab2)) := by
      simpa only [H, s31b2a1a_H, hhb, hhb', hPt_p.2.2.1] using hsame
    obtain ⟨t, _, ht_eq⟩ := s31b2a1a_p1p1Same_nullDir (hSky0.2.1.1 _ _ _ _ _ _ hsameQ)
    let s : ℂ := ξ1 (p1Hat ab1.1, p1Hat ab1.2) * t * (ξ2 (p1Hat ab2.1, p1Hat ab2.2))⁻¹
    have hξ_prop : ∀ q : Index, ξ1 q = s * ξ2 q := fun q => by
      have h1q := s31b2a1a_rank1_nullDir h1.2.1 ab1 (s31b2a1a_abOf_ne h1.1) q
      have h2q := s31b2a1a_rank1_nullDir h2.2.1 ab2 (s31b2a1a_abOf_ne h2.1) q
      change ξ1 q = _ at h1q; change ξ2 q = _ at h2q
      rw [h1q, h2q, ht_eq q]
      have hne2 : ξ2 (p1Hat ab2.1, p1Hat ab2.2) ≠ 0 := s31b2a1a_abOf_ne h2.1
      dsimp [s]; field_simp [hne2]; ring
    have hnd_prop : nullDir c (hitDir w) = s • nullDir d_ch (hitDir w') := by
      have hvm : (fun u => metricPair (G (p, 0)) (nullDir c (hitDir w)) (Pi.single u (1 : ℂ))) ᵥ* (R (p, 0))⁻¹ =
          (fun u => metricPair (G (p, 0)) (s • nullDir d_ch (hitDir w')) (Pi.single u (1 : ℂ))) ᵥ* (R (p, 0))⁻¹ := by
        ext q
        have hq : s31b2a1a_xi G F_N φ_exp R d p c w q = s * s31b2a1a_xi G F_N φ_exp R d p d_ch w' q := hξ_prop q
        rw [hξ_at0 c w hhb, hξ_at0 d_ch w' hhb'] at hq
        have hdne : d (p, 0) q ≠ 0 := hB1_0.2.1 q
        have hdiv : ((fun u => metricPair (G (p, 0)) (nullDir c (hitDir w)) (Pi.single u 1)) ᵥ* (R (p, 0))⁻¹) q =
            s * ((fun u => metricPair (G (p, 0)) (nullDir d_ch (hitDir w')) (Pi.single u 1)) ᵥ* (R (p, 0))⁻¹) q := by
          have hmul := congrArg (· * d (p, 0) q) hq
          rw [div_mul_cancel₀ _ hdne, mul_assoc, div_mul_cancel₀ _ hdne] at hmul; exact hmul
        have hsm : (fun u => metricPair (G (p, 0)) (s • nullDir d_ch (hitDir w')) (Pi.single u 1)) =
            s • (fun u => metricPair (G (p, 0)) (nullDir d_ch (hitDir w')) (Pi.single u 1)) := by
          ext u; simp [metricPair, dotProduct, Finset.mul_sum, mul_assoc]
        rw [hsm, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]; exact hdiv
      have hmp_eq := congrArg (· ᵥ* R (p, 0)) hvm
      have hRdet : (R (p, 0)).det ≠ 0 := hB1_0.1
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hRdet), Matrix.vecMul_one, Matrix.vecMul_one] at hmp_eq
      have hgv : (G (p, 0)).mulVec (nullDir c (hitDir w)) = (G (p, 0)).mulVec (s • nullDir d_ch (hitDir w')) := by
        ext u; have hu := congrFun hmp_eq u
        have hsimp : ∀ v : Point, metricPair (G (p, 0)) v (Pi.single u (1 : ℂ)) = (G (p, 0)).mulVec v u := fun v => by
          simp [metricPair, dotProduct, Matrix.mulVec, Pi.single_apply]
          congr 1; ext a; rw [hGsym0.2 a u, mul_comm]
        rw [hsimp (nullDir c (hitDir w)), hsimp (s • nullDir d_ch (hitDir w'))] at hu
        exact hu
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hGsym0.1),
        Matrix.one_mulVec] using congrArg (G (p, 0))⁻¹.mulVec hgv
    have hk_lt5 : ‖canonDir (fun x => F_N (p, x)) c w‖ < 5 :=
      hPt_p.2.2.2.2.2.2.2.2.2.2.2.2.1 c (hitBase c w) (hitDir w)
        (by rw [hhb, norm_zero]; linarith) (by dsimp [hitDir]; linarith [hw.2.1]) (by dsimp [hitDir]; linarith [hw.2.2])
    refine ⟨s, by rw [norm_zero]; linarith, ?_, ?_⟩
    · rw [hhb, hhb']
      exact (hPt_p.2.2.2.2.2.2.2.2.2.2.2.1.2 0 (canonDir (fun x => F_N (p, x)) c w) (by rw [norm_zero]; linarith) hk_lt5).1
    · rw [hhb, (hPt_p.2.2.2.2.2.2.2.2.2.2.2.1.2 0 (canonDir (fun x => F_N (p, x)) c w)
        (by rw [norm_zero]; linarith) hk_lt5).2.1]
      simp only [canonDir, hhb, hhb', hF0, Matrix.one_mulVec]; exact hnd_prop

/-! ### 6. Main Theorem Assembly -/

theorem S_h_4c2d_lorentz_hit_sky_polar_v1_v1
    (hB1 : T_h_4c2d_lorentz_hit_symmetry_and_readout_v1)
    (hA0a : T_h_4c2d_lorentz_canon_kodaira_v1)
    (hA0b : T_h_4c2d_lorentz_hit_joint_holo_v1)
    (hPol : T_h_1_relative_sky_polarization_application_v1) :
    T_h_4c2d_lorentz_hit_sky_polar_v1 := by
  intro k ι _ B Ω_cov P_open L O r_G ρ_N r_N Tm_N G gN F_N φ_exp γ_N
    Cf V74 _ hΩ_open hΩ_sub_B hRelSky hIndOp hrG_pos hρN_pos hrN_pos hTm_ge hrN_lt
    hΩrG_sub hG_an hG_sym hgN_an hF_an hφ_an hφ_maps hPt p₀ hp₀
  obtain ⟨P', corner, ref, T, δ_b, r_y, r_b, hδ_b_pos, hball_sub, hr_y_pos, hr_y_le,
    hr_b_pos, hr_b_lt, hTm_gt, hUs_P', hφ_ry, hCorner, hRef, hT_an, hT_lift, hT_eq_tau,
    hR_an, hd_an, hGood⟩ :=
    s31b2a1a_global_polar hB1 hPol hΩ_open hRelSky hIndOp hrG_pos hρN_pos hrN_pos hTm_ge
      hΩrG_sub hG_an hG_sym hφ_an hPt hp₀
  let R := h1SkyKodCornersV1 (fun s : H1PassivePointV1 k => Cf s.1) Prod.snd corner
  let d := fun s : H1PassivePointV1 k =>
    h1SkyKodReferenceV1 (fun s' : H1PassivePointV1 k => Cf s'.1) Prod.snd ref s ᵥ* (R s)⁻¹
  let H := s31b2a1a_H Cf G F_N φ_exp R d
  let τH := s31b2a1a_tauH T G F_N φ_exp R d
  obtain ⟨hPart1, hPart2⟩ :=
    s31b2a1a_H_tauH_holo hB1 hA0a hA0b hΩ_sub_B hRelSky hρN_pos hrN_lt hΩrG_sub hG_an hG_sym
      hgN_an hF_an hφ_an hφ_maps (fun p hp => ⟨(hPt p hp).2.2.2.2.1, (hPt p hp).2.2.2.2.2⟩)
      hball_sub hr_y_le hr_b_pos hr_b_lt hUs_P' hφ_ry hT_an hT_lift hR_an hd_an hGood
  have hCorner_p : ∀ p ∈ Metric.ball p₀ (2 * δ_b), ∀ (c : Bool × Bool) (w : Fin 5 → ℂ), ‖hitBase c w‖ < r_b →
      s31b2a1a_xi G F_N φ_exp R d p c w ≠ 0 ∧
      s31b2a1a_xi G F_N φ_exp R d p c w (0, 0) * s31b2a1a_xi G F_N φ_exp R d p c w (1, 1) =
        s31b2a1a_xi G F_N φ_exp R d p c w (1, 0) * s31b2a1a_xi G F_N φ_exp R d p c w (0, 1) ∧
      ∀ a b : Bool, s31b2a1a_xi G F_N φ_exp R d p c w (p1Hat a, p1Hat b) ≠ 0 →
        AtlasSame (Cf p).O (Cf p).phi (H p c w)
          ((Cf p).Q (φ_exp (p, hitBase c w)) a b (s31b2a1a_zOf (s31b2a1a_xi G F_N φ_exp R d p c w) (a, b))) :=
    fun p hp c w hhb => let h := hPart1 p hp c w hhb; ⟨h.1, h.2.1, fun a b hab => (h.2.2 a b hab).1⟩
  have hNC := fun (p : H1PassiveParameterV1 k) (hp : p ∈ Metric.ball p₀ (2 * δ_b)) =>
    s31b2a1a_near_origin_and_central hB1 hA0a hRelSky hIndOp hrG_pos hρN_pos
      hrN_lt hΩrG_sub hG_an hG_sym hgN_an hφ_an hφ_maps hPt hball_sub hr_y_pos hr_b_pos hr_b_lt hTm_gt
      hUs_P' hCorner hRef hT_eq_tau hCorner_p hp
  exact ⟨δ_b, r_b, H, τH,
    hδ_b_pos, hball_sub, hr_b_pos, hr_b_lt, hTm_gt,
    fun p hp c w hhb => ⟨(hPart2 p hp c w hhb).1, (hPart2 p hp c w hhb).2.1⟩,
    fun p hp c w hhb => (hPart2 p hp c w hhb).2.2,
    fun p hp => (hNC p hp).1,
    fun p hp => (hNC p hp).2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
