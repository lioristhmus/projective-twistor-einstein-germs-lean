module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_linear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_tractor_canonical_algebra
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_null_readout

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_4_2_tractor_const_data_v1.idx :
    ∀ p : Index, trIdx p ≠ 0 ∧ trIdx p ≠ 5 ∧ trUnIdx (trIdx p) = p := by
  decide

theorem S_4_2_tractor_const_data_v1.unidx :
    ∀ l : Fin 6, l ≠ 0 → l ≠ 5 → trIdx (trUnIdx l) = l := by
  decide

theorem S_4_2_tractor_const_data_v1.comp (σ ρ : ℂ) (μ : Point) :
    trVec σ μ ρ 0 = σ ∧ trVec σ μ ρ 5 = ρ ∧ trMu (trVec σ μ ρ) = μ := by
  refine ⟨by simp [trVec], by simp [trVec], ?_⟩
  funext p
  obtain ⟨h0, h5, hu⟩ := S_4_2_tractor_const_data_v1.idx p
  simp [trMu, trVec, h0, h5, hu]

theorem S_4_2_tractor_const_data_v1.recon (u : Fin 6 → ℂ) : trVec (u 0) (trMu u) (u 5) = u := by
  funext l
  by_cases h0 : l = 0
  · subst h0
    simp [trVec]
  · by_cases h5 : l = 5
    · subst h5
      simp [trVec]
    · simp [trVec, trMu, h0, h5, S_4_2_tractor_const_data_v1.unidx l h0 h5]

theorem S_4_2_tractor_const_data_v1.form_symm (m : Matrix Index Index ℂ) (hm : m.transpose = m)
    (u u' : Fin 6 → ℂ) : trFormAt m u u' = trFormAt m u' u := by
  have hp : metricPair m (trMu u) (trMu u') = metricPair m (trMu u') (trMu u) := by
    unfold metricPair
    rw [Matrix.dotProduct_mulVec, ← hm, Matrix.vecMul_transpose, hm, dotProduct_comm]
  unfold trFormAt
  rw [hp]
  ring

theorem S_4_2_tractor_const_data_v1.inj (hL : T_4_2_tractor_linear) (m : Matrix Index Index ℂ)
    (hm : m.det ≠ 0) (v : Fin 6 → ℂ) (hv : (trFormMatAt m).mulVec v = 0) : v = 0 := by
  obtain ⟨-, hB, -⟩ := hL
  have hz : ∀ u : Fin 6 → ℂ, trFormAt m u v = 0 := by
    intro u
    rw [← hB, bundleForm, hv, dotProduct_zero]
  have hc := S_4_2_tractor_const_data_v1.comp
  have h5 : v 5 = 0 := by
    have h := hz (trVec 1 0 0)
    simp only [trFormAt, (hc 1 0 0).1, (hc 1 0 0).2.1, (hc 1 0 0).2.2, metricPair,
      zero_dotProduct] at h
    linear_combination h
  have h0 : v 0 = 0 := by
    have h := hz (trVec 0 0 1)
    simp only [trFormAt, (hc 0 1 0).1, (hc 0 1 0).2.1, (hc 0 1 0).2.2, metricPair,
      zero_dotProduct] at h
    linear_combination h
  have hmu : m.mulVec (trMu v) = 0 := by
    funext p
    have h := hz (trVec 0 (Pi.single p 1) 0)
    simp only [trFormAt, (hc 0 0 (Pi.single p 1)).1, (hc 0 0 (Pi.single p 1)).2.1,
      (hc 0 0 (Pi.single p 1)).2.2, metricPair, single_dotProduct, zero_mul, zero_add,
      one_mul] at h
    simpa using h
  have hunit : IsUnit m := (Matrix.isUnit_iff_isUnit_det (A := m)).mpr (isUnit_iff_ne_zero.mpr hm)
  have hinj := (Matrix.mulVec_injective_iff_isUnit (A := m)).mpr hunit
  have hmu0 : trMu v = 0 := hinj (by rw [hmu, Matrix.mulVec_zero])
  rw [← S_4_2_tractor_const_data_v1.recon v, h0, h5, hmu0]
  funext l
  simp [trVec]

theorem S_4_2_tractor_const_data_v1 (hL : T_4_2_tractor_linear)
    (hA : T_4_tractor_canonical_algebra) (hN : T_4_2_null_readout) :
    T_4_2_tractor_const_data := by
  unfold T_4_2_tractor_const_data
  refine ⟨S_4_2_tractor_const_data_v1.comp, S_4_2_tractor_const_data_v1.recon, ?_, ?_, ?_, ?_⟩
  · intro F σ ρ μ
    obtain ⟨h0, h5, hμ⟩ := S_4_2_tractor_const_data_v1.comp σ ρ μ
    simp only [trFrame, h0, h5, hμ]
  · intro m hm
    refine Matrix.ext fun l l' => ?_
    simp only [Matrix.transpose_apply, trFormMatAt, Matrix.of_apply]
    exact S_4_2_tractor_const_data_v1.form_symm m hm _ _
  · intro m hm
    have hunit : IsUnit (trFormMatAt m) := by
      rw [← Matrix.mulVec_injective_iff_isUnit]
      intro v w hvw
      have h := S_4_2_tractor_const_data_v1.inj hL m hm (v - w)
        (by rw [Matrix.mulVec_sub, hvw, sub_self])
      exact sub_eq_zero.mp h
    exact ((Matrix.isUnit_iff_isUnit_det (A := trFormMatAt m)).mp hunit).ne_zero
  · intro Λ c z
    have hA' := hA
    unfold T_4_tractor_canonical_algebra at hA'
    obtain ⟨-, -, -, hII, hXX, hIX, -, hIT, hXT, hTT⟩ :=
      hA' Λ (fun _ => 1) 0 0 0 (nullDir c z) (nullDir c z)
    have hnull := hN.1 c z
    refine ⟨hII, hXX, hXT, ?_, hIX, hIT, ?_⟩
    · change trForm (trVec 0 (nullDir c z) 0) (trVec 0 (nullDir c z) 0) = 0
      rw [hTT, hnull]
    · intro h
      have h1 := congrArg (fun u : Fin 6 → ℂ => trMu u (p1Hat c.1, p1Hat c.2)) h
      simp only [trTheta, (S_4_2_tractor_const_data_v1.comp 0 0 (nullDir c z)).2.2] at h1
      simp [nullDir, p1Spinor, trMu] at h1

end ProjectiveTwistorEinsteinGerms.Cards
