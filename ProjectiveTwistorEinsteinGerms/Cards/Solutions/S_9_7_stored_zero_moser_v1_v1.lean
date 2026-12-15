module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_stored_zero_moser_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_cartan_zero_flat_metric_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_cartan_zero_flat_flow_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Set Filter
open scoped Topology Matrix BigOperators

private theorem cartanMoserZero_isOpen_k5Tube (δ R : ℝ) : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

private theorem cartanMoserZero_k5Tube_mono {δ₁ δ₂ R₁ R₂ : ℝ} (hδ : δ₁ ≤ δ₂) (hR : R₁ ≤ R₂) :
    k5Tube δ₁ R₁ ⊆ k5Tube δ₂ R₂ := fun _ hz =>
  ⟨hz.1.trans_le hδ, hz.2.1.trans_le hδ, hz.2.2.1.trans_le hδ,
    hz.2.2.2.1.trans_le hR, hz.2.2.2.2.trans_le hR⟩

private theorem cartanMoserZero_fderiv_k5AlphaCLM (x v w : P9Pt) :
    fderiv ℂ k5AlphaCLM x v w = v 2 * w 1 + v 3 * w 4 := by
  let p0 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0
  let p1 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1
  let p2 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2
  let p3 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 3
  let p4 : P9Pt →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4
  have h0 : HasFDerivAt (fun _ : P9Pt => p0) (0 : P9Pt →L[ℂ] (P9Pt →L[ℂ] ℂ)) x :=
    hasFDerivAt_const p0 x
  have h1 : HasFDerivAt (fun z : P9Pt => z 2 • p1) (p2.smulRight p1) x :=
    p2.hasFDerivAt.smul_const p1
  have h2 : HasFDerivAt (fun z : P9Pt => z 3 • p4) (p3.smulRight p4) x :=
    p3.hasFDerivAt.smul_const p4
  have hsum : HasFDerivAt k5AlphaCLM ((0 + p2.smulRight p1) + p3.smulRight p4) x :=
    (h0.add h1).add h2
  rw [hsum.fderiv]
  change (0 : ℂ) + v 2 * w 1 + v 3 * w 4 = v 2 * w 1 + v 3 * w 4
  rw [zero_add]

private theorem cartanMoserZero_k5Alpha_nondeg (x v : P9Pt)
    (hv0 : k5AlphaCLM x v = 0)
    (hv : ∀ w : P9Pt, k5AlphaCLM x w = 0 → formDeriv k5AlphaCLM x v w = 0) :
    v = 0 := by
  have hform : ∀ w : P9Pt, formDeriv k5AlphaCLM x v w =
      (v 2 * w 1 + v 3 * w 4) - (w 2 * v 1 + w 3 * v 4) := fun w => by
    unfold formDeriv; rw [cartanMoserZero_fderiv_k5AlphaCLM, cartanMoserZero_fderiv_k5AlphaCLM]
  have hα : ∀ w : P9Pt, k5AlphaCLM x w = w 0 + x 2 * w 1 + x 3 * w 4 := fun w => by
    simp [k5AlphaCLM]
  have hv2 : v 2 = 0 := by
    have h := hv ![-x 2, 1, 0, 0, 0] (by rw [hα]; simp)
    rw [hform] at h; simpa using h
  have hv1 : v 1 = 0 := by
    have h := hv ![0, 0, 1, 0, 0] (by rw [hα]; simp)
    rw [hform] at h; simpa using h
  have hv4 : v 4 = 0 := by
    have h := hv ![0, 0, 0, 1, 0] (by rw [hα]; simp)
    rw [hform] at h; simpa using h
  have hv3 : v 3 = 0 := by
    have h := hv ![-x 3, 0, 0, 0, 1] (by rw [hα]; simp)
    rw [hform] at h; simpa using h
  have hv0' : v 0 = 0 := by
    rw [hα] at hv0; rw [hv1, hv4, mul_zero, mul_zero, add_zero, add_zero] at hv0; exact hv0
  funext q; fin_cases q <;> assumption

private theorem cartanMoserZero_hitBase_flatToPhys_norm_lt {δ R : ℝ} (hδ : 0 < δ) (hR : R ≤ 2)
    (c : Bool × Bool) {w : P9Pt} (hw : w ∈ k5Tube δ R) :
    ‖hitBase c (generationFlatToPhysical w)‖ < 3 * δ := by
  refine (pi_norm_lt_iff (by linarith)).mpr fun u => ?_
  unfold hitBase generationFlatToPhysical
  split_ifs
  · rw [norm_zero]; linarith
  · simp only [Matrix.cons_val_zero, norm_neg]; linarith [hw.2.2.1]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [hw.2.1]
  · simp only [Matrix.cons_val_two]
    calc ‖w 0 + w 4 * w 3‖ ≤ ‖w 0‖ + ‖w 4 * w 3‖ := norm_add_le _ _
      _ = ‖w 0‖ + ‖w 4‖ * ‖w 3‖ := by rw [norm_mul]
      _ < δ + 2 * δ := by
          have h1 : ‖w 4‖ * ‖w 3‖ ≤ 2 * ‖w 3‖ :=
            mul_le_mul_of_nonneg_right (hw.2.2.2.2.le.trans hR) (norm_nonneg _)
          linarith [hw.1, hw.2.2.1]
      _ = 3 * δ := by ring


/-- A prescribed Moser chart equals its marked reference throughout an
open set on which the pulled-back physical form is already Darboux. -/
private theorem cartanMoserZero_const {P : GenerationPresentation}
    {D : GenerationDomains} {Y : StoredRayTuple ℂ}
    {α : K5Chart → P9Pt → (P9Pt →L[ℂ] ℂ)}
    (hM : IsPrescribedMoser P α D Y) (i : K5Chart) (V : Set P9Pt)
    (hVo : IsOpen V) (hVS : V ⊆ D.chart i)
    (hPF_V : ∀ w ∈ V,
      (generationHilbertFrameSign i • α i (P.toPhysical i w)).comp
        (fderiv ℂ (P.toPhysical i) w) = k5AlphaCLM w) :
    ∀ z ∈ V, storedMoser Y i false z = P.toPhysical i z ∧
      storedMoser Y i true (P.toPhysical i z) = z := by
  obtain ⟨flow, field, hflow⟩ := hM
  intro z hz
  let physicalForm : P9Pt → P9Pt →L[ℂ] ℂ := fun w =>
    (generationHilbertFrameSign i • α i (P.toPhysical i w)).comp (fderiv ℂ (P.toPhysical i) w)
  have hPhysicalForm : ∀ w ∈ V, physicalForm w = k5AlphaCLM w := hPF_V
  obtain ⟨hfl0, hfl1, hInv, _, _, _, hflIcc⟩ := hflow i z (hVS hz)
  have hγ1 : flow i 1 z = z := by
    let γ : ℝ → P9Pt := fun s => flow i s z
    have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := fun t ht =>
      (hflIcc t ht).2.1.continuousAt.continuousWithinAt
    let S : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' {z}
    have hS_cl : IsClosed S :=
      hγ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, hfl0⟩
    have hS_ne : S.Nonempty := ⟨0, h0S⟩
    have hS_bdd : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
    let t₀ : ℝ := sSup S
    have ht₀S : t₀ ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
    have hγt₀ : γ t₀ = z := ht₀S.2
    have hmem_nhds : γ ⁻¹' V ∈ 𝓝[Icc (0 : ℝ) 1] t₀ :=
      hγ_cont t₀ ht₀S.1 (hVo.mem_nhds (by rw [hγt₀]; exact hz))
    obtain ⟨ε₀, hε₀, hε₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp hmem_nhds
    let K : Set ℝ := Icc (0 : ℝ) 1 ∩ ball t₀ ε₀
    have hK_conv : Convex ℝ K := (convex_Icc (0 : ℝ) 1).inter (convex_ball t₀ ε₀)
    have ht₀K : t₀ ∈ K := ⟨ht₀S.1, mem_ball_self hε₀⟩
    have hK_deriv0 : ∀ s ∈ K, HasDerivWithinAt γ 0 K s := by
      intro s hs
      have huV : γ s ∈ V := hε₀_sub ⟨hs.2, hs.1⟩
      have hspec := hflIcc s hs.1
      let form : P9Pt → P9Pt →L[ℂ] ℂ := fun w => k5AlphaCLM w + (s : ℂ) • (physicalForm w - k5AlphaCLM w)
      have hform_ev : form =ᶠ[𝓝 (γ s)] k5AlphaCLM :=
        Filter.eventually_of_mem (hVo.mem_nhds huV) fun w hw => by
          show k5AlphaCLM w + (s : ℂ) • (physicalForm w - k5AlphaCLM w) = k5AlphaCLM w
          rw [hPhysicalForm w hw, sub_self, smul_zero, add_zero]
      have hform_at : form (γ s) = k5AlphaCLM (γ s) := hform_ev.self_of_nhds
      have hfd_eq : fderiv ℂ form (γ s) = fderiv ℂ k5AlphaCLM (γ s) := hform_ev.fderiv_eq
      have hfield0 : field i s (γ s) = 0 := by
        refine cartanMoserZero_k5Alpha_nondeg (γ s) (field i s (γ s)) ?_ ?_
        · rw [← hform_at]; exact hspec.2.2.1
        · intro v hv
          have hv' : form (γ s) v = 0 := by rw [hform_at]; exact hv
          have h1 := hspec.2.2.2 v hv'
          have h2 : formDeriv form (γ s) (field i s (γ s)) v =
              formDeriv k5AlphaCLM (γ s) (field i s (γ s)) v := by
            unfold formDeriv; rw [hfd_eq]
          rw [h2] at h1
          change formDeriv k5AlphaCLM (γ s) (field i s (γ s)) v =
            -(physicalForm (γ s) - k5AlphaCLM (γ s)) v at h1
          rw [hPhysicalForm (γ s) huV, sub_self] at h1
          exact h1.trans (by simp)
      have hd : HasDerivAt γ 0 s := by rw [← hfield0]; exact hspec.2.1
      exact hd.hasDerivWithinAt
    have hK_const : ∀ s ∈ K, γ s = z := by
      intro s hs
      have hm := hK_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hK_deriv0
        (fun _ _ => norm_zero.le) ht₀K hs
      rw [zero_mul] at hm
      have h0 : γ s - γ t₀ = 0 := norm_le_zero_iff.mp hm
      exact (sub_eq_zero.mp h0).trans hγt₀
    have ht₀1 : t₀ = 1 := by
      by_contra hne
      have hlt : t₀ < 1 := lt_of_le_of_ne ht₀S.1.2 hne
      let t₁ : ℝ := min 1 (t₀ + ε₀ / 2)
      have ht₁K : t₁ ∈ K := by
        refine ⟨⟨le_min zero_le_one (by linarith [ht₀S.1.1]), min_le_left _ _⟩, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [min_le_right 1 (t₀ + ε₀ / 2), lt_min hlt (show t₀ < t₀ + ε₀ / 2 by linarith)]
      have ht₁S : t₁ ∈ S := ⟨ht₁K.1, hK_const t₁ ht₁K⟩
      have hle : t₁ ≤ t₀ := le_csSup hS_bdd ht₁S
      have hgt : t₀ < t₁ := lt_min hlt (by linarith)
      linarith
    have h1S : (1 : ℝ) ∈ S := by rw [← ht₀1]; exact ht₀S
    exact h1S.2
  rw [hγ1] at hfl1
  exact ⟨hfl1.symm, hfl1.symm ▸ hInv⟩

theorem S_9_7_stored_zero_moser_v1_v1
    (hMetric : T_9_7_cartan_zero_flat_metric_v1) (hFlow : T_9_7_cartan_zero_flat_flow_v1) :
    T_9_7_stored_zero_moser_v1 := by
  intro k P a W B hP hW hB p hp
  have hPa := hB.1.2.2 hp
  have hCartan := hW.2.2.2.2.2 p hPa 0 (mem_closedBall_self (zero_lt_one.trans hW.1).le)
  have hPhysical := hCartan.2.2.2.1
  have hFrame := (hFlow P a W hW p hPa).1
  have hM := (hB.2.2.2.2.2.2.2.2 p hp 0 (mem_closedBall_self (zero_lt_one.trans hB.2.2.1).le)).2.1
  rw [hCartan.2.2.2.2.2.2.1] at hM
  have hToP := hP.2.2.2.2.1
  obtain ⟨δ_P, R_P, hδP, hRP, hPres⟩ := hP.2.2.2.2.2.2
  obtain ⟨δ_B, hδB, hChart⟩ := hB.2.1.2.2.2.2.1
  let δ := min (min δ_B δ_P) (W.chartRadius / 4)
  let R := min (min B.D.directionRadius R_P) (3 / 2)
  have hδ : 0 < δ := lt_min (lt_min hδB hδP) (by linarith [hPhysical.1])
  have hR : 1 < R := lt_min (lt_min hB.2.1.2.1 hRP) (by norm_num)
  have hRP' : k5Tube δ R ⊆ k5Tube δ_P R_P := cartanMoserZero_k5Tube_mono
    ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_left _ _).trans (min_le_right _ _))
  have hR2 : R ≤ 2 := (min_le_right _ _).trans (by norm_num)
  refine ⟨δ, R, hδ, hR, ?_⟩
  intro i
  have hVS : k5Tube δ R ⊆ B.D.chart i :=
    (cartanMoserZero_k5Tube_mono ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_left _ _))).trans (hChart i)
  have hBases (z : P9Pt) (hz : z ∈ k5Tube δ R) :
      ‖hitBase (P.physicalChart i) (generationFlatToPhysical z)‖ < W.chartRadius := by
    have hGe := cartanMoserZero_hitBase_flatToPhys_norm_lt hδ hR2 (P.physicalChart i) hz
    linarith [min_le_right (min δ_B δ_P) (W.chartRadius / 4), hPhysical.1]
  have hForm (z : P9Pt) (hz : z ∈ k5Tube δ R) :
      (generationHilbertFrameSign i •
        hilbertForm (W.metric p 0) (W.frame p 0) P.physicalChart i (P.toPhysical i z)).comp
        (fderiv ℂ (P.toPhysical i) z) = k5AlphaCLM z := by
    have hb := mem_ball_zero_iff.mpr (hBases z hz)
    have hMetricAt := (hMetric P a W hW p hPa _ (ball_subset_ball hPhysical.2.2.1.le hb)).1
    have hFrameAt := hFrame _ hb
    have hα : hilbertForm (W.metric p 0) (W.frame p 0) P.physicalChart i (P.toPhysical i z) =
        hilbertForm (fun _ => FixedTangent.metric) (fun _ => 1) P.physicalChart i (P.toPhysical i z) := by
      rw [hToP]
      unfold hilbertForm hilbertCovec canonDir
      simp only [hMetricAt, hFrameAt]
    rw [hα]
    exact ((hPres i).2 z (hRP' hz)).2.2
  have hIdent := cartanMoserZero_const hM i (k5Tube δ R) (cartanMoserZero_isOpen_k5Tube δ R) hVS hForm
  refine ⟨hVS, fun z hz => ?_⟩
  have hCanon : generationFlatToPhysical z ∈ canonChart W.chartRadius (P.physicalChart i) := by
    refine ⟨hBases z hz, ?_, ?_⟩
    · change ‖-z 2‖ < 2
      simpa only [norm_neg] using hz.2.2.2.1.trans_le hR2
    · change ‖-z 4‖ < 2
      simpa only [norm_neg] using hz.2.2.2.2.trans_le hR2
  exact ⟨hCanon, by simpa only [hToP] using hIdent z hz⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
