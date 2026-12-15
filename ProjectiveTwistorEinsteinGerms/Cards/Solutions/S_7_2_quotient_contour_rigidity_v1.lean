module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_quotient_contour_rigidity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_background_einstein
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_record_fixed_mark_invariant
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_curved_alpha_submersion_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_physical_isometry_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_penrose_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_3_ordinary_comparable_equiv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Proof of `T_7_2_quotient_contour_rigidity`

Modular proof of two-quotient rigidity and curved Penrose contour equivalence (`§7.2–§7.3`):
1. Basic atlas, star-shaped complex-line identity theorem, local metric-field equality, and
   Cauchy circle-integral vanishing on `𝒪(-6)` coboundaries;
2. `qcr_bg_metric_and_H_coincide` + `qcr_bg_and_quotient_coincide`: equal positive record +
   vanishing negative record forces `h₁ =ᶠ h₂`, `E₁ =ᶠ E₂`, `H₁ = H₂` on
   `ball 0 (min r₁ r₂) ×ˢ ball 0 2`, common shrunk `IsE2ShortLeafData` `(U₀, O₀)` with
   `Γ₁ = Γ₂`, `φ₁ = φ₂`, `lam₁ = lam₂`, `τ₁ = τ₂`;
3. `qcr_const_bundle_iso`: Liouville + `e1AlphaFieldNorm` kernel proof showing any calibrated
   bundle isomorphism over `f = id` reduces to a constant sign `c` (`c^2 = 1`, `c^6 = 1`);
4. `qcr_forward_F_id` + `qcr_forward_rigidity`: from `OrdinaryComparable`, derives `ψ =ᶠ id`,
   glued `f = id`, constant `E = c`, glued holomorphic `(v_N, v_S)` coboundary, and equality
   of curved contours;
5. `qcr_backward_sky_nbhd` + `qcr_backward_init_atlas` + `qcr_backward_comparable`: from equal
   positive record and curved contour germ, constructs an actual `OrdinaryComparable` in both
   directions via `T_e_1_penrose_inverse` (5a), `T_7_1_ordinary_background_einstein` (4), and
   `qcr_const_bundle_iso`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Basic atlas, identity theorem, locality, and circle-integral helpers -/

private theorem qcr_bool_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> first | rfl | exact (h rfl).elim

private theorem qcr_e1AlphaFree_norm_le (a : Bool) (x : Point) :
    ‖e1AlphaFree a x‖ ≤ ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg x)]
  intro i
  cases a <;> dsimp only [e1AlphaFree, e1AlphaU, e1AlphaV] <;> exact norm_le_pi_norm x _

private theorem qcr_e1AlphaSection_cont (a : Bool) : Continuous (e1AlphaSection a) := by
  have hproj : ∀ k : Fin 3, Continuous (fun w : Fin 3 → ℂ => w k) := fun k => continuous_apply k
  cases a
  · refine (continuous_pi fun ⟨i₁, i₂⟩ => ?_).prodMk (hproj 2)
    fin_cases i₁ <;> fin_cases i₂
    · exact hproj 0
    · exact continuous_const
    · exact hproj 1
    · exact continuous_const
  · refine (continuous_pi fun ⟨i₁, i₂⟩ => ?_).prodMk (hproj 2)
    fin_cases i₁ <;> fin_cases i₂
    · exact continuous_const
    · exact hproj 0
    · exact continuous_const
    · exact hproj 1

private theorem qcr_e1AlphaSection_zero_fst (a : Bool) (ζ : ℂ) :
    (e1AlphaSection a ![0, 0, ζ]).1 = 0 := by
  cases a <;> ext ⟨i₁, i₂⟩ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    simp [e1AlphaSection, e1AlphaMkPoint]

private theorem qcr_e1AlphaSection_norm_le (a : Bool) (z : Fin 3 → ℂ) :
    ‖(e1AlphaSection a z).1‖ ≤ max ‖z 0‖ ‖z 1‖ := by
  rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))]
  intro ⟨i₁, i₂⟩
  cases a <;> fin_cases i₁ <;> fin_cases i₂ <;> simp [e1AlphaSection, e1AlphaMkPoint]

private theorem qcr_e1QuotientBox_open (δ ρ : ℝ) : IsOpen (e1QuotientBox δ ρ) := by
  have heq : e1QuotientBox δ ρ =
      ((fun z : Fin 3 → ℂ => ‖z 0‖) ⁻¹' Set.Iio δ) ∩
      (((fun z : Fin 3 → ℂ => ‖z 1‖) ⁻¹' Set.Iio δ) ∩
        ((fun z : Fin 3 → ℂ => ‖z 2‖) ⁻¹' Set.Iio ρ)) := by
    ext z; simp [e1QuotientBox]
  rw [heq]
  exact (isOpen_Iio.preimage (continuous_apply 0).norm).inter
    ((isOpen_Iio.preimage (continuous_apply 1).norm).inter
      (isOpen_Iio.preimage (continuous_apply 2).norm))

private theorem qcr_e1QuotientBox_central {δ ρ : ℝ} (hδ : 0 < δ) {ζ : ℂ} (hζ : ‖ζ‖ < ρ) :
    ![0, 0, ζ] ∈ e1QuotientBox δ ρ := by
  simp [e1QuotientBox, hδ, hζ]

private theorem qcr_e1QuotientBox_sub_open {S : Set (Fin 3 → ℂ)} (hS : IsOpen S)
    {R : ℝ} (hR : 1 ≤ R) (hsub : ∀ ζ : ℂ, ‖ζ‖ ≤ R → ![0, 0, ζ] ∈ S) :
    ∃ δ ρ : ℝ, 0 < δ ∧ R < ρ ∧ e1QuotientBox δ ρ ⊆ S := by
  let emb : ((Fin 2 → ℂ) × ℂ) → Fin 3 → ℂ := fun q => ![q.1 0, q.1 1, q.2]
  have hemb_cont : Continuous emb := by
    refine continuous_pi fun k => ?_
    fin_cases k
    · change Continuous (fun q : (Fin 2 → ℂ) × ℂ => q.1 0)
      exact (continuous_apply 0).comp continuous_fst
    · change Continuous (fun q : (Fin 2 → ℂ) × ℂ => q.1 1)
      exact (continuous_apply 1).comp continuous_fst
    · exact continuous_snd
  have hpre_open : IsOpen (emb ⁻¹' S) := hS.preimage hemb_cont
  have hpre_sub : ({(0 : Fin 2 → ℂ)} ×ˢ closedBall (0 : ℂ) R) ⊆ emb ⁻¹' S := by
    rintro ⟨u, ζ⟩ ⟨hu, hζ⟩
    rw [Set.mem_singleton_iff] at hu; subst hu
    have heq : emb (0, ζ) = ![0, 0, ζ] := by ext k; fin_cases k <;> simp [emb]
    change emb (0, ζ) ∈ S; rw [heq]; exact hsub ζ (mem_closedBall_zero_iff.mp hζ)
  obtain ⟨U₀, V₀, hU₀_open, hV₀_open, h0U₀, hKV₀, hUV₀⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) R) hpre_open hpre_sub
  obtain ⟨δ, hδ_pos, hball_u⟩ := Metric.isOpen_iff.mp hU₀_open 0 (h0U₀ (Set.mem_singleton 0))
  have hthick : ∃ η > 0, closedBall (0 : ℂ) (R + η) ⊆ V₀ := by
    by_cases hV : V₀ᶜ = ∅
    · refine ⟨1, zero_lt_one, fun z _ => ?_⟩
      by_contra hz; exact Set.eq_empty_iff_forall_notMem.mp hV z hz
    · obtain ⟨η, hη_pos, hη⟩ := (isCompact_closedBall (0 : ℂ) R).exists_thickening_subset_open
        hV₀_open hKV₀
      refine ⟨η / 2, half_pos hη_pos, fun z hz => hη ?_⟩
      rw [Metric.mem_thickening_iff]
      by_cases hzR : ‖z‖ ≤ R
      · exact ⟨z, mem_closedBall_zero_iff.mpr hzR, by simp [hη_pos]⟩
      · have hzpos : 0 < ‖z‖ := by linarith [not_le.mp hzR]
        let w : ℂ := ((R / ‖z‖ : ℝ) : ℂ) * z
        refine ⟨w, ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (div_nonneg (by linarith) (le_of_lt hzpos)),
            div_mul_cancel₀ _ (ne_of_gt hzpos)]
        · rw [dist_eq_norm]
          have hsub_w : z - w = ((1 - R / ‖z‖ : ℝ) : ℂ) * z := by
            dsimp only [w]; push_cast; ring
          rw [hsub_w, norm_mul, Complex.norm_real]
          have h1 : 0 ≤ 1 - R / ‖z‖ := by
            rw [sub_nonneg, div_le_one hzpos]; exact le_of_lt (not_le.mp hzR)
          rw [Real.norm_of_nonneg h1, sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hzpos)]
          have hz_le := mem_closedBall_zero_iff.mp hz
          linarith
  obtain ⟨η, hη_pos, hV₀_ball⟩ := hthick
  refine ⟨δ, R + η, hδ_pos, by linarith, fun z hz => ?_⟩
  have hu : ![z 0, z 1] ∈ ball (0 : Fin 2 → ℂ) δ := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ_pos]
    intro i; fin_cases i
    · exact hz.1
    · exact hz.2.1
  have hζ : z 2 ∈ closedBall (0 : ℂ) (R + η) := mem_closedBall_zero_iff.mpr (le_of_lt hz.2.2)
  have hmem := hUV₀ (a := (![z 0, z 1], z 2)) ⟨hball_u hu, hV₀_ball hζ⟩
  have heq : emb (![z 0, z 1], z 2) = z := by ext k; fin_cases k <;> simp [emb]
  change emb (![z 0, z 1], z 2) ∈ S at hmem
  rwa [heq] at hmem

private theorem qcr_atlasSame_refl {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} (hp : p.2 ∈ U p.1) :
    AtlasSame O φ p p :=
  ⟨by rw [(hA.2.2.1 p.1).1]; exact hp, (hA.2.2.1 p.1).2 p.2 hp⟩

private theorem qcr_atlasSame_symm {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨by rw [← h.2]; exact hA.2.2.2.2.1 p.1 q.1 h.1,
    by rw [← h.2]; exact hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private theorem qcr_atlasSame_trans {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q r : ι × (Fin n → ℂ)}
    (hpq : AtlasSame O φ p q) (hqr : AtlasSame O φ q r) :
    AtlasSame O φ p r := by
  have h1 : φ p.1 q.1 p.2 ∈ O q.1 r.1 := by rw [hpq.2]; exact hqr.1
  have h2 := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hpq.1 h1
  exact ⟨h2.1, by rw [← h2.2, hpq.2, hqr.2]⟩

private theorem qcr_atlasSame_inChart {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p q : ι × (Fin n → ℂ)} {i : ι}
    (hpq : AtlasSame O φ p q) (hi : AtlasInChart O p i) :
    AtlasInChart O q i ∧ atlasCoord φ q i = atlasCoord φ p i := by
  have hqp := qcr_atlasSame_symm hA hpq
  have h1 : φ q.1 p.1 q.2 ∈ O p.1 i := by rw [hqp.2]; exact hi
  have h2 := hA.2.2.2.2.2.2.1 q.1 p.1 i q.2 hqp.1 h1
  exact ⟨h2.1, by dsimp only [atlasCoord]; rw [← h2.2, hqp.2]⟩

private theorem qcr_atlasInChart_transition {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)}
    {O : ι → ι → Set (Fin n → ℂ)} {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hA : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j ∧ φ i j (atlasCoord φ p i) = atlasCoord φ p j :=
  qcr_atlasSame_inChart hA (p := p) (q := (i, atlasCoord φ p i)) ⟨hi, rfl⟩ hj

private theorem qcr_isAtlasHolAt_change_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type} {n : ℕ} {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)} {f : E → ι × (Fin n → ℂ)} {x : E} {i j : ι}
    (hA : IsHoloAtlas n U O φ) (hf : IsAtlasHolAt O φ f x j) (hi : AtlasInChart O (f x) i) :
    IsAtlasHolAt O φ f x i := by
  have hxj : AtlasInChart O (f x) j := hf.1.self_of_nhds
  have hji : atlasCoord φ (f x) j ∈ O j i := (qcr_atlasInChart_transition hA hxj hi).1
  have hmem : ∀ᶠ y in 𝓝 x, atlasCoord φ (f y) j ∈ O j i :=
    hf.2.continuousAt.eventually ((hA.2.1 j i).1.mem_nhds hji)
  have hni : ∀ᶠ y in 𝓝 x, AtlasInChart O (f y) i ∧
      atlasCoord φ (f y) i = φ j i (atlasCoord φ (f y) j) := by
    filter_upwards [hf.1, hmem] with y hyj hyji
    have htr := hA.2.2.2.2.2.2.1 (f y).1 j i (f y).2 hyj hyji
    exact ⟨htr.1, by dsimp only [atlasCoord]; exact htr.2.symm⟩
  refine ⟨hni.mono fun _ h => h.1, ?_⟩
  have hφ_diff : DifferentiableAt ℂ (φ j i) (atlasCoord φ (f x) j) :=
    (hA.2.2.2.1 j i).differentiableAt ((hA.2.1 j i).1.mem_nhds hji)
  exact (hφ_diff.comp x hf.2).congr_of_eventuallyEq (hni.mono fun _ h => h.2)

private theorem qcr_star_identity {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    {F G : (Fin 3 → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (e1QuotientBox δ ρ))
    (hG : DifferentiableOn ℂ G (e1QuotientBox δ ρ))
    (hev : F =ᶠ[𝓝 (0 : Fin 3 → ℂ)] G) :
    ∀ z ∈ e1QuotientBox δ ρ, F z = G z := by
  intro z hz
  let M : ℝ := max (max (‖z 0‖ / δ) (‖z 1‖ / δ)) (‖z 2‖ / ρ)
  have hM_nonneg : 0 ≤ M := le_trans (div_nonneg (norm_nonneg _) (le_of_lt hρ)) (le_max_right _ _)
  have hM_lt1 : M < 1 := by
    refine max_lt (max_lt ?_ ?_) ?_
    · exact (div_lt_one hδ).mpr hz.1
    · exact (div_lt_one hδ).mpr hz.2.1
    · exact (div_lt_one hρ).mpr hz.2.2
  let R : ℝ := 1 + (1 - M) / 2
  have hR_gt1 : 1 < R := by dsimp only [R]; linarith
  have hRM_lt1 : R * M < 1 := by dsimp only [R]; nlinarith
  have hray_mem : ∀ t ∈ ball (0 : ℂ) R, t • z ∈ e1QuotientBox δ ρ := by
    intro t ht
    have ht_lt : ‖t‖ < R := mem_ball_zero_iff.mp ht
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      have hle : ‖z 0‖ ≤ M * δ := (div_le_iff₀ hδ).mp ((le_max_left _ _).trans (le_max_left _ _))
      have h1 : ‖t‖ * ‖z 0‖ ≤ R * (M * δ) :=
        mul_le_mul (le_of_lt ht_lt) hle (norm_nonneg _) (by linarith)
      nlinarith
    · simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      have hle : ‖z 1‖ ≤ M * δ := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans (le_max_left _ _))
      have h1 : ‖t‖ * ‖z 1‖ ≤ R * (M * δ) :=
        mul_le_mul (le_of_lt ht_lt) hle (norm_nonneg _) (by linarith)
      nlinarith
    · simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      have hle : ‖z 2‖ ≤ M * ρ := (div_le_iff₀ hρ).mp (le_max_right _ _)
      have h1 : ‖t‖ * ‖z 2‖ ≤ R * (M * ρ) :=
        mul_le_mul (le_of_lt ht_lt) hle (norm_nonneg _) (by linarith)
      nlinarith
  let g : ℂ → ℂ := fun t => F (t • z) - G (t • z)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R) := by
    intro t ht
    have hsm : DifferentiableAt ℂ (fun s : ℂ => s • z) t :=
      differentiableAt_id.smul_const z
    have hnbhd := (qcr_e1QuotientBox_open δ ρ).mem_nhds (hray_mem t ht)
    exact (((hF.differentiableAt hnbhd).comp t hsm).sub
      ((hG.differentiableAt hnbhd).comp t hsm)).differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) R) := hg_diff.analyticOnNhd isOpen_ball
  have hg_ev0 : g =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hcont : ContinuousAt (fun t : ℂ => t • z) 0 :=
      continuousAt_id.smul continuousAt_const
    have h0 : (0 : ℂ) • z = 0 := zero_smul ℂ z
    rw [← h0] at hev
    exact (hcont.eventually hev).mono fun t ht => sub_eq_zero.mpr ht
  have h1_mem : (1 : ℂ) ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff, norm_one]; exact hR_gt1
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self (by linarith)
  have hg1 : g 1 = 0 :=
    hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R).isPreconnected h0_mem hg_ev0 h1_mem
  simpa [g] using sub_eq_zero.mp hg1

private theorem qcr_star_identity_vec {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 < ρ)
    {F G : (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    (hF : DifferentiableOn ℂ F (e1QuotientBox δ ρ))
    (hG : DifferentiableOn ℂ G (e1QuotientBox δ ρ))
    (hev : F =ᶠ[𝓝 (0 : Fin 3 → ℂ)] G) :
    ∀ z ∈ e1QuotientBox δ ρ, F z = G z := by
  intro z hz
  ext k
  refine qcr_star_identity hδ hρ
    (fun w hw => (differentiableWithinAt_pi.mp (hF w hw)) k)
    (fun w hw => (differentiableWithinAt_pi.mp (hG w hw)) k)
    (hev.mono fun w hw => congrFun hw k) z hz

private theorem qcr_local_fields_eq {h₁ h₂ : MetricField}
    {E₁ E₂ : Point → Matrix Index Index ℂ} {ρ₀ : ℝ}
    (hh : ∀ x ∈ ball (0 : Point) ρ₀, h₁ x = h₂ x)
    (hE : ∀ x ∈ ball (0 : Point) ρ₀, E₁ x = E₂ x) :
    ∀ x ∈ ball (0 : Point) ρ₀,
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₁ x =
        ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₂ x ∧
      connection h₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₁) x =
        connection h₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₂) x ∧
      e1FrameConnMatrix h₁ E₁ x = e1FrameConnMatrix h₂ E₂ x ∧
      (∀ a A ζ, e1AlphaFieldNorm h₁ E₁ a A (x, ζ) = e1AlphaFieldNorm h₂ E₂ a A (x, ζ)) ∧
      (∀ a A ζ, e1AlphaRelConn h₁ E₁ a A (x, ζ) = e1AlphaRelConn h₂ E₂ a A (x, ζ)) ∧
      (∀ a ζ W, alphaThetaForm h₁ E₁ a (x, ζ) W = alphaThetaForm h₂ E₂ a (x, ζ) W) := by
  intro x hx
  have hnbhd : ball (0 : Point) ρ₀ ∈ 𝓝 x := isOpen_ball.mem_nhds hx
  have hinv : ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₁ x =
      ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₂ x := by
    unfold ActualMetricCovariantSlotCommutator.ordinaryMetricInverse
    rw [hh x hx]
  have hfirst : metricFirst h₁ x = metricFirst h₂ x := by
    funext i b c
    unfold metricFirst coordPartial
    have hcont : ContinuousAt (shift x i) 0 := (continuous_shift x i).continuousAt
    have h0 : shift x i 0 = x := shift_zero x i
    have hev : (fun t : ℂ => h₁ (shift x i t) b c) =ᶠ[𝓝 0] fun t : ℂ => h₂ (shift x i t) b c := by
      have hmem : ∀ᶠ t in 𝓝 (0 : ℂ), shift x i t ∈ ball (0 : Point) ρ₀ :=
        hcont.eventually (by rwa [h0])
      exact hmem.mono fun t ht => congrFun (congrFun (hh _ ht) b) c
    exact hev.deriv_eq
  have hconn : connection h₁ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₁) x =
      connection h₂ (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₂) x := by
    funext b c m
    unfold connection
    rw [hinv, hfirst]
  have hmatPart : ∀ m, ActualMatrixGaugeCurvature.matrixPartial m E₁ x =
      ActualMatrixGaugeCurvature.matrixPartial m E₂ x := by
    intro m; ext i j
    unfold ActualMatrixGaugeCurvature.matrixPartial coordPartial
    have hcont : ContinuousAt (shift x m) 0 := (continuous_shift x m).continuousAt
    have h0 : shift x m 0 = x := shift_zero x m
    have hev : (fun t : ℂ => E₁ (shift x m t) i j) =ᶠ[𝓝 0] fun t : ℂ => E₂ (shift x m t) i j := by
      have hmem : ∀ᶠ t in 𝓝 (0 : ℂ), shift x m t ∈ ball (0 : Point) ρ₀ :=
        hcont.eventually (by rwa [h0])
      exact hmem.mono fun t ht => congrFun (congrFun (hE _ ht) i) j
    exact hev.deriv_eq
  have hfc : e1FrameConnMatrix h₁ E₁ x = e1FrameConnMatrix h₂ E₂ x := by
    funext m
    unfold e1FrameConnMatrix e1CoordConnMatrix
    rw [hE x hx, hmatPart m, hconn]
  have hprim : ∀ v, e1PrimedSpinConnDir h₁ E₁ x v = e1PrimedSpinConnDir h₂ E₂ x v := by
    intro v; unfold e1PrimedSpinConnDir e1PrimedSpinConn
    simp_rw [congrFun hfc]
  have hsp : ∀ a C ζ, e1AlphaSpaceVec E₁ a C (x, ζ) = e1AlphaSpaceVec E₂ a C (x, ζ) := by
    intro a C ζ; unfold e1AlphaSpaceVec; rw [hE x hx]
  have hfm : ∀ a ζ, e1AlphaFreeMinor E₁ a (x, ζ) = e1AlphaFreeMinor E₂ a (x, ζ) := by
    intro a ζ; ext B C; unfold e1AlphaFreeMinor; rw [hsp]
  have hfld : ∀ a C ζ, e1AlphaField h₁ E₁ a C (x, ζ) = e1AlphaField h₂ E₂ a C (x, ζ) := by
    intro a C ζ; unfold e1AlphaField e1AlphaHorizLift; rw [hsp, hprim]
  have hnorm : ∀ a A ζ, e1AlphaFieldNorm h₁ E₁ a A (x, ζ) = e1AlphaFieldNorm h₂ E₂ a A (x, ζ) := by
    intro a A ζ; unfold e1AlphaFieldNorm; rw [hfm]; simp_rw [hfld]
  have hrel : ∀ a A ζ, e1AlphaRelConn h₁ E₁ a A (x, ζ) = e1AlphaRelConn h₂ E₂ a A (x, ζ) := by
    intro a A ζ; unfold e1AlphaRelConn; rw [hnorm, hprim]
  have hθ : ∀ a ζ W, alphaThetaForm h₁ E₁ a (x, ζ) W = alphaThetaForm h₂ E₂ a (x, ζ) W := by
    intro a ζ W
    unfold alphaThetaForm
    have hpr : primedSpinConnDir h₁ E₁ x W.1 = primedSpinConnDir h₂ E₂ x W.1 := hprim W.1
    rw [hpr]
  exact ⟨hinv, hconn, hfc, hnorm, hrel, hθ⟩

private theorem qcr_circleIntegral_coboundary_zero {R' : ℝ} (hR' : 1 < R')
    {gN gS : ℂ → ℂ}
    (hgN : DifferentiableOn ℂ gN (ball (0 : ℂ) R'))
    (hgS : DifferentiableOn ℂ gS (ball (0 : ℂ) R'))
    (B : Fin 4 → SpinIndex) :
    circleIntegral (fun ζ : ℂ =>
      (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * (ζ ^ (-6 : ℤ) * gS ζ⁻¹ - gN ζ)) 0 1 = 0 := by
  let k : ℕ := (Finset.univ.filter fun i : Fin 4 => B i = 1).card
  have hk_le : k ≤ 4 := by
    have h1 := Finset.card_le_univ (Finset.univ.filter fun i : Fin 4 => B i = 1)
    simpa using h1
  have hprod_eq : ∀ ζ : ℂ, (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) = ζ ^ k := by
    intro ζ
    have h1 : ∀ i : Fin 4, e1AlphaPiLow false ζ (B i) = if B i = 1 then ζ else 1 := by
      intro i
      generalize B i = x
      fin_cases x <;> simp [e1AlphaPiLow]
    simp_rw [h1]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hfun_split : (fun ζ : ℂ =>
      (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * (ζ ^ (-6 : ℤ) * gS ζ⁻¹ - gN ζ)) =
      fun ζ => (ζ ^ k * ζ ^ (-6 : ℤ) * gS ζ⁻¹) - (ζ ^ k * gN ζ) := by
    funext ζ; rw [hprod_eq]; ring
  rw [hfun_split]
  have hN_int : CircleIntegrable (fun ζ : ℂ => ζ ^ k * gN ζ) 0 1 := by
    refine ContinuousOn.circleIntegrable (by norm_num) ?_
    have hsub : sphere (0 : ℂ) 1 ⊆ ball (0 : ℂ) R' := by
      intro ζ hζ; rw [mem_sphere_zero_iff_norm] at hζ
      rw [mem_ball_zero_iff]; linarith
    exact ((continuousOn_pow k).mul (hgN.continuousOn.mono hsub))
  have hS_int : CircleIntegrable (fun ζ : ℂ => ζ ^ k * ζ ^ (-6 : ℤ) * gS ζ⁻¹) 0 1 := by
    refine ContinuousOn.circleIntegrable (by norm_num) ?_
    have hcont_inv : ContinuousOn (fun ζ : ℂ => ζ⁻¹) (sphere (0 : ℂ) 1) :=
      continuousOn_inv₀.mono fun ζ hζ => by
        rw [mem_sphere_zero_iff_norm] at hζ; exact norm_ne_zero_iff.mp (by linarith)
    have hmaps : MapsTo (fun ζ : ℂ => ζ⁻¹) (sphere (0 : ℂ) 1) (ball (0 : ℂ) R') := by
      intro ζ hζ; rw [mem_sphere_zero_iff_norm] at hζ
      rw [mem_ball_zero_iff, norm_inv, hζ, inv_one]; exact hR'
    have hcont_zpow : ContinuousOn (fun ζ : ℂ => ζ ^ (-6 : ℤ)) (sphere (0 : ℂ) 1) := by
      have heq : (fun ζ : ℂ => ζ ^ (-6 : ℤ)) = fun ζ => (ζ ^ 6)⁻¹ := by
        funext ζ; simp [zpow_neg]
      rw [heq]
      exact (continuousOn_pow 6).inv₀ fun ζ hζ => by
        rw [mem_sphere_zero_iff_norm] at hζ
        exact pow_ne_zero 6 (norm_ne_zero_iff.mp (by linarith))
    exact ((continuousOn_pow k).mul hcont_zpow).mul (hgS.continuousOn.comp hcont_inv hmaps)
  rw [circleIntegral.integral_sub hS_int hN_int]
  have hN_zero : circleIntegral (fun ζ : ℂ => ζ ^ k * gN ζ) 0 1 = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (by norm_num)
      Set.countable_empty ?_ ?_
    · have hsub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R' := closedBall_subset_ball hR'
      exact (continuousOn_pow k).mul (hgN.continuousOn.mono hsub)
    · intro ζ hζ
      have hζR : ζ ∈ ball (0 : ℂ) R' := ball_subset_ball (le_of_lt hR') hζ.1
      exact (differentiableAt_pow k).mul (hgN.differentiableAt (isOpen_ball.mem_nhds hζR))
  have hS_zero : circleIntegral (fun ζ : ℂ => ζ ^ k * ζ ^ (-6 : ℤ) * gS ζ⁻¹) 0 1 = 0 := by
    have hS_pos : circleIntegral (fun ξ : ℂ => ξ ^ (4 - k) * gS ξ) 0 1 = 0 := by
      refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (by norm_num)
        Set.countable_empty ?_ ?_
      · exact (continuousOn_pow (4 - k)).mul (hgS.continuousOn.mono (closedBall_subset_ball hR'))
      · intro ξ hξ
        have hξR : ξ ∈ ball (0 : ℂ) R' := ball_subset_ball (le_of_lt hR') hξ.1
        exact (differentiableAt_pow (4 - k)).mul (hgS.differentiableAt (isOpen_ball.mem_nhds hξR))
    have hS_eq : circleIntegral (fun ζ : ℂ => ζ ^ k * ζ ^ (-6 : ℤ) * gS ζ⁻¹) 0 1 =
        circleIntegral (fun ξ : ℂ => ξ ^ (4 - k) * gS ξ) 0 1 := by
      unfold circleIntegral
      have hpt : ∀ θ : ℝ,
          deriv (circleMap 0 1) θ •
            (circleMap 0 1 θ ^ k * circleMap 0 1 θ ^ (-6 : ℤ) * gS (circleMap 0 1 θ)⁻¹) =
          deriv (circleMap 0 1) (-θ) •
            (circleMap 0 1 (-θ) ^ (4 - k) * gS (circleMap 0 1 (-θ))) := by
        intro θ
        have hcm : circleMap 0 1 θ = Complex.exp (θ * Complex.I) := by simp [circleMap]
        have hcm_neg : circleMap 0 1 (-θ) = Complex.exp (-(θ * Complex.I)) := by
          simp [circleMap]
        have hinv : (circleMap 0 1 θ)⁻¹ = circleMap 0 1 (-θ) := by
          rw [hcm, hcm_neg, Complex.exp_neg]
        have hne : circleMap 0 1 θ ≠ 0 := by rw [hcm]; exact Complex.exp_ne_zero _
        rw [deriv_circleMap, deriv_circleMap, smul_eq_mul, smul_eq_mul, hinv]
        have hpow : circleMap 0 1 θ * Complex.I * (circleMap 0 1 θ ^ k * circleMap 0 1 θ ^ (-6 : ℤ)) =
            circleMap 0 1 (-θ) * Complex.I * circleMap 0 1 (-θ) ^ (4 - k) := by
          rw [← hinv]
          have hsub : (4 - k : ℕ) + k = 4 := Nat.sub_add_cancel hk_le
          have h1 : circleMap 0 1 θ ^ (-6 : ℤ) = (circleMap 0 1 θ ^ (6 : ℕ))⁻¹ := by
            simp [zpow_neg]
          rw [h1, inv_pow]
          have h2 : circleMap 0 1 θ ^ (6 : ℕ) = circleMap 0 1 θ * circleMap 0 1 θ *
              circleMap 0 1 θ ^ (4 - k) * circleMap 0 1 θ ^ k := by
            calc
              circleMap 0 1 θ ^ (6 : ℕ) = circleMap 0 1 θ ^ (2 + 4) := rfl
              _ = circleMap 0 1 θ ^ (2 : ℕ) * circleMap 0 1 θ ^ (4 : ℕ) := pow_add _ 2 4
              _ = circleMap 0 1 θ * circleMap 0 1 θ * (circleMap 0 1 θ ^ (4 - k) * circleMap 0 1 θ ^ k) := by
                rw [sq, ← pow_add, hsub]
              _ = _ := by ring
          rw [h2]
          have hne1 : circleMap 0 1 θ ^ (4 - k) ≠ 0 := pow_ne_zero _ hne
          have hne2 : circleMap 0 1 θ ^ k ≠ 0 := pow_ne_zero _ hne
          field_simp [hne, hne1, hne2]
        calc
          circleMap 0 1 θ * Complex.I *
              (circleMap 0 1 θ ^ k * circleMap 0 1 θ ^ (-6 : ℤ) * gS (circleMap 0 1 (-θ)))
              = (circleMap 0 1 θ * Complex.I * (circleMap 0 1 θ ^ k * circleMap 0 1 θ ^ (-6 : ℤ))) *
                gS (circleMap 0 1 (-θ)) := by ring
          _ = (circleMap 0 1 (-θ) * Complex.I * circleMap 0 1 (-θ) ^ (4 - k)) *
                gS (circleMap 0 1 (-θ)) := by rw [hpow]
          _ = _ := by ring
      let F : ℝ → ℂ := fun θ =>
        deriv (circleMap 0 1) θ • (circleMap 0 1 θ ^ (4 - k) * gS (circleMap 0 1 θ))
      have hfun_eq : (fun θ : ℝ => deriv (circleMap 0 1) θ •
          (circleMap 0 1 θ ^ k * circleMap 0 1 θ ^ (-6 : ℤ) * gS (circleMap 0 1 θ)⁻¹)) =
          fun θ => F (-θ) := funext hpt
      change ∫ θ in (0 : ℝ)..2 * Real.pi,
          deriv (circleMap 0 1) θ •
            (circleMap 0 1 θ ^ k * circleMap 0 1 θ ^ (-6 : ℤ) * gS (circleMap 0 1 θ)⁻¹) =
          ∫ θ in (0 : ℝ)..2 * Real.pi, F θ
      rw [hfun_eq, intervalIntegral.integral_comp_neg (f := F), neg_zero]
      have hper : Function.Periodic F (2 * Real.pi) := by
        intro θ
        dsimp only [F]
        rw [deriv_circleMap, deriv_circleMap, periodic_circleMap 0 1 θ]
      have hshift := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
      simpa using hshift
    rw [hS_eq, hS_pos]
  rw [hS_zero, hN_zero, sub_zero]

/-! ### Section 2: Background metric/frame coincidence and common `IsE2ShortLeafData` -/

private theorem qcr_bg_metric_and_H_coincide
    (hBg : T_7_1_ordinary_background_einstein)
    (hRadUniq : T_8_2_curved_alpha_submersion_core_v1)
    {Λ : ℂ}
    {h₁ : MetricField} {ρ₁ R₀₁ r₁ ε₁ : ℝ} {E₁ : Point → Matrix Index Index ℂ}
    {U₁ : Bool → Set (Fin 3 → ℂ)} {O₁ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₁ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₁ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₁ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    {lam₁ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {aK₁ : Bool → (Fin 3 → ℂ) → ℂ}
    {τ₁ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β₁ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {κ₁ : Bool → ℂ → Bool → ℂ}
    {h₂ : MetricField} {ρ₂ R₀₂ r₂ ε₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ}
    {U₂ : Bool → Set (Fin 3 → ℂ)} {O₂ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₂ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₂ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₂ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    {lam₂ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {aK₂ : Bool → (Fin 3 → ℂ) → ℂ}
    {τ₂ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β₂ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {κ₂ : Bool → ℂ → Bool → ℂ}
    (hh₁ : IsMarkedNormalEinsteinOn Λ h₁ ρ₁) (hE₁ : IsRadialFrameOn h₁ ρ₁ E₁) (hR₀₁ : R₀₁ ≤ ρ₁)
    (hh₂ : IsMarkedNormalEinsteinOn Λ h₂ ρ₂) (hE₂ : IsRadialFrameOn h₂ ρ₂ E₂) (hR₀₂ : R₀₂ ≤ ρ₂)
    (hE2₁ : IsE2ShortLeafData h₁ E₁ R₀₁ r₁ ε₁ U₁ O₁ φ₁ H₁ Γ₁)
    (hE2₂ : IsE2ShortLeafData h₂ E₂ R₀₂ r₂ ε₂ U₂ O₂ φ₂ H₂ Γ₂)
    (hObj₁ : IsOrdinaryObject Λ U₁ O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ β₁ κ₁)
    (hObj₂ : IsOrdinaryObject Λ U₂ O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ β₂ κ₂)
    (hPhys₁ : IsOrdinaryPhysicalScale O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ h₁)
    (hPhys₂ : IsOrdinaryPhysicalScale O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ h₂)
    (hPlus : germPlusRecord Λ h₁ = germPlusRecord Λ h₂) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ min R₀₁ R₀₂ ∧
      (∀ x ∈ ball (0 : Point) ρ₀, h₁ x = h₂ x) ∧
      (∀ x ∈ ball (0 : Point) ρ₀, E₁ x = E₂ x) ∧
      (∀ a, ∀ p ∈ ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2, H₁ a p = H₂ a p) := by
  classical
  have hMinus₁ : ∀ r, germMinusRecord Λ h₁ r = 0 := (hBg.2.1 hObj₁).2 h₁ hPhys₁ |>.2.2.2.2.2
  have hMinus₂ : ∀ r, germMinusRecord Λ h₂ r = 0 := (hBg.2.1 hObj₂).2 h₂ hPhys₂ |>.2.2.2.2.2
  have hRecEq : ∀ r, FiniteCurvature.sourceProjection r Λ
      (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
        (ActualFullRiemannJets.riemannJet h₁) 0) =
      FiniteCurvature.sourceProjection r Λ
        (ActualPointMarkedScalarProjection.framedFamily (LinearEquiv.refl ℂ Point)
          (ActualFullRiemannJets.riemannJet h₂) 0) := by
    intro r
    change germRecordPair Λ h₁ r = germRecordPair Λ h₂ r
    exact Prod.ext (congrFun hPlus r) ((hMinus₁ r).trans (hMinus₂ r).symm)
  have hh_ev : h₁ =ᶠ[𝓝 (0 : Point)] h₂ :=
    OriginalNormalGermUniqueness.germ_eq_of_same_complete_records h₁ h₂ Λ
      (fun i j => (hh₁.2.2 0 (mem_ball_self hh₁.1)).1 i j)
      (fun i j => (hh₂.2.2 0 (mem_ball_self hh₂.1)).1 i j)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hh₁.1))
        fun x hx => (hh₁.2.2 x hx).2.2.1)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hh₂.1))
        fun x hx => (hh₂.2.2 x hx).2.2.1)
      hh₁.2.1 hh₂.2.1
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hh₁.1))
        fun x hx => (hh₁.2.2 x hx).2.2.2.1)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hh₂.1))
        fun x hx => (hh₂.2.2 x hx).2.2.2.1)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hh₁.1))
        fun x hx => (hh₁.2.2 x hx).2.2.2.2)
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hh₂.1))
        fun x hx => (hh₂.2.2 x hx).2.2.2.2)
      hRecEq
  obtain ⟨δ_h, hδh_pos, hh_ball⟩ := Metric.eventually_nhds_iff_ball.mp hh_ev
  let ρ₀ : ℝ := min δ_h (min R₀₁ R₀₂)
  have hR₀₁_pos : 0 < R₀₁ := hE2₁.1.1
  have hR₀₂_pos : 0 < R₀₂ := hE2₂.1.1
  have hρ₀_pos : 0 < ρ₀ := lt_min hδh_pos (lt_min hR₀₁_pos hR₀₂_pos)
  have hρ₀_le : ρ₀ ≤ min R₀₁ R₀₂ := min_le_right _ _
  have hρ₀_le_ρ₁ : ρ₀ ≤ ρ₁ := (hρ₀_le.trans (min_le_left _ _)).trans hR₀₁
  have hρ₀_le_ρ₂ : ρ₀ ≤ ρ₂ := (hρ₀_le.trans (min_le_right _ _)).trans hR₀₂
  have hh_eq : ∀ x ∈ ball (0 : Point) ρ₀, h₁ x = h₂ x :=
    fun x hx => hh_ball x (ball_subset_ball (min_le_left _ _) hx)
  have hE₂_rad₁ : IsRadialFrameOn h₁ ρ₀ E₂ := by
    refine ⟨hE₂.1, fun x hx => ?_⟩
    have hx₂ : x ∈ ball (0 : Point) ρ₂ := ball_subset_ball hρ₀_le_ρ₂ hx
    have hrad₂ := hE₂.2 x hx₂
    have hloc := qcr_local_fields_eq (E₁ := E₂) (E₂ := E₂) hh_eq (fun _ _ => rfl) x hx
    refine ⟨hrad₂.1, by rw [hh_eq x hx]; exact hrad₂.2.1, fun m k => ?_⟩
    rw [hloc.2.1]; exact hrad₂.2.2 m k
  have hE_eq : ∀ x ∈ ball (0 : Point) ρ₀, E₁ x = E₂ x := by
    have h1 := hRadUniq.1 Λ h₁ ρ₁ ρ₀ E₁ E₂ hh₁ hρ₀_pos hE₁ hE₂_rad₁
    intro x hx
    exact h1 x (by rw [min_eq_right hρ₀_le_ρ₁]; exact hx)
  have hloc_all := qcr_local_fields_eq hh_eq hE_eq
  have hr₁_pos : 0 < r₁ := lt_trans hE2₁.2.1 hE2₁.2.2.1
  have hr₂_pos : 0 < r₂ := lt_trans hE2₂.2.1 hE2₂.2.2.1
  have hH_eq : ∀ a, ∀ p ∈ ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2, H₁ a p = H₂ a p := by
    intro a
    have hD_preconn : IsPreconnected (ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2) :=
      ((convex_ball (0 : Point) (min r₁ r₂)).prod (convex_ball (0 : ℂ) 2)).isPreconnected
    have h0_mem : ((0 : Point), (0 : ℂ)) ∈ ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2 :=
      ⟨mem_ball_self (lt_min hr₁_pos hr₂_pos), mem_ball_self (by norm_num)⟩
    have hH₁_an : AnalyticOnNhd ℂ (H₁ a) (ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2) :=
      (hE2₁.2.2.2.2.2.1 a).2.1.mono (Set.prod_mono (ball_subset_ball (min_le_left _ _)) Subset.rfl)
    have hH₂_an : AnalyticOnNhd ℂ (H₂ a) (ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2) :=
      (hE2₂.2.2.2.2.2.1 a).2.1.mono (Set.prod_mono (ball_subset_ball (min_le_right _ _)) Subset.rfl)
    have hev_H : H₁ a =ᶠ[𝓝 ((0 : Point), (0 : ℂ))] H₂ a := by
      have hH₂_0 : H₂ a (0, 0) = ![0, 0, 0] :=
        (hE2₂.2.2.2.2.2.2.2.2.2.1 a 0 (mem_ball_self (by norm_num))).1
      have h0U₁ : ![0, 0, 0] ∈ U₁ a :=
        (hE2₁.2.2.2.2.2.2.2.2.2.1 a 0 (mem_ball_self (by norm_num))).2
      have h0U₂ : ![0, 0, 0] ∈ U₂ a :=
        (hE2₂.2.2.2.2.2.2.2.2.2.1 a 0 (mem_ball_self (by norm_num))).2
      have hH₂_cont : ContinuousAt (H₂ a) (0, 0) :=
        ((hE2₂.2.2.2.2.2.1 a).2.1 (0, 0) ⟨mem_ball_self hr₂_pos, mem_ball_self (by norm_num)⟩).continuousAt
      have hmem_U : ∀ᶠ p : Point × ℂ in 𝓝 (0, 0),
          p.1 ∈ ball (0 : Point) (min r₁ (min r₂ ρ₀)) ∧ p.2 ∈ ball (0 : ℂ) 2 ∧
          H₂ a p ∈ U₁ a ∧ H₂ a p ∈ U₂ a := by
        refine (continuous_fst.continuousAt.eventually
          (isOpen_ball.mem_nhds (mem_ball_self (lt_min hr₁_pos (lt_min hr₂_pos hρ₀_pos))))).and
          ((continuous_snd.continuousAt.eventually
            (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 2)))).and
          ((hH₂_cont.eventually ((hE2₁.2.2.2.2.1.1 a).mem_nhds (by rw [hH₂_0]; exact h0U₁))).and
            (hH₂_cont.eventually ((hE2₂.2.2.2.2.1.1 a).mem_nhds (by rw [hH₂_0]; exact h0U₂)))))
      let seg : ℝ × (Point × ℂ) → Point × ℂ :=
        fun q => Γ₂ a ((q.1 : ℂ) • e1AlphaFree a q.2.1) (H₂ a q.2)
      let S_seg : Set (ℝ × (Point × ℂ)) :=
        {q | q.2.1 ∈ ball (0 : Point) r₂ ∧ q.2.2 ∈ ball (0 : ℂ) 2 ∧ H₂ a q.2 ∈ U₂ a ∧
          (q.1 : ℂ) • e1AlphaFree a q.2.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r₂) ∧
          (seg q).1 ∈ ball (0 : Point) (min r₁ ρ₀) ∧ (seg q).2 ∈ ball (0 : ℂ) 2}
      have hS_seg_nbhd : ∃ δ_s > 0, ∀ p ∈ ball ((0 : Point), (0 : ℂ)) δ_s, ∀ s ∈ Set.Icc (0 : ℝ) 1,
          (s, p) ∈ S_seg := by
        have hopen_in : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ U_s V_s,
            IsOpen U_s ∧ IsOpen V_s ∧ s ∈ U_s ∧ ((0 : Point), (0 : ℂ)) ∈ V_s ∧
            U_s ×ˢ V_s ⊆ S_seg := by
          intro s _
          have hΓ_at : ContinuousAt (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ₂ a q.1 q.2)
              (0, ![0, 0, 0]) :=
            ((hE2₂.2.2.2.2.2.1 a).1 (0, ![0, 0, 0])
              ⟨mem_ball_self (by linarith), h0U₂⟩).continuousAt
          have hfree_cont : Continuous (fun q : ℝ × (Point × ℂ) =>
              ((q.1 : ℂ) • e1AlphaFree a q.2.1)) :=
            (Complex.continuous_ofReal.comp continuous_fst).smul
              (continuous_pi fun A => by
                cases a
                · change Continuous (fun q : ℝ × (Point × ℂ) => q.2.1 (A, 1))
                  exact (continuous_apply (A, (1 : SpinIndex))).comp (continuous_fst.comp continuous_snd)
                · change Continuous (fun q : ℝ × (Point × ℂ) => q.2.1 (A, 0))
                  exact (continuous_apply (A, (0 : SpinIndex))).comp (continuous_fst.comp continuous_snd))
          have hH₂_snd_cont : ContinuousAt (fun q : ℝ × (Point × ℂ) => H₂ a q.2) (s, (0, 0)) :=
            ContinuousAt.comp (g := H₂ a) (f := Prod.snd) hH₂_cont continuous_snd.continuousAt
          have hpair_cont : ContinuousAt
              (fun q : ℝ × (Point × ℂ) => (((q.1 : ℂ) • e1AlphaFree a q.2.1), H₂ a q.2))
              (s, (0, 0)) :=
            hfree_cont.continuousAt.prodMk hH₂_snd_cont
          have hpair_val : (((s : ℂ) • e1AlphaFree a (0 : Point)), H₂ a (0, 0)) = (0, ![0, 0, 0]) := by
            refine Prod.ext ?_ hH₂_0
            have h0f : e1AlphaFree a (0 : Point) = 0 := by cases a <;> ext A <;> rfl
            rw [h0f, smul_zero]
          have hseg_cont : ContinuousAt seg (s, (0, 0)) :=
            hΓ_at.comp_of_eq hpair_cont hpair_val
          have hseg_val : seg (s, (0, 0)) = (0, 0) := by
            change Γ₂ a ((s : ℂ) • e1AlphaFree a 0) (H₂ a (0, 0)) = (0, 0)
            have h0f : e1AlphaFree a (0 : Point) = 0 := by cases a <;> ext A <;> rfl
            rw [h0f, smul_zero, hH₂_0, ((hE2₂.2.2.2.2.2.1 a).2.2.1 _ h0U₂).1]
            exact Prod.ext (qcr_e1AlphaSection_zero_fst a 0) (by cases a <;> rfl)
          have hS_mem : S_seg ∈ 𝓝 (s, ((0 : Point), (0 : ℂ))) := by
            have h0f : e1AlphaFree a (0 : Point) = 0 := by cases a <;> ext A <;> rfl
            have h1 : ∀ᶠ q : ℝ × (Point × ℂ) in 𝓝 (s, (0, 0)), q.2.1 ∈ ball (0 : Point) r₂ :=
              (continuous_fst.comp continuous_snd).continuousAt.eventually
                (isOpen_ball.mem_nhds (mem_ball_self hr₂_pos))
            have h2 : ∀ᶠ q : ℝ × (Point × ℂ) in 𝓝 (s, (0, 0)), q.2.2 ∈ ball (0 : ℂ) 2 :=
              (continuous_snd.comp continuous_snd).continuousAt.eventually
                (isOpen_ball.mem_nhds (mem_ball_self (by norm_num : (0 : ℝ) < 2)))
            have h3 : ∀ᶠ q : ℝ × (Point × ℂ) in 𝓝 (s, (0, 0)), H₂ a q.2 ∈ U₂ a :=
              hH₂_snd_cont.eventually ((hE2₂.2.2.2.2.1.1 a).mem_nhds (by change H₂ a (0, 0) ∈ U₂ a; rw [hH₂_0]; exact h0U₂))
            have h4 : ∀ᶠ q : ℝ × (Point × ℂ) in 𝓝 (s, (0, 0)),
                (q.1 : ℂ) • e1AlphaFree a q.2.1 ∈ ball (0 : Fin 2 → ℂ) (2 * r₂) :=
              hfree_cont.continuousAt.eventually
                (isOpen_ball.mem_nhds (by change (s : ℂ) • e1AlphaFree a 0 ∈ _; rw [h0f, smul_zero]; exact mem_ball_self (by linarith)))
            have h5 : ∀ᶠ q : ℝ × (Point × ℂ) in 𝓝 (s, (0, 0)), (seg q).1 ∈ ball (0 : Point) (min r₁ ρ₀) :=
              (ContinuousAt.comp (g := Prod.fst) (f := seg) continuous_fst.continuousAt hseg_cont).eventually
                (isOpen_ball.mem_nhds (by change (seg (s, (0, 0))).1 ∈ _; rw [hseg_val]; exact mem_ball_self (lt_min hr₁_pos hρ₀_pos)))
            have h6 : ∀ᶠ q : ℝ × (Point × ℂ) in 𝓝 (s, (0, 0)), (seg q).2 ∈ ball (0 : ℂ) 2 :=
              (ContinuousAt.comp (g := Prod.snd) (f := seg) continuous_snd.continuousAt hseg_cont).eventually
                (isOpen_ball.mem_nhds (by change (seg (s, (0, 0))).2 ∈ _; rw [hseg_val]; exact mem_ball_self (by norm_num)))
            exact h1.and (h2.and (h3.and (h4.and (h5.and h6))))
          rw [nhds_prod_eq, Filter.mem_prod_iff] at hS_mem
          obtain ⟨A, hA, B, hB, hAB⟩ := hS_mem
          obtain ⟨U_s, hU_sub, hU_open, hsU⟩ := _root_.mem_nhds_iff.mp hA
          obtain ⟨V_s, hV_sub, hV_open, h0V⟩ := _root_.mem_nhds_iff.mp hB
          exact ⟨U_s, V_s, hU_open, hV_open, hsU, h0V,
            (Set.prod_mono hU_sub hV_sub).trans hAB⟩
        choose U_s V_s hU_open hV_open hsU h0V hUV using hopen_in
        let U_ext : ℝ → Set ℝ := fun s => if h : s ∈ Set.Icc (0 : ℝ) 1 then U_s s h else Set.univ
        let V_ext : ℝ → Set (Point × ℂ) := fun s => if h : s ∈ Set.Icc (0 : ℝ) 1 then V_s s h else Set.univ
        obtain ⟨t_fin, ht_sub, ht_cov⟩ :=
          (isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).elim_nhds_subcover U_ext (fun s hs => by
            change (if h : s ∈ Set.Icc (0 : ℝ) 1 then U_s s h else Set.univ) ∈ 𝓝 s
            simp only [hs, ↓reduceDIte]
            exact (hU_open s hs).mem_nhds (hsU s hs))
        have hV_nhds : (⋂ s ∈ t_fin, V_ext s) ∈ 𝓝 ((0 : Point), (0 : ℂ)) :=
          (Filter.biInter_mem t_fin.finite_toSet).mpr fun s hs => by
            change (if h : s ∈ Set.Icc (0 : ℝ) 1 then V_s s h else Set.univ) ∈ 𝓝 ((0 : Point), (0 : ℂ))
            simp only [ht_sub s hs, ↓reduceDIte]
            exact (hV_open s (ht_sub s hs)).mem_nhds (h0V s (ht_sub s hs))
        obtain ⟨δ_s, hδs_pos, hball_s⟩ := Metric.mem_nhds_iff.mp hV_nhds
        refine ⟨δ_s, hδs_pos, fun p hp s hs => ?_⟩
        obtain ⟨s₀, hs₀_fin, hs_in⟩ := Set.mem_iUnion₂.mp (ht_cov hs)
        have hs₀_icc : s₀ ∈ Set.Icc (0 : ℝ) 1 := ht_sub s₀ hs₀_fin
        have hs_in' : s ∈ U_s s₀ hs₀_icc := by simp only [U_ext, hs₀_icc, ↓reduceDIte] at hs_in; exact hs_in
        have hp_V : p ∈ V_s s₀ hs₀_icc := by
          have := Set.mem_iInter₂.mp (hball_s hp) s₀ hs₀_fin
          simp only [V_ext, hs₀_icc, ↓reduceDIte] at this; exact this
        exact hUV s₀ hs₀_icc ⟨hs_in', hp_V⟩
      obtain ⟨δ_s, hδs_pos, hS_seg⟩ := hS_seg_nbhd
      filter_upwards [hmem_U, isOpen_ball.mem_nhds (mem_ball_self hδs_pos)] with p ⟨hp1, hp2, hU₁p, hU₂p⟩ hpδ
      set z₂ := H₂ a p
      set v := e1AlphaFree a p.1
      let g : ℝ → Fin 3 → ℂ := fun t => H₁ a (Γ₂ a ((t : ℂ) • v) z₂)
      have hg_deriv0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
        intro t ht
        have hqt := hS_seg p hpδ t ht
        set q := Γ₂ a ((t : ℂ) • v) z₂
        have hΓ_fd := ((hE2₂.2.2.2.2.2.1 a).2.2.2.1 z₂ hU₂p ((t : ℂ) • v) hqt.2.2.2.1).2.2.2
        have hline : HasDerivAt (fun τ : ℝ => (τ : ℂ) • v) v t := by
          have heq : (fun τ : ℝ => (τ : ℂ) • v) = fun τ : ℝ => τ • v := by
            funext τ; ext A; simp [Complex.real_smul]
          rw [heq]; simpa using (hasDerivAt_id t).smul_const v
        have hq_deriv : HasDerivAt (fun τ : ℝ => Γ₂ a ((τ : ℂ) • v) z₂)
            (v 0 • e1AlphaFieldNorm h₂ E₂ a 0 q + v 1 • e1AlphaFieldNorm h₂ E₂ a 1 q) t := by
          have h1 := (hΓ_fd.restrictScalars ℝ).comp_hasDerivAt t hline
          exact h1.congr_deriv (by simp [q])
        have hq1_r₁ : q.1 ∈ ball (0 : Point) r₁ := ball_subset_ball (min_le_left _ _) hqt.2.2.2.2.1
        have hq1_ρ₀ : q.1 ∈ ball (0 : Point) ρ₀ := ball_subset_ball (min_le_right _ _) hqt.2.2.2.2.1
        have hH₁_fd : HasFDerivAt (H₁ a) (fderiv ℂ (H₁ a) q) q :=
          ((hE2₁.2.2.2.2.2.1 a).2.1 q ⟨hq1_r₁, hqt.2.2.2.2.2⟩).differentiableAt.hasFDerivAt
        have hcomp := (hH₁_fd.restrictScalars ℝ).comp_hasDerivAt t hq_deriv
        refine hcomp.congr_deriv ?_
        change fderiv ℂ (H₁ a) q (v 0 • e1AlphaFieldNorm h₂ E₂ a 0 q +
          v 1 • e1AlphaFieldNorm h₂ E₂ a 1 q) = 0
        rw [map_add, map_smul, map_smul,
          ← (hloc_all q.1 hq1_ρ₀).2.2.2.1 a 0 q.2, ← (hloc_all q.1 hq1_ρ₀).2.2.2.1 a 1 q.2,
          (hE2₁.2.2.2.2.2.1 a).2.2.2.2.1 q ⟨hq1_r₁, hqt.2.2.2.2.2⟩ 0,
          (hE2₁.2.2.2.2.2.1 a).2.2.2.2.1 q ⟨hq1_r₁, hqt.2.2.2.2.2⟩ 1]
        simp
      have hg_eq : g 1 = g 0 :=
        (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
          (fun t ht => (hg_deriv0 t ht).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have h1 := (hg_deriv0 t ht).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
            rw [h1.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]; ext; simp)
          ⟨zero_le_one, le_refl 1⟩ ⟨le_refl 0, zero_le_one⟩
      have hg1 : g 1 = H₁ a p := by
        dsimp only [g]; rw [Complex.ofReal_one, one_smul]
        rw [((hE2₂.2.2.2.2.2.1 a).2.2.2.2.2 p
          ⟨ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hp1, hp2⟩ hU₂p).2]
      have hg0 : g 0 = z₂ := by
        dsimp only [g]; rw [Complex.ofReal_zero, zero_smul,
          ((hE2₂.2.2.2.2.2.1 a).2.2.1 z₂ hU₂p).1,
          ((hE2₁.2.2.2.2.2.1 a).2.2.1 z₂ hU₁p).2.2.2]
      rw [← hg1, hg_eq, hg0]
    exact fun p hp => hH₁_an.eqOn_of_preconnected_of_eventuallyEq hH₂_an hD_preconn h0_mem hev_H hp
  exact ⟨ρ₀, hρ₀_pos, hρ₀_le, hh_eq, hE_eq, hH_eq⟩

private theorem qcr_bg_and_quotient_coincide
    (hBg : T_7_1_ordinary_background_einstein)
    (hRadUniq : T_8_2_curved_alpha_submersion_core_v1)
    {Λ : ℂ}
    {h₁ : MetricField} {ρ₁ R₀₁ r₁ ε₁ : ℝ} {E₁ : Point → Matrix Index Index ℂ}
    {U₁ : Bool → Set (Fin 3 → ℂ)} {O₁ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₁ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₁ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₁ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    {lam₁ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {aK₁ : Bool → (Fin 3 → ℂ) → ℂ}
    {τ₁ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β₁ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {κ₁ : Bool → ℂ → Bool → ℂ}
    {h₂ : MetricField} {ρ₂ R₀₂ r₂ ε₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ}
    {U₂ : Bool → Set (Fin 3 → ℂ)} {O₂ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₂ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₂ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₂ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    {lam₂ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {aK₂ : Bool → (Fin 3 → ℂ) → ℂ}
    {τ₂ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β₂ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {κ₂ : Bool → ℂ → Bool → ℂ}
    (hh₁ : IsMarkedNormalEinsteinOn Λ h₁ ρ₁) (hE₁ : IsRadialFrameOn h₁ ρ₁ E₁) (hR₀₁ : R₀₁ ≤ ρ₁)
    (hh₂ : IsMarkedNormalEinsteinOn Λ h₂ ρ₂) (hE₂ : IsRadialFrameOn h₂ ρ₂ E₂) (hR₀₂ : R₀₂ ≤ ρ₂)
    (hE2₁ : IsE2ShortLeafData h₁ E₁ R₀₁ r₁ ε₁ U₁ O₁ φ₁ H₁ Γ₁)
    (hE2₂ : IsE2ShortLeafData h₂ E₂ R₀₂ r₂ ε₂ U₂ O₂ φ₂ H₂ Γ₂)
    (hLam₁ : ∀ a b, ∀ z ∈ O₁ a b, lam₁ a b z = e1TwoChartBundleTrans h₁ E₁ φ₁ Γ₁ a b z)
    (hLam₂ : ∀ a b, ∀ z ∈ O₂ a b, lam₂ a b z = e1TwoChartBundleTrans h₂ E₂ φ₂ Γ₂ a b z)
    (hτ₁ : ∀ a, ∀ z ∈ U₁ a, ∀ W : Point × ℂ,
      alphaThetaForm h₁ E₁ a (e1AlphaSection a z) W =
        τ₁ a z (fderiv ℂ (H₁ a) (e1AlphaSection a z) W))
    (hτ₂ : ∀ a, ∀ z ∈ U₂ a, ∀ W : Point × ℂ,
      alphaThetaForm h₂ E₂ a (e1AlphaSection a z) W =
        τ₂ a z (fderiv ℂ (H₂ a) (e1AlphaSection a z) W))
    (hObj₁ : IsOrdinaryObject Λ U₁ O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ β₁ κ₁)
    (hObj₂ : IsOrdinaryObject Λ U₂ O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ β₂ κ₂)
    (hPhys₁ : IsOrdinaryPhysicalScale O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ h₁)
    (hPhys₂ : IsOrdinaryPhysicalScale O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ h₂)
    (hPlus : germPlusRecord Λ h₁ = germPlusRecord Λ h₂) :
    ∃ (ρ₀ R₀₀ r₀ ε₀ : ℝ) (U₀ : Bool → Set (Fin 3 → ℂ)) (O₀ : Bool → Bool → Set (Fin 3 → ℂ)),
      0 < ρ₀ ∧ ρ₀ ≤ min R₀₁ R₀₂ ∧
      R₀₀ ≤ ρ₀ ∧ R₀₀ ≤ min R₀₁ R₀₂ ∧ r₀ ≤ min r₁ r₂ ∧ ε₀ ≤ min ε₁ ε₂ ∧
      (∀ x ∈ ball (0 : Point) ρ₀, h₁ x = h₂ x ∧ E₁ x = E₂ x) ∧
      (∀ a, ∀ p ∈ ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2, H₁ a p = H₂ a p) ∧
      (∀ a, U₀ a ⊆ U₁ a ∧ U₀ a ⊆ U₂ a) ∧
      (∀ a b, O₀ a b ⊆ O₁ a b ∧ O₀ a b ⊆ O₂ a b) ∧
      (∀ a b, O₀ a b = {z ∈ O₁ a b ∩ O₂ a b | z ∈ U₀ a ∧ φ₁ a b z ∈ U₀ b}) ∧
      IsE2ShortLeafData h₁ E₁ R₀₀ r₀ ε₀ U₀ O₀ φ₁ H₁ Γ₁ ∧
      (∀ a, ∀ z ∈ U₀ a, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₀), Γ₁ a lam z = Γ₂ a lam z) ∧
      (∀ a b, ∀ z ∈ O₀ a b, φ₁ a b z = φ₂ a b z ∧ lam₁ a b z = lam₂ a b z) ∧
      (∀ a, ∀ z ∈ U₀ a, τ₁ a z = τ₂ a z) ∧
      (∀ x ∈ ball (0 : Point) ε₀, ∀ B,
        e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₂ false true) x B =
          e1CurvedContour2Chart h₂ E₂ H₂ Γ₂ (β₂ false true) x B) := by
  classical
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_le, hh_eq, hE_eq, hH_eq⟩ :=
    qcr_bg_metric_and_H_coincide hBg hRadUniq hh₁ hE₁ hR₀₁ hh₂ hE₂ hR₀₂ hE2₁ hE2₂
      hObj₁ hObj₂ hPhys₁ hPhys₂ hPlus
  have hloc_all := qcr_local_fields_eq hh_eq hE_eq
  have hr₁_pos : 0 < r₁ := lt_trans hE2₁.2.1 hE2₁.2.2.1
  have hr₂_pos : 0 < r₂ := lt_trans hE2₂.2.1 hE2₂.2.2.1
  let R₀₀ : ℝ := ρ₀
  have hR₀₀_pos : 0 < R₀₀ := hρ₀_pos
  have hFlat₀ : HasFlatCommutingAlpha h₁ E₁ R₀₀ :=
    ⟨hR₀₀_pos, fun a p hp1 hp2 => hE2₁.1.2 a p
      (ball_subset_ball (hρ₀_le.trans (min_le_left _ _)) hp1) hp2⟩
  have hMα_exists : ∃ Mα : ℝ, 0 ≤ Mα ∧
      ∀ (a : Bool) (A : SpinIndex) (p : Point × ℂ),
        p ∈ closedBall (0 : Point) (R₀₀ / 2) ×ˢ closedBall (0 : ℂ) 2 →
          ‖(e1AlphaFieldNorm h₁ E₁ a A p).1‖ ≤ Mα := by
    let Kp : Set (Point × ℂ) := closedBall (0 : Point) (R₀₀ / 2) ×ˢ closedBall (0 : ℂ) 2
    have hKp_comp : IsCompact Kp := (isCompact_closedBall 0 _).prod (isCompact_closedBall 0 2)
    have hKp_sub : Kp ⊆ ball (0 : Point) R₀₀ ×ˢ ball (0 : ℂ) 4 := by
      rintro ⟨x, ζ⟩ ⟨hx, hζ⟩
      rw [mem_closedBall_zero_iff] at hx hζ
      exact ⟨by rw [mem_ball_zero_iff]; linarith, by rw [mem_ball_zero_iff]; linarith⟩
    have hfor : ∀ a A, ∃ C : ℝ, ∀ p ∈ Kp, ‖(e1AlphaFieldNorm h₁ E₁ a A p).1‖ ≤ C := by
      intro a A
      have hcont : ContinuousOn (fun p : Point × ℂ => (e1AlphaFieldNorm h₁ E₁ a A p).1) Kp :=
        fun p hp => (continuous_fst.continuousAt.comp
          ((hFlat₀.2 a p (hKp_sub hp).1 (hKp_sub hp).2).2.1 A).1.continuousAt).continuousWithinAt
      exact hKp_comp.exists_bound_of_continuousOn hcont
    obtain ⟨C00, hC00⟩ := hfor false 0
    obtain ⟨C01, hC01⟩ := hfor false 1
    obtain ⟨C10, hC10⟩ := hfor true 0
    obtain ⟨C11, hC11⟩ := hfor true 1
    let Mα := max 0 (max (max C00 C01) (max C10 C11))
    refine ⟨Mα, le_max_left _ _, fun a A p hp => ?_⟩
    cases a <;> fin_cases A
    · exact (hC00 p hp).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hC01 p hp).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (hC10 p hp).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hC11 p hp).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨Mα, hMα_nonneg, hMα_bound⟩ := hMα_exists
  let r_cap : ℝ := min (min r₁ r₂) (R₀₀ / 2)
  have hrcap_pos : 0 < r_cap := lt_min (lt_min hr₁_pos hr₂_pos) (half_pos hR₀₀_pos)
  let r₀ : ℝ := min (r_cap / 4) (r_cap / (16 * Mα + 16))
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (div_pos hrcap_pos (by linarith))
  have hr₀_le_rcap4 : r₀ ≤ r_cap / 4 := min_le_left _ _
  have hr₀_mvt : 4 * Mα * r₀ < r_cap / 4 := by
    have hle : r₀ ≤ r_cap / (16 * Mα + 16) := min_le_right _ _
    have h1 : (16 * Mα + 16) * r₀ ≤ r_cap := by
      have h2 := mul_le_mul_of_nonneg_left hle (show 0 ≤ 16 * Mα + 16 by linarith)
      have hpos : (16 * Mα + 16) ≠ 0 := by linarith
      rwa [mul_div_cancel₀ _ hpos] at h2
    linarith
  have hr₀_le_rmin : r₀ ≤ min r₁ r₂ :=
    le_trans hr₀_le_rcap4 (by linarith [min_le_left (min r₁ r₂) (R₀₀ / 2)])
  have h2r₀_lt_R₀₀ : 2 * r₀ < R₀₀ := by
    have h1 : r_cap ≤ R₀₀ / 2 := min_le_right _ _
    linarith
  let ε₀ : ℝ := min (min ε₁ ε₂) (min (r₀ / 4) (r₀ / (8 * Mα + 8)))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min hE2₁.2.1 hE2₂.2.1) (lt_min (by positivity) (div_pos hr₀_pos (by linarith)))
  have hε₀_le_emin : ε₀ ≤ min ε₁ ε₂ := min_le_left _ _
  have hε₀_lt_r₀ : ε₀ < r₀ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hε₀_mvt : 2 * Mα * ε₀ < r₀ / 4 := by
    have hle : ε₀ ≤ r₀ / (8 * Mα + 8) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : (8 * Mα + 8) * ε₀ ≤ r₀ := by
      have h2 := mul_le_mul_of_nonneg_left hle (show 0 ≤ 8 * Mα + 8 by linarith)
      have hpos : (8 * Mα + 8) ≠ 0 := by linarith
      rwa [mul_div_cancel₀ _ hpos] at h2
    linarith
  let U₀ : Bool → Set (Fin 3 → ℂ) := fun a =>
    {z | z ∈ U₁ a ∧ z ∈ U₂ a ∧ ‖(e1AlphaSection a z).1‖ < r₀}
  have hU₀_open : ∀ a, IsOpen (U₀ a) := by
    intro a
    have hcont : Continuous (fun z : Fin 3 → ℂ => ‖(e1AlphaSection a z).1‖) :=
      (continuous_fst.comp (qcr_e1AlphaSection_cont a)).norm
    exact (hE2₁.2.2.2.2.1.1 a).inter ((hE2₂.2.2.2.2.1.1 a).inter (isOpen_Iio.preimage hcont))
  have hboot_fwd : ∀ (a : Bool) (z : Fin 3 → ℂ) (lam : Fin 2 → ℂ),
      z ∈ U₀ a → lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₀) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (Γ₁ a ((s : ℂ) • lam) z).1 ∈ ball (0 : Point) r_cap ∧
        (Γ₂ a ((s : ℂ) • lam) z).1 ∈ ball (0 : Point) r_cap := by
    have hboot_one : ∀ (h : MetricField) (E : Point → Matrix Index Index ℂ)
        (R₀ r ε : ℝ) (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
        (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
        (H : Bool → Point × ℂ → Fin 3 → ℂ)
        (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ),
        IsE2ShortLeafData h E R₀ r ε U O φ H Γ →
        r₀ ≤ r →
        (∀ a A p, p ∈ closedBall (0 : Point) (R₀₀ / 2) ×ˢ closedBall (0 : ℂ) 2 →
          ‖(e1AlphaFieldNorm h E a A p).1‖ ≤ Mα) →
        ∀ (a : Bool) (z : Fin 3 → ℂ) (lam : Fin 2 → ℂ),
          z ∈ U a → ‖(e1AlphaSection a z).1‖ < r₀ → lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₀) →
          ∀ s ∈ Set.Icc (0 : ℝ) 1, (Γ a ((s : ℂ) • lam) z).1 ∈ ball (0 : Point) r_cap := by
      intro h E R₀ r ε U O φ H Γ hE2 hr₀_r hM a z lam hzU hz0 hlam
      let γ : ℝ → Point := fun t => (Γ a ((t : ℂ) • lam) z).1
      have hlam_norm : ‖lam‖ < 2 * r₀ := mem_ball_zero_iff.mp hlam
      have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
        intro t ht
        have htl : (t : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
          rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          have : t * ‖lam‖ ≤ 1 * ‖lam‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          linarith
        have hΓ_c : ContinuousAt (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2) (((t : ℂ) • lam), z) :=
          ((hE2.2.2.2.2.2.1 a).1 (((t : ℂ) • lam), z) ⟨htl, hzU⟩).continuousAt
        have hline : ContinuousAt (fun τ : ℝ => (((τ : ℂ) • lam), z)) t :=
          ((Complex.continuous_ofReal.continuousAt.smul continuousAt_const).prodMk continuousAt_const)
        exact (ContinuousAt.comp (g := Prod.fst) continuous_fst.continuousAt
          (ContinuousAt.comp (g := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ a q.1 q.2)
            (f := fun τ : ℝ => (((τ : ℂ) • lam), z)) hΓ_c hline)).continuousWithinAt
      have hγ0 : ‖γ 0‖ < r₀ := by
        change ‖(Γ a ((0 : ℂ) • lam) z).1‖ < r₀
        rw [zero_smul, ((hE2.2.2.2.2.2.1 a).2.2.1 z hzU).1]; exact hz0
      by_contra hbad
      push Not at hbad
      obtain ⟨s₁, hs₁_icc, hs₁_ge⟩ := hbad
      rw [mem_ball_zero_iff, not_lt] at hs₁_ge
      let Sbad : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | r_cap / 2 ≤ ‖γ t‖}
      have hS_ne : Sbad.Nonempty := ⟨s₁, hs₁_icc, by linarith⟩
      have hS_bdd : BddBelow Sbad := ⟨0, fun t ht => ht.1.1⟩
      have hS_closed : IsClosed Sbad := by
        have heq : Sbad = Set.Icc (0 : ℝ) 1 ∩ (fun t => ‖γ t‖) ⁻¹' Set.Ici (r_cap / 2) := rfl
        rw [heq]
        exact hγ_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      let sstar : ℝ := sInf Sbad
      have hsstar_mem : sstar ∈ Sbad := hS_closed.csInf_mem hS_ne hS_bdd
      have hle_on : ∀ t ∈ Set.Icc (0 : ℝ) sstar, ‖γ t‖ ≤ r_cap / 2 := by
        intro t ht
        by_cases hlt : t < sstar
        · by_contra hgt
          push Not at hgt
          have ht_bad : t ∈ Sbad := ⟨⟨ht.1, (le_of_lt hlt).trans hsstar_mem.1.2⟩, le_of_lt hgt⟩
          exact not_lt.mpr (csInf_le hS_bdd ht_bad) hlt
        · have heq : t = sstar := le_antisymm ht.2 (not_lt.mp hlt)
          subst heq
          by_contra hgt
          push Not at hgt
          have hs_pos : 0 < sstar := by
            by_contra h0
            have h0eq : sstar = 0 := le_antisymm (not_lt.mp h0) hsstar_mem.1.1
            rw [h0eq] at hgt; linarith [hr₀_le_rcap4]
          have hmem_gt : {u | r_cap / 2 < ‖γ u‖} ∈ 𝓝[Set.Icc (0 : ℝ) 1] sstar :=
            (hγ_cont.norm sstar hsstar_mem.1).eventually (isOpen_Ioi.mem_nhds hgt)
          obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hmem_gt
          let u := max 0 (sstar - δ' / 2)
          have hu_lt : u < sstar := max_lt hs_pos (by linarith)
          have hu_icc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, (le_of_lt hu_lt).trans hsstar_mem.1.2⟩
          have hu_dist : dist u sstar < δ' := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt), neg_sub]
            have : sstar - δ' / 2 ≤ u := le_max_right _ _
            linarith
          have hu_gt : r_cap / 2 < ‖γ u‖ := hδ' ⟨mem_ball.mpr hu_dist, hu_icc⟩
          exact not_lt.mpr (csInf_le hS_bdd ⟨hu_icc, le_of_lt hu_gt⟩) hu_lt
      have hderiv_le : ∀ t ∈ Set.Icc (0 : ℝ) sstar, DifferentiableAt ℝ γ t ∧ ‖deriv γ t‖ ≤ 2 * Mα * ‖lam‖ := by
        intro t ht
        have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hsstar_mem.1.2⟩
        have htl : (t : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
          rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_icc.1]
          have : t * ‖lam‖ ≤ 1 * ‖lam‖ := mul_le_mul_of_nonneg_right ht_icc.2 (norm_nonneg _)
          linarith
        set pt := Γ a ((t : ℂ) • lam) z
        have hpt_Kp : pt ∈ closedBall (0 : Point) (R₀₀ / 2) ×ˢ closedBall (0 : ℂ) 2 := by
          refine ⟨mem_closedBall_zero_iff.mpr ?_, ball_subset_closedBall
            ((hE2.2.2.2.2.2.1 a).2.2.2.1 z hzU ((t : ℂ) • lam) htl).2.1⟩
          have h1 := hle_on t ht
          have h2 : r_cap ≤ R₀₀ / 2 := min_le_right _ _
          linarith
        have hΓ_fd := ((hE2.2.2.2.2.2.1 a).2.2.2.1 z hzU ((t : ℂ) • lam) htl).2.2.2
        have hline : HasDerivAt (fun τ : ℝ => (τ : ℂ) • lam) lam t := by
          have heq : (fun τ : ℝ => (τ : ℂ) • lam) = fun τ : ℝ => τ • lam := by
            funext τ; ext A; simp [Complex.real_smul]
          rw [heq]; simpa using (hasDerivAt_id t).smul_const lam
        have hcomp := ((hasFDerivAt_fst.comp ((t : ℂ) • lam) hΓ_fd).restrictScalars ℝ).comp_hasDerivAt t hline
        have hγ_eq : γ = (Prod.fst ∘ fun mu => Γ a mu z) ∘ fun τ : ℝ => (τ : ℂ) • lam := rfl
        refine ⟨by rw [hγ_eq]; exact hcomp.differentiableAt, ?_⟩
        rw [hγ_eq, hcomp.deriv]
        change ‖lam 0 • (e1AlphaFieldNorm h E a 0 pt).1 + lam 1 • (e1AlphaFieldNorm h E a 1 pt).1‖ ≤
          2 * Mα * ‖lam‖
        calc
          ‖lam 0 • (e1AlphaFieldNorm h E a 0 pt).1 + lam 1 • (e1AlphaFieldNorm h E a 1 pt).1‖
              ≤ ‖lam 0 • (e1AlphaFieldNorm h E a 0 pt).1‖ + ‖lam 1 • (e1AlphaFieldNorm h E a 1 pt).1‖ :=
                norm_add_le _ _
          _ = ‖lam 0‖ * ‖(e1AlphaFieldNorm h E a 0 pt).1‖ + ‖lam 1‖ * ‖(e1AlphaFieldNorm h E a 1 pt).1‖ := by
                rw [norm_smul, norm_smul]
          _ ≤ ‖lam‖ * Mα + ‖lam‖ * Mα := by
                have h0 := mul_le_mul (norm_le_pi_norm lam 0) (hM a 0 pt hpt_Kp) (norm_nonneg _) (norm_nonneg _)
                have h1 := mul_le_mul (norm_le_pi_norm lam 1) (hM a 1 pt hpt_Kp) (norm_nonneg _) (norm_nonneg _)
                linarith
          _ = 2 * Mα * ‖lam‖ := by ring
      have hmvt : ‖γ sstar - γ 0‖ ≤ (2 * Mα * ‖lam‖) * ‖sstar - 0‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => (hderiv_le t ht).1)
          (fun t ht => (hderiv_le t ht).2) (convex_Icc 0 sstar)
          ⟨le_refl 0, hsstar_mem.1.1⟩ ⟨hsstar_mem.1.1, le_refl sstar⟩
      have hss_norm : ‖sstar - 0‖ ≤ 1 := by
        rw [sub_zero, Real.norm_of_nonneg hsstar_mem.1.1]; exact hsstar_mem.1.2
      have hstep : ‖γ sstar - γ 0‖ ≤ 4 * Mα * r₀ := by
        have h1 : (2 * Mα * ‖lam‖) * ‖sstar - 0‖ ≤ (2 * Mα * ‖lam‖) * 1 :=
          mul_le_mul_of_nonneg_left hss_norm (by positivity)
        have h2 : 2 * Mα * ‖lam‖ ≤ 2 * Mα * (2 * r₀) :=
          mul_le_mul_of_nonneg_left (le_of_lt hlam_norm) (by linarith)
        linarith
      have htri : ‖γ sstar‖ ≤ ‖γ 0‖ + ‖γ sstar - γ 0‖ := by
        calc ‖γ sstar‖ = ‖γ 0 + (γ sstar - γ 0)‖ := by rw [add_sub_cancel]
          _ ≤ ‖γ 0‖ + ‖γ sstar - γ 0‖ := norm_add_le _ _
      have hss_ge : r_cap / 2 ≤ ‖γ sstar‖ := hsstar_mem.2
      linarith [hss_ge, hγ0, hr₀_le_rcap4, hr₀_mvt, hstep, htri]
    intro a z lam hzU₀ hlam s hs
    have hM₂ : ∀ a A p, p ∈ closedBall (0 : Point) (R₀₀ / 2) ×ˢ closedBall (0 : ℂ) 2 →
        ‖(e1AlphaFieldNorm h₂ E₂ a A p).1‖ ≤ Mα := by
      intro a' A p hp
      have hp1 : p.1 ∈ ball (0 : Point) ρ₀ := by
        rw [mem_ball_zero_iff]; have := mem_closedBall_zero_iff.mp hp.1; linarith
      rw [← (hloc_all p.1 hp1).2.2.2.1 a' A p.2]
      exact hMα_bound a' A p hp
    exact ⟨hboot_one h₁ E₁ R₀₁ r₁ ε₁ U₁ O₁ φ₁ H₁ Γ₁ hE2₁ (hr₀_le_rmin.trans (min_le_left _ _))
        hMα_bound a z lam hzU₀.1 hzU₀.2.2 hlam s hs,
      hboot_one h₂ E₂ R₀₂ r₂ ε₂ U₂ O₂ φ₂ H₂ Γ₂ hE2₂ (hr₀_le_rmin.trans (min_le_right _ _))
        hM₂ a z lam hzU₀.2.1 hzU₀.2.2 hlam s hs⟩
  have hΓ_eq : ∀ a, ∀ z ∈ U₀ a, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₀), Γ₁ a lam z = Γ₂ a lam z := by
    intro a z hzU₀ lam hlam
    let g : ℝ → Fin 3 → ℂ := fun t => H₁ a (Γ₂ a ((t : ℂ) • lam) z)
    have hlam_r₂ : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₂) :=
      ball_subset_ball (by linarith [hr₀_le_rmin.trans (min_le_right _ _)]) hlam
    have hg_deriv0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
      intro t ht
      have htl : (t : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₂) := by
        rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        have hln := mem_ball_zero_iff.mp hlam_r₂
        have : t * ‖lam‖ ≤ 1 * ‖lam‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        linarith
      set q := Γ₂ a ((t : ℂ) • lam) z
      have hq1_cap : q.1 ∈ ball (0 : Point) r_cap := (hboot_fwd a z lam hzU₀ hlam t ht).2
      have hq1_r₁ : q.1 ∈ ball (0 : Point) r₁ :=
        ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hq1_cap
      have hq1_ρ₀ : q.1 ∈ ball (0 : Point) ρ₀ :=
        ball_subset_ball (le_trans (min_le_right _ _) (by linarith)) hq1_cap
      have hq2_2 : q.2 ∈ ball (0 : ℂ) 2 := ((hE2₂.2.2.2.2.2.1 a).2.2.2.1 z hzU₀.2.1 _ htl).2.1
      have hΓ_fd := ((hE2₂.2.2.2.2.2.1 a).2.2.2.1 z hzU₀.2.1 _ htl).2.2.2
      have hline : HasDerivAt (fun τ : ℝ => (τ : ℂ) • lam) lam t := by
        have heq : (fun τ : ℝ => (τ : ℂ) • lam) = fun τ : ℝ => τ • lam := by
          funext τ; ext A; simp [Complex.real_smul]
        rw [heq]; simpa using (hasDerivAt_id t).smul_const lam
      have hq_deriv : HasDerivAt (fun τ : ℝ => Γ₂ a ((τ : ℂ) • lam) z)
          (lam 0 • e1AlphaFieldNorm h₂ E₂ a 0 q + lam 1 • e1AlphaFieldNorm h₂ E₂ a 1 q) t := by
        have h1 := (hΓ_fd.restrictScalars ℝ).comp_hasDerivAt t hline
        exact h1.congr_deriv (by simp [q])
      have hH₁_fd : HasFDerivAt (H₁ a) (fderiv ℂ (H₁ a) q) q :=
        ((hE2₁.2.2.2.2.2.1 a).2.1 q ⟨hq1_r₁, hq2_2⟩).differentiableAt.hasFDerivAt
      have hcomp := (hH₁_fd.restrictScalars ℝ).comp_hasDerivAt t hq_deriv
      refine hcomp.congr_deriv ?_
      change fderiv ℂ (H₁ a) q (lam 0 • e1AlphaFieldNorm h₂ E₂ a 0 q +
        lam 1 • e1AlphaFieldNorm h₂ E₂ a 1 q) = 0
      rw [map_add, map_smul, map_smul,
        ← (hloc_all q.1 hq1_ρ₀).2.2.2.1 a 0 q.2, ← (hloc_all q.1 hq1_ρ₀).2.2.2.1 a 1 q.2,
        (hE2₁.2.2.2.2.2.1 a).2.2.2.2.1 q ⟨hq1_r₁, hq2_2⟩ 0,
        (hE2₁.2.2.2.2.2.1 a).2.2.2.2.1 q ⟨hq1_r₁, hq2_2⟩ 1]
      simp
    have hg_eq : g 1 = g 0 :=
      (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun t ht => (hg_deriv0 t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have h1 := (hg_deriv0 t ht).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
          rw [h1.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]; ext; simp)
        ⟨zero_le_one, le_refl 1⟩ ⟨le_refl 0, zero_le_one⟩
    have hH₁_p : H₁ a (Γ₂ a lam z) = z := by
      have hg1 : g 1 = H₁ a (Γ₂ a lam z) := by dsimp only [g]; rw [Complex.ofReal_one, one_smul]
      have hg0 : g 0 = z := by
        dsimp only [g]; rw [Complex.ofReal_zero, zero_smul,
          ((hE2₂.2.2.2.2.2.1 a).2.2.1 z hzU₀.2.1).1, ((hE2₁.2.2.2.2.2.1 a).2.2.1 z hzU₀.1).2.2.2]
      rw [← hg1, hg_eq, hg0]
    have hp1_r₁ : (Γ₂ a lam z).1 ∈ ball (0 : Point) r₁ := by
      have h1 := (hboot_fwd a z lam hzU₀ hlam 1 ⟨zero_le_one, le_refl 1⟩).2
      rw [Complex.ofReal_one, one_smul] at h1
      exact ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) h1
    have hp2_2 : (Γ₂ a lam z).2 ∈ ball (0 : ℂ) 2 := ((hE2₂.2.2.2.2.2.1 a).2.2.2.1 z hzU₀.2.1 lam hlam_r₂).2.1
    have hfree : e1AlphaFree a (Γ₂ a lam z).1 = lam :=
      ((hE2₂.2.2.2.2.2.1 a).2.2.2.1 z hzU₀.2.1 lam hlam_r₂).2.2.1
    have hinv := ((hE2₁.2.2.2.2.2.1 a).2.2.2.2.2 (Γ₂ a lam z) ⟨hp1_r₁, hp2_2⟩
      (by rw [hH₁_p]; exact hzU₀.1)).2
    rwa [hfree, hH₁_p] at hinv
  have hboot_bwd : ∀ (a : Bool) (x : Point) (ζ : ℂ),
      x ∈ ball (0 : Point) ε₀ → ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) →
      H₁ a (x, ζ) ∈ U₀ a ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (Γ₁ a ((s : ℂ) • e1AlphaFree a x) (H₁ a (x, ζ))).1 ∈ ball (0 : Point) r₀ ∧
        (Γ₁ a ((s : ℂ) • e1AlphaFree a x) (H₁ a (x, ζ))).2 ∈ ball (0 : ℂ) 2 := by
    intro a x ζ hx hζ
    have hx₁ : x ∈ ball (0 : Point) ε₁ := ball_subset_ball (hε₀_le_emin.trans (min_le_left _ _)) hx
    have hx₂ : x ∈ ball (0 : Point) ε₂ := ball_subset_ball (hε₀_le_emin.trans (min_le_right _ _)) hx
    have hH₁_U₁ : H₁ a (x, ζ) ∈ U₁ a := (hE2₁.2.2.2.2.2.2.2.2.1 a x hx₁ ζ hζ).1
    have hH₁_U₂ : H₁ a (x, ζ) ∈ U₂ a := by
      have hx_rmin : x ∈ ball (0 : Point) (min r₁ r₂) :=
        ball_subset_ball (le_min (hε₀_le_emin.trans ((min_le_left _ _).trans (le_of_lt hE2₁.2.2.1)))
          (hε₀_le_emin.trans ((min_le_right _ _).trans (le_of_lt hE2₂.2.2.1)))) hx
      rw [hH_eq a (x, ζ) ⟨hx_rmin, ball_subset_ball (by norm_num) hζ⟩]
      exact (hE2₂.2.2.2.2.2.2.2.2.1 a x hx₂ ζ hζ).1
    set z := H₁ a (x, ζ)
    set v := e1AlphaFree a x
    have hv_norm : ‖v‖ < ε₀ := lt_of_le_of_lt (qcr_e1AlphaFree_norm_le a x) (mem_ball_zero_iff.mp hx)
    have hseg₁ := (hE2₁.2.2.2.2.2.2.2.2.1 a x hx₁ ζ hζ).2
    let γ : ℝ → Point := fun t => (Γ₁ a ((t : ℂ) • v) z).1
    have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
      intro t ht
      have htl : (t : ℂ) • v ∈ ball (0 : Fin 2 → ℂ) (2 * r₁) := by
        rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        have : t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        linarith [hε₀_lt_r₀, hr₀_le_rmin.trans (min_le_left _ _)]
      have hΓ_c : ContinuousAt (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ₁ a q.1 q.2) (((t : ℂ) • v), z) :=
        ((hE2₁.2.2.2.2.2.1 a).1 (((t : ℂ) • v), z) ⟨htl, hH₁_U₁⟩).continuousAt
      have hline : ContinuousAt (fun τ : ℝ => (((τ : ℂ) • v), z)) t :=
        ((Complex.continuous_ofReal.continuousAt.smul continuousAt_const).prodMk continuousAt_const)
      exact (ContinuousAt.comp (g := Prod.fst) continuous_fst.continuousAt
        (ContinuousAt.comp (g := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ₁ a q.1 q.2)
          (f := fun τ : ℝ => (((τ : ℂ) • v), z)) hΓ_c hline)).continuousWithinAt
    have hγ1 : γ 1 = x := by
      change (Γ₁ a ((1 : ℂ) • v) z).1 = x
      rw [one_smul]
      have hx_r₁ : x ∈ ball (0 : Point) r₁ := ball_subset_ball (le_of_lt hE2₁.2.2.1) hx₁
      have h := ((hE2₁.2.2.2.2.2.1 a).2.2.2.2.2 (x, ζ) ⟨hx_r₁, ball_subset_ball (by norm_num) hζ⟩ hH₁_U₁).2
      exact congrArg Prod.fst h
    have hstay : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖γ s‖ < r₀ := by
      by_contra hbad
      push Not at hbad
      obtain ⟨s₁, hs₁_icc, hs₁_ge⟩ := hbad
      let Sbad : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | r₀ / 2 ≤ ‖γ t‖}
      have hS_ne : Sbad.Nonempty := ⟨s₁, hs₁_icc, by linarith⟩
      have hS_bdd : BddAbove Sbad := ⟨1, fun t ht => ht.1.2⟩
      have hS_closed : IsClosed Sbad := by
        have heq : Sbad = Set.Icc (0 : ℝ) 1 ∩ (fun t => ‖γ t‖) ⁻¹' Set.Ici (r₀ / 2) := rfl
        rw [heq]
        exact hγ_cont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      let sstar : ℝ := sSup Sbad
      have hsstar_mem : sstar ∈ Sbad := hS_closed.csSup_mem hS_ne hS_bdd
      have hle_on : ∀ t ∈ Set.Icc sstar 1, ‖γ t‖ ≤ r₀ / 2 := by
        intro t ht
        by_cases hgt : sstar < t
        · by_contra hbadt
          push Not at hbadt
          have ht_bad : t ∈ Sbad := ⟨⟨hsstar_mem.1.1.trans (le_of_lt hgt), ht.2⟩, le_of_lt hbadt⟩
          exact not_lt.mpr (le_csSup hS_bdd ht_bad) hgt
        · have heq : t = sstar := le_antisymm (not_lt.mp hgt) ht.1
          subst heq
          by_contra hbadt
          push Not at hbadt
          have hs_lt1 : sstar < 1 := by
            by_contra hge1
            have h1eq : sstar = 1 := le_antisymm hsstar_mem.1.2 (not_lt.mp hge1)
            rw [h1eq, hγ1] at hbadt
            have hx_lt : ‖x‖ < ε₀ := mem_ball_zero_iff.mp hx
            have hε_le : ε₀ ≤ r₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
            linarith
          have hmem_gt : {u | r₀ / 2 < ‖γ u‖} ∈ 𝓝[Set.Icc (0 : ℝ) 1] sstar :=
            (hγ_cont.norm sstar hsstar_mem.1).eventually (isOpen_Ioi.mem_nhds hbadt)
          obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hmem_gt
          let u := min 1 (sstar + δ' / 2)
          have hu_gt : sstar < u := lt_min hs_lt1 (by linarith)
          have hu_icc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hsstar_mem.1.1.trans (le_of_lt hu_gt), min_le_left _ _⟩
          have hu_dist : dist u sstar < δ' := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
            have : u ≤ sstar + δ' / 2 := min_le_right _ _
            linarith
          have hu_gt_val : r₀ / 2 < ‖γ u‖ := hδ' ⟨mem_ball.mpr hu_dist, hu_icc⟩
          exact not_lt.mpr (le_csSup hS_bdd ⟨hu_icc, le_of_lt hu_gt_val⟩) hu_gt
      have hderiv_le : ∀ t ∈ Set.Icc sstar 1, DifferentiableAt ℝ γ t ∧ ‖deriv γ t‖ ≤ 2 * Mα * ‖v‖ := by
        intro t ht
        have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hsstar_mem.1.1.trans ht.1, ht.2⟩
        have htl : (t : ℂ) • v ∈ ball (0 : Fin 2 → ℂ) (2 * r₁) := by
          rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_icc.1]
          have : t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht_icc.2 (norm_nonneg _)
          linarith [hε₀_lt_r₀, hr₀_le_rmin.trans (min_le_left _ _)]
        set pt := Γ₁ a ((t : ℂ) • v) z
        have hpt_Kp : pt ∈ closedBall (0 : Point) (R₀₀ / 2) ×ˢ closedBall (0 : ℂ) 2 := by
          refine ⟨mem_closedBall_zero_iff.mpr ?_, ball_subset_closedBall (hseg₁ t ht_icc).2⟩
          have h1 := hle_on t ht
          have h2 : r_cap ≤ R₀₀ / 2 := min_le_right _ _
          linarith [hr₀_le_rcap4]
        have hΓ_fd := ((hE2₁.2.2.2.2.2.1 a).2.2.2.1 z hH₁_U₁ ((t : ℂ) • v) htl).2.2.2
        have hline : HasDerivAt (fun τ : ℝ => (τ : ℂ) • v) v t := by
          have heq : (fun τ : ℝ => (τ : ℂ) • v) = fun τ : ℝ => τ • v := by
            funext τ; ext A; simp [Complex.real_smul]
          rw [heq]; simpa using (hasDerivAt_id t).smul_const v
        have hcomp := ((hasFDerivAt_fst.comp ((t : ℂ) • v) hΓ_fd).restrictScalars ℝ).comp_hasDerivAt t hline
        have hγ_eq : γ = (Prod.fst ∘ fun mu => Γ₁ a mu z) ∘ fun τ : ℝ => (τ : ℂ) • v := rfl
        refine ⟨by rw [hγ_eq]; exact hcomp.differentiableAt, ?_⟩
        rw [hγ_eq, hcomp.deriv]
        change ‖v 0 • (e1AlphaFieldNorm h₁ E₁ a 0 pt).1 + v 1 • (e1AlphaFieldNorm h₁ E₁ a 1 pt).1‖ ≤
          2 * Mα * ‖v‖
        calc
          ‖v 0 • (e1AlphaFieldNorm h₁ E₁ a 0 pt).1 + v 1 • (e1AlphaFieldNorm h₁ E₁ a 1 pt).1‖
              ≤ ‖v 0 • (e1AlphaFieldNorm h₁ E₁ a 0 pt).1‖ + ‖v 1 • (e1AlphaFieldNorm h₁ E₁ a 1 pt).1‖ :=
                norm_add_le _ _
          _ = ‖v 0‖ * ‖(e1AlphaFieldNorm h₁ E₁ a 0 pt).1‖ + ‖v 1‖ * ‖(e1AlphaFieldNorm h₁ E₁ a 1 pt).1‖ := by
                rw [norm_smul, norm_smul]
          _ ≤ ‖v‖ * Mα + ‖v‖ * Mα := by
                have h0 := mul_le_mul (norm_le_pi_norm v 0) (hMα_bound a 0 pt hpt_Kp) (norm_nonneg _) (norm_nonneg _)
                have h1 := mul_le_mul (norm_le_pi_norm v 1) (hMα_bound a 1 pt hpt_Kp) (norm_nonneg _) (norm_nonneg _)
                linarith
          _ = 2 * Mα * ‖v‖ := by ring
      have hmvt : ‖γ 1 - γ sstar‖ ≤ (2 * Mα * ‖v‖) * ‖1 - sstar‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le (fun t ht => (hderiv_le t ht).1)
          (fun t ht => (hderiv_le t ht).2) (convex_Icc sstar 1)
          ⟨le_refl sstar, hsstar_mem.1.2⟩ ⟨hsstar_mem.1.2, le_refl 1⟩
      have hss_norm : ‖1 - sstar‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr hsstar_mem.1.2)]; linarith [hsstar_mem.1.1]
      have hstep : ‖γ 1 - γ sstar‖ ≤ 2 * Mα * ε₀ := by
        have h1 : (2 * Mα * ‖v‖) * ‖1 - sstar‖ ≤ (2 * Mα * ‖v‖) * 1 :=
          mul_le_mul_of_nonneg_left hss_norm (by positivity)
        have h2 : 2 * Mα * ‖v‖ ≤ 2 * Mα * ε₀ :=
          mul_le_mul_of_nonneg_left (le_of_lt hv_norm) (by linarith)
        linarith
      have htri : ‖γ sstar‖ ≤ ‖γ 1‖ + ‖γ 1 - γ sstar‖ := by
        calc ‖γ sstar‖ = ‖γ 1 - (γ 1 - γ sstar)‖ := by abel_nf
          _ ≤ ‖γ 1‖ + ‖γ 1 - γ sstar‖ := norm_sub_le _ _
      rw [hγ1] at htri hstep
      have hx_lt : ‖x‖ < ε₀ := mem_ball_zero_iff.mp hx
      have hε_le : ε₀ ≤ r₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hss_ge : r₀ / 2 ≤ ‖γ sstar‖ := hsstar_mem.2
      linarith [hss_ge, hε₀_mvt, htri, hstep, hx_lt, hε_le]
    refine ⟨⟨hH₁_U₁, hH₁_U₂, ?_⟩, fun s hs => ⟨mem_ball_zero_iff.mpr (hstay s hs), (hseg₁ s hs).2⟩⟩
    have h0 := hstay 0 ⟨le_refl 0, zero_le_one⟩
    change ‖(Γ₁ a ((0 : ℂ) • v) z).1‖ < r₀ at h0
    rwa [zero_smul, ((hE2₁.2.2.2.2.2.1 a).2.2.1 z hH₁_U₁).1] at h0
  let O₀ : Bool → Bool → Set (Fin 3 → ℂ) := fun a b =>
    {z | z ∈ O₁ a b ∧ z ∈ O₂ a b ∧ z ∈ U₀ a ∧ φ₁ a b z ∈ U₀ b}
  have hφ_eq : ∀ a b, ∀ z ∈ O₀ a b, φ₁ a b z = φ₂ a b z := by
    intro a b z hz
    by_cases hab : a = b
    · subst hab
      rw [(hE2₁.2.2.2.2.1.2.2.1 a).2 z hz.2.2.1.1, (hE2₂.2.2.2.2.1.2.2.1 a).2 z hz.2.2.1.2.1]
    · have hb : b = !a := qcr_bool_ne hab
      subst hb
      have h1 := hE2₁.2.2.2.2.2.2.1 a z hz.1
      have h2 := hE2₂.2.2.2.2.2.2.1 a z hz.2.1
      rw [← h1.2.2, ← h2.2.2]
      exact hH_eq (!a) ((e1AlphaSection a z).1, (e1AlphaSection a z).2⁻¹)
        ⟨mem_ball_zero_iff.mpr (lt_of_lt_of_le hz.2.2.1.2.2 hr₀_le_rmin), h1.2.1⟩
  have hAtlas₀ : IsHoloAtlas 3 U₀ O₀ φ₁ := by
    have hA₁ := hE2₁.2.2.2.2.1
    have hA₂ := hE2₂.2.2.2.2.1
    refine ⟨hU₀_open, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b
      refine ⟨?_, fun _ hz => hz.2.2.1⟩
      have h1 : IsOpen {z ∈ O₁ a b | φ₁ a b z ∈ U₀ b} :=
        (hA₁.2.2.2.1 a b).continuousOn.isOpen_inter_preimage (hA₁.2.1 a b).1 (hU₀_open b)
      have heq : O₀ a b = ({z ∈ O₁ a b | φ₁ a b z ∈ U₀ b} ∩ O₂ a b) ∩ U₀ a := by
        ext z; simp only [O₀, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [heq]; exact (h1.inter (hA₂.2.1 a b).1).inter (hU₀_open a)
    · intro a
      refine ⟨?_, fun x hx => (hA₁.2.2.1 a).2 x hx.1⟩
      ext z; simp only [O₀, Set.mem_ofPred_eq]
      constructor
      · exact fun hz => hz.2.2.1
      · intro hz
        exact ⟨by rw [(hA₁.2.2.1 a).1]; exact hz.1, by rw [(hA₂.2.2.1 a).1]; exact hz.2.1,
          hz, by rw [(hA₁.2.2.1 a).2 z hz.1]; exact hz⟩
    · intro a b; exact (hA₁.2.2.2.1 a b).mono fun _ hz => hz.1
    · intro a b z hz
      refine ⟨hA₁.2.2.2.2.1 a b hz.1, by rw [hφ_eq a b z hz]; exact hA₂.2.2.2.2.1 a b hz.2.1,
        hz.2.2.2, by rw [hA₁.2.2.2.2.2.1 a b z hz.1]; exact hz.2.2.1⟩
    · intro a b z hz; exact hA₁.2.2.2.2.2.1 a b z hz.1
    · intro a b c z hab hbc
      have htr₁ := hA₁.2.2.2.2.2.2.1 a b c z hab.1 hbc.1
      have htr₂ := hA₂.2.2.2.2.2.2.1 a b c z hab.2.1 (by rw [← hφ_eq a b z hab]; exact hbc.2.1)
      exact ⟨⟨htr₁.1, htr₂.1, hab.2.2.1, by rw [← htr₁.2]; exact hbc.2.2.2⟩, htr₁.2⟩
    · intro a b x hx y hy ⟨s, hs, hsx, hsy⟩
      have hH₁ := hA₁.2.2.2.2.2.2.2 a b x hx.1 y hy.1 ⟨s, fun m => (hs m).1, hsx, hsy⟩
      have hH₂ := hA₂.2.2.2.2.2.2.2 a b x hx.2.1 y hy.2.1
        ⟨s, fun m => (hs m).2.1, hsx, by
          have heq : (fun m => φ₂ a b (s m)) = fun m => φ₁ a b (s m) :=
            funext fun m => (hφ_eq a b (s m) (hs m)).symm
          rw [heq]; exact hsy⟩
      exact ⟨⟨hH₁.1, hH₂.1, hx, by rw [hH₁.2]; exact hy⟩, hH₁.2⟩
  have hE2₀ : IsE2ShortLeafData h₁ E₁ R₀₀ r₀ ε₀ U₀ O₀ φ₁ H₁ Γ₁ := by
    refine ⟨hFlat₀, hε₀_pos, hε₀_lt_r₀, h2r₀_lt_R₀₀, hAtlas₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hE2₁.2.2.2.2.2.1 a).1.mono
          (Set.prod_mono (ball_subset_ball (by linarith [hr₀_le_rmin.trans (min_le_left _ _)]))
            fun _ hz => hz.1)
      · exact (hE2₁.2.2.2.2.2.1 a).2.1.mono
          (Set.prod_mono (ball_subset_ball (hr₀_le_rmin.trans (min_le_left _ _))) Subset.rfl)
      · intro z hz
        have h1 := (hE2₁.2.2.2.2.2.1 a).2.2.1 z hz.1
        exact ⟨h1.1, mem_ball_zero_iff.mpr hz.2.2, h1.2.2.1, h1.2.2.2⟩
      · intro z hz lam hlam
        have h1 := (hE2₁.2.2.2.2.2.1 a).2.2.2.1 z hz.1 lam
          (ball_subset_ball (by linarith [hr₀_le_rmin.trans (min_le_left _ _)]) hlam)
        have hcap := (hboot_fwd a z lam hz hlam 1 ⟨zero_le_one, le_refl 1⟩).1
        rw [Complex.ofReal_one, one_smul] at hcap
        exact ⟨ball_subset_ball (le_trans (min_le_right _ _) (by linarith)) hcap, h1.2⟩
      · intro p hp A
        exact (hE2₁.2.2.2.2.2.1 a).2.2.2.2.1 p
          ⟨ball_subset_ball (hr₀_le_rmin.trans (min_le_left _ _)) hp.1, hp.2⟩ A
      · intro p hp hHp
        have hp_r₁ : p.1 ∈ ball (0 : Point) r₁ :=
          ball_subset_ball (hr₀_le_rmin.trans (min_le_left _ _)) hp.1
        have h1 := (hE2₁.2.2.2.2.2.1 a).2.2.2.2.2 p ⟨hp_r₁, hp.2⟩ hHp.1
        exact ⟨mem_ball_zero_iff.mpr
          (lt_of_le_of_lt (qcr_e1AlphaFree_norm_le a p.1) (by linarith [mem_ball_zero_iff.mp hp.1])),
          h1.2⟩
    · intro a z hz; exact hE2₁.2.2.2.2.2.2.1 a z hz.1
    · intro x hx ζ hζ_lo hζ_hi
      have hζ0 : ζ ≠ 0 := by intro h0; rw [h0, norm_zero] at hζ_lo; norm_num at hζ_lo
      have hζinv_hi : ‖ζ⁻¹‖ < 4 / 3 := by
        rw [norm_inv]; have h1 := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) hζ_lo
        rwa [inv_inv] at h1
      have hx₁ : x ∈ ball (0 : Point) ε₁ := ball_subset_ball (hε₀_le_emin.trans (min_le_left _ _)) hx
      have hx₂ : x ∈ ball (0 : Point) ε₂ := ball_subset_ball (hε₀_le_emin.trans (min_le_right _ _)) hx
      have h1 := hE2₁.2.2.2.2.2.2.2.1 x hx₁ ζ hζ_lo hζ_hi
      have h2 := hE2₂.2.2.2.2.2.2.2.1 x hx₂ ζ hζ_lo hζ_hi
      have hF := hboot_bwd false x ζ hx (mem_ball_zero_iff.mpr hζ_hi)
      have hT := hboot_bwd true x ζ⁻¹ hx (mem_ball_zero_iff.mpr hζinv_hi)
      have hx_rmin : x ∈ ball (0 : Point) (min r₁ r₂) :=
        ball_subset_ball (le_min (hε₀_le_emin.trans ((min_le_left _ _).trans (le_of_lt hE2₁.2.2.1)))
          (hε₀_le_emin.trans ((min_le_right _ _).trans (le_of_lt hE2₂.2.2.1)))) hx
      have hH_eq_F : H₁ false (x, ζ) = H₂ false (x, ζ) :=
        hH_eq false (x, ζ) ⟨hx_rmin, by rw [mem_ball_zero_iff]; linarith⟩
      refine ⟨⟨h1.1, by rw [hH_eq_F]; exact h2.1, hF.1, by rw [← h1.2.1]; exact hT.1⟩,
        h1.2.1, fun s hs => ⟨(hF.2 s hs).1, (h1.2.2 s hs).2⟩⟩
    · exact fun a x hx ζ hζ => hboot_bwd a x ζ hx hζ
    · intro a ζ hζ
      have h1 := hE2₁.2.2.2.2.2.2.2.2.2.1 a ζ hζ
      have h2 := hE2₂.2.2.2.2.2.2.2.2.2.1 a ζ hζ
      exact ⟨h1.1, h1.2, h2.2, by rw [qcr_e1AlphaSection_zero_fst]; simpa using hr₀_pos⟩
    · intro ζ hζ_lo hζ_hi
      have h1 := hE2₁.2.2.2.2.2.2.2.2.2.2 ζ hζ_lo hζ_hi
      have h2 := hE2₂.2.2.2.2.2.2.2.2.2.2 ζ hζ_lo hζ_hi
      have hζinv_hi : ‖ζ⁻¹‖ < 4 / 3 := by
        rw [norm_inv]; have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) hζ_lo
        rwa [inv_inv] at h
      refine ⟨⟨h1.1, h2.1,
        ⟨(hE2₁.2.2.2.2.2.2.2.2.2.1 false ζ (mem_ball_zero_iff.mpr hζ_hi)).2,
         (hE2₂.2.2.2.2.2.2.2.2.2.1 false ζ (mem_ball_zero_iff.mpr hζ_hi)).2,
         by rw [qcr_e1AlphaSection_zero_fst]; simpa using hr₀_pos⟩,
        by rw [h1.2]; exact ⟨(hE2₁.2.2.2.2.2.2.2.2.2.1 true ζ⁻¹ (mem_ball_zero_iff.mpr hζinv_hi)).2,
         (hE2₂.2.2.2.2.2.2.2.2.2.1 true ζ⁻¹ (mem_ball_zero_iff.mpr hζinv_hi)).2,
         by rw [qcr_e1AlphaSection_zero_fst]; simpa using hr₀_pos⟩⟩, h1.2⟩
  have hPar1_eq : ∀ a, ∀ z ∈ U₀ a, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₀),
      e1ParallelFactor1 h₁ E₁ Γ₁ a lam z = e1ParallelFactor1 h₂ E₂ Γ₂ a lam z := by
    intro a z hz lam hlam
    unfold e1ParallelFactor1 e1ParallelLog
    congr 2
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hslam : (s : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₀) := by
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      have hln := mem_ball_zero_iff.mp hlam
      have : s * ‖lam‖ ≤ 1 * ‖lam‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      linarith
    have hΓs := hΓ_eq a z hz ((s : ℂ) • lam) hslam
    have hp1 : (Γ₁ a ((s : ℂ) • lam) z).1 ∈ ball (0 : Point) ρ₀ :=
      ball_subset_ball (le_trans (min_le_right _ _) (by linarith)) (hboot_fwd a z lam hz hlam s hs).1
    rw [← hΓs, (hloc_all _ hp1).2.2.2.2.1 a 0 _, (hloc_all _ hp1).2.2.2.2.1 a 1 _]
  have hLam_eq : ∀ a b, ∀ z ∈ O₀ a b, lam₁ a b z = lam₂ a b z := by
    have hFT : ∀ z ∈ O₀ false true,
        e1QuotientLineTrans h₁ E₁ φ₁ Γ₁ z = e1QuotientLineTrans h₂ E₂ φ₂ Γ₂ z := by
      intro z hz
      unfold e1QuotientLineTrans
      rw [← hφ_eq false true z hz]
      have hlam_mem : ![z 0, z 1] ∈ ball (0 : Fin 2 → ℂ) (2 * r₀) := by
        rw [mem_ball_zero_iff]
        have heq : ![z 0, z 1] = e1AlphaFree true (e1AlphaSection false z).1 := by
          ext A; fin_cases A <;> simp [e1AlphaFree, e1AlphaU, e1AlphaSection, e1AlphaMkPoint]
        rw [heq]
        exact lt_of_le_of_lt (qcr_e1AlphaFree_norm_le true _) (by linarith [hz.2.2.1.2.2])
      rw [hPar1_eq true (φ₁ false true z) hz.2.2.2 ![z 0, z 1] hlam_mem]
    intro a b z hz
    rw [hLam₁ a b z hz.1, hLam₂ a b z hz.2.1]
    cases a <;> cases b
    · simp [e1TwoChartBundleTrans]
    · simp only [e1TwoChartBundleTrans, Bool.false_eq_true, ↓reduceIte]; exact hFT z hz
    · simp only [e1TwoChartBundleTrans, Bool.true_eq_false, ↓reduceIte]
      rw [← hφ_eq true false z hz, hFT _ (hAtlas₀.2.2.2.2.1 true false hz)]
    · simp [e1TwoChartBundleTrans]
  have hτ_eq : ∀ a, ∀ z ∈ U₀ a, τ₁ a z = τ₂ a z := by
    intro a z hz
    ext v
    have hsec_lin : ∃ L : (Fin 3 → ℂ) →L[ℂ] Point × ℂ, ∀ w, L w = e1AlphaSection a w := by
      refine ⟨({ toFun := e1AlphaSection a
                 map_add' := fun u w => by
                   cases a <;> apply Prod.ext
                   · ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [e1AlphaSection, e1AlphaMkPoint]
                   · simp [e1AlphaSection]
                   · ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [e1AlphaSection, e1AlphaMkPoint]
                   · simp [e1AlphaSection]
                 map_smul' := fun c u => by
                   cases a <;> apply Prod.ext
                   · ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [e1AlphaSection, e1AlphaMkPoint]
                   · simp [e1AlphaSection]
                   · ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [e1AlphaSection, e1AlphaMkPoint]
                   · simp [e1AlphaSection] } : (Fin 3 → ℂ) →ₗ[ℂ] Point × ℂ).toContinuousLinearMap,
        fun _ => rfl⟩
    obtain ⟨L, hL⟩ := hsec_lin
    have hcomp₁ : (H₁ a ∘ L) =ᶠ[𝓝 z] id :=
      Filter.eventuallyEq_of_mem ((hE2₁.2.2.2.2.1.1 a).mem_nhds hz.1) fun w hw => by
        change H₁ a (L w) = w; rw [hL w]; exact ((hE2₁.2.2.2.2.2.1 a).2.2.1 w hw).2.2.2
    have hcomp₂ : (H₂ a ∘ L) =ᶠ[𝓝 z] id :=
      Filter.eventuallyEq_of_mem ((hE2₂.2.2.2.2.1.1 a).mem_nhds hz.2.1) fun w hw => by
        change H₂ a (L w) = w; rw [hL w]; exact ((hE2₂.2.2.2.2.2.1 a).2.2.1 w hw).2.2.2
    have hH₁_dL : DifferentiableAt ℂ (H₁ a) (L z) := by
      rw [hL z]
      exact ((hE2₁.2.2.2.2.2.1 a).2.1 _ ⟨((hE2₁.2.2.2.2.2.1 a).2.2.1 z hz.1).2.1,
        ((hE2₁.2.2.2.2.2.1 a).2.2.1 z hz.1).2.2.1⟩).differentiableAt
    have hH₂_dL : DifferentiableAt ℂ (H₂ a) (L z) := by
      rw [hL z]
      exact ((hE2₂.2.2.2.2.2.1 a).2.1 _ ⟨((hE2₂.2.2.2.2.2.1 a).2.2.1 z hz.2.1).2.1,
        ((hE2₂.2.2.2.2.2.1 a).2.2.1 z hz.2.1).2.2.1⟩).differentiableAt
    have hfd₁ : fderiv ℂ (H₁ a) (e1AlphaSection a z) (L v) = v := by
      have hc := congrArg (fun M : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => M v)
        ((hH₁_dL.hasFDerivAt.comp z L.hasFDerivAt).fderiv)
      rw [hcomp₁.fderiv_eq, fderiv_id, hL z] at hc
      simpa using hc.symm
    have hfd₂ : fderiv ℂ (H₂ a) (e1AlphaSection a z) (L v) = v := by
      have hc := congrArg (fun M : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => M v)
        ((hH₂_dL.hasFDerivAt.comp z L.hasFDerivAt).fderiv)
      rw [hcomp₂.fderiv_eq, fderiv_id, hL z] at hc
      simpa using hc.symm
    have h1 := hτ₁ a z hz.1 (L v)
    have h2 := hτ₂ a z hz.2.1 (L v)
    rw [hfd₁] at h1; rw [hfd₂] at h2
    have hsec1 : (e1AlphaSection a z).1 ∈ ball (0 : Point) ρ₀ := by
      rw [mem_ball_zero_iff]; linarith [hz.2.2, h2r₀_lt_R₀₀]
    rw [← h1, ← h2, (hloc_all _ hsec1).2.2.2.2.2]
  have hContour_eq : ∀ x ∈ ball (0 : Point) ε₀, ∀ B,
      e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₂ false true) x B =
        e1CurvedContour2Chart h₂ E₂ H₂ Γ₂ (β₂ false true) x B := by
    intro x hx B
    unfold e1CurvedContour2Chart e1Spin4Contour
    congr 1
    refine circleIntegral.integral_congr (by norm_num) fun ζ hζ => ?_
    rw [mem_sphere_zero_iff_norm] at hζ
    have hζ_43 : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := by rw [mem_ball_zero_iff, hζ]; norm_num
    have hx_rmin : x ∈ ball (0 : Point) (min r₁ r₂) :=
      ball_subset_ball (le_min (hε₀_le_emin.trans ((min_le_left _ _).trans (le_of_lt hE2₁.2.2.1)))
        (hε₀_le_emin.trans ((min_le_right _ _).trans (le_of_lt hE2₂.2.2.1)))) hx
    have hHeq := hH_eq false (x, ζ) ⟨hx_rmin, by rw [mem_ball_zero_iff, hζ]; norm_num⟩
    have hzU₀ : H₁ false (x, ζ) ∈ U₀ false := (hboot_bwd false x ζ hx hζ_43).1
    have hfree_mem : e1AlphaFree false x ∈ ball (0 : Fin 2 → ℂ) (2 * r₀) := by
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_lt (qcr_e1AlphaFree_norm_le false x)
        (by linarith [mem_ball_zero_iff.mp hx, hε₀_lt_r₀])
    unfold e1QuotientPullback e1ParallelFactor6
    rw [← hHeq, hPar1_eq false (H₁ false (x, ζ)) hzU₀ (e1AlphaFree false x) hfree_mem]
  exact ⟨ρ₀, R₀₀, r₀, ε₀, U₀, O₀, hρ₀_pos, hρ₀_le, le_refl _, hρ₀_le, hr₀_le_rmin, hε₀_le_emin,
    fun x hx => ⟨hh_eq x hx, hE_eq x hx⟩, hH_eq,
    fun a => ⟨fun _ hz => hz.1, fun _ hz => hz.2.1⟩,
    fun a b => ⟨fun _ hz => hz.1, fun _ hz => hz.2.1⟩,
    fun a b => by ext z; simp [O₀, and_assoc], hE2₀, hΓ_eq,
    fun a b z hz => ⟨hφ_eq a b z hz, hLam_eq a b z hz⟩, hτ_eq, hContour_eq⟩


/-! ### Section 3: Constant bundle isomorphism and forward rigidity -/

private theorem qcr_e1AlphaPiUp_false (ζ : ℂ) :
    e1AlphaPiUp false ζ 0 = -ζ ∧ e1AlphaPiUp false ζ 1 = 1 := by
  constructor <;> simp [e1AlphaPiUp, e1AlphaPiLow, epsilonUpper, epsilonLower, Fin.sum_univ_two]

private theorem qcr_e1AlphaPiUp_true (ζ : ℂ) :
    e1AlphaPiUp true ζ 0 = -1 ∧ e1AlphaPiUp true ζ 1 = ζ := by
  constructor <;> simp [e1AlphaPiUp, e1AlphaPiLow, epsilonUpper, epsilonLower, Fin.sum_univ_two]

private theorem qcr_frame_isUnit_det {h : MetricField} {E : Point → Matrix Index Index ℂ}
    {x : Point} (horth : (E x)ᵀ * h x * E x = metric) :
    IsUnit (E x).det := by
  have hmul : (metric * (E x)ᵀ * h x) * E x = 1 := by
    calc
      (metric * (E x)ᵀ * h x) * E x = metric * ((E x)ᵀ * h x * E x) := by simp [Matrix.mul_assoc]
      _ = metric * metric := by rw [horth]
      _ = 1 := FixedTangent.metric_mul_self
  have hdet : (metric * (E x)ᵀ * h x).det * (E x).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, mul_zero] at hdet; exact zero_ne_one hdet)

private theorem qcr_alpha_norm_eq_imp_zeta_eq {h : MetricField}
    {E : Point → Matrix Index Index ℂ} {x₀ : Point} {a : Bool} {ζ₁ ζ₂ : ℂ}
    (horth : (E x₀)ᵀ * h x₀ * E x₀ = metric)
    (hM_det : (e1AlphaFreeMinor E a (x₀, ζ₁)).det ≠ 0)
    (heq : ∀ A : SpinIndex,
      (e1AlphaFieldNorm h E a A (x₀, ζ₁)).1 = (e1AlphaFieldNorm h E a A (x₀, ζ₂)).1) :
    ζ₁ = ζ₂ := by
  have hE_unit : IsUnit (E x₀).det := qcr_frame_isUnit_det horth
  have hE_inv : (E x₀)⁻¹ * E x₀ = 1 := Matrix.nonsing_inv_mul _ hE_unit
  have hM_unit : IsUnit (e1AlphaFreeMinor E a (x₀, ζ₁)).det := isUnit_iff_ne_zero.mpr hM_det
  have hM_inv : (e1AlphaFreeMinor E a (x₀, ζ₁))⁻¹ * e1AlphaFreeMinor E a (x₀, ζ₁) = 1 :=
    Matrix.nonsing_inv_mul _ hM_unit
  have hM_row0 : ∃ A : SpinIndex, (e1AlphaFreeMinor E a (x₀, ζ₁))⁻¹ 0 A ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := congrFun (congrFun hM_inv 0) 0
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h0 : ∑ x : SpinIndex, (e1AlphaFreeMinor E a (x₀, ζ₁))⁻¹ 0 x *
        e1AlphaFreeMinor E a (x₀, ζ₁) x 0 = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [hall x, zero_mul]
    rw [h0] at h1
    exact zero_ne_one h1
  obtain ⟨A, hA_nz⟩ := hM_row0
  have hcoord : ∀ (ζ : ℂ) (C A' : SpinIndex),
      ((E x₀)⁻¹.mulVec (e1AlphaFieldNorm h E a A (x₀, ζ)).1) (C, A') =
        (e1AlphaFreeMinor E a (x₀, ζ))⁻¹ C A * e1AlphaPiUp a ζ A' := by
    intro ζ C A'
    have hfst : (e1AlphaFieldNorm h E a A (x₀, ζ)).1 =
        ∑ D : SpinIndex, ((e1AlphaFreeMinor E a (x₀, ζ))⁻¹ D A) •
          e1AlphaSpaceVec E a D (x₀, ζ) := by
      simp [e1AlphaFieldNorm, e1AlphaField, e1AlphaHorizLift]
    rw [hfst, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul, e1AlphaSpaceVec, Matrix.mulVec_mulVec, hE_inv, Matrix.one_mulVec]
    simp [Finset.sum_apply]
  have hv := congrArg (E x₀)⁻¹.mulVec (heq A)
  have h00 := congrFun hv (0, 0)
  have h01 := congrFun hv (0, 1)
  rw [hcoord ζ₁ 0 0, hcoord ζ₂ 0 0] at h00
  rw [hcoord ζ₁ 0 1, hcoord ζ₂ 0 1] at h01
  cases a
  · rcases qcr_e1AlphaPiUp_false ζ₁ with ⟨h10, h11⟩
    rcases qcr_e1AlphaPiUp_false ζ₂ with ⟨h20, h21⟩
    rw [h11, h21, mul_one, mul_one] at h01
    rw [h10, h20, ← h01] at h00
    have hneg : -ζ₁ = -ζ₂ := mul_left_cancel₀ hA_nz h00
    exact neg_inj.mp hneg
  · rcases qcr_e1AlphaPiUp_true ζ₁ with ⟨h10, h11⟩
    rcases qcr_e1AlphaPiUp_true ζ₂ with ⟨h20, h21⟩
    rw [h10, h20] at h00
    have hm : (e1AlphaFreeMinor E true (x₀, ζ₁))⁻¹ 0 A =
        (e1AlphaFreeMinor E true (x₀, ζ₂))⁻¹ 0 A := by linear_combination -h00
    rw [h11, h21, ← hm] at h01
    exact mul_left_cancel₀ hA_nz h01

private theorem qcr_const_bundle_iso
    {Λ : ℂ}
    {h₁ : MetricField} {ρ₁ R₀₀ r₀ ε₀ : ℝ} {E₁ : Point → Matrix Index Index ℂ}
    {U₁ U₂ U₀ : Bool → Set (Fin 3 → ℂ)}
    {O₁ O₂ O₀ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₁ φ₂ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₁ H₂ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₁ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    {lam₁ lam₂ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {aK₁ aK₂ : Bool → (Fin 3 → ℂ) → ℂ}
    {τ₁ τ₂ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β₁ β₂ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {κ₁ κ₂ : Bool → ℂ → Bool → ℂ}
    {V : Bool → Set (Fin 3 → ℂ)}
    {f : Bool × (Fin 3 → ℂ) → Bool × (Fin 3 → ℂ)}
    {E : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {δ_B R_B : ℝ}
    (hE₁ : IsRadialFrameOn h₁ ρ₁ E₁) (hR₀₀_le : R₀₀ ≤ ρ₁)
    (hE2₀ : IsE2ShortLeafData h₁ E₁ R₀₀ r₀ ε₀ U₀ O₀ φ₁ H₁ Γ₁)
    (hObj₁ : IsOrdinaryObject Λ U₁ O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ β₁ κ₁)
    (hObj₂ : IsOrdinaryObject Λ U₂ O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ β₂ κ₂)
    (hU₀_sub : ∀ a, U₀ a ⊆ U₁ a ∧ U₀ a ⊆ U₂ a)
    (hO₀_sub : ∀ a b, O₀ a b ⊆ O₁ a b ∧ O₀ a b ⊆ O₂ a b)
    (hH_eq : ∀ a, ∀ p ∈ ball (0 : Point) r₀ ×ˢ ball (0 : ℂ) 2, H₁ a p = H₂ a p)
    (hφLam_eq : ∀ a b, ∀ z ∈ O₀ a b, φ₁ a b z = φ₂ a b z ∧ lam₁ a b z = lam₂ a b z)
    (hτ_eq : ∀ a, ∀ z ∈ U₀ a, τ₁ a z = τ₂ a z)
    (hV_nbhd : IsAtlasNbhd U₁ O₁ φ₁ V {p | ∃ a ζ, p = e1QuotientSkyLine H₁ 0 a ζ})
    (hf_map : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f)
    (hE_diff : ∀ i i', DifferentiableOn ℂ (E i i') {y | y ∈ V i ∧ AtlasInChart O₂ (f (i, y)) i'})
    (hE_glue : ∀ i i₂ i' i₂' y y₂, y ∈ V i → y₂ ∈ V i₂ →
      AtlasSame O₁ φ₁ (i, y) (i₂, y₂) → AtlasInChart O₂ (f (i, y)) i' →
      AtlasInChart O₂ (f (i₂, y₂)) i₂' →
      E i₂ i₂' y₂ * lam₁ i i₂ y = lam₂ i' i₂' (atlasCoord φ₂ (f (i, y)) i') * E i i' y)
    (hE_κ : ∀ a ζ i i', AtlasInChart O₁ (e1QuotientSkyLine H₁ 0 a ζ) i →
      atlasCoord φ₁ (e1QuotientSkyLine H₁ 0 a ζ) i ∈ V i →
      AtlasInChart O₂ (f (i, atlasCoord φ₁ (e1QuotientSkyLine H₁ 0 a ζ) i)) i' →
      AtlasInChart O₂ (e1QuotientSkyLine H₂ 0 a ζ) i' →
      κ₁ a ζ i = E i i' (atlasCoord φ₁ (e1QuotientSkyLine H₁ 0 a ζ) i) * κ₂ a ζ i')
    (hδ_B : 0 < δ_B) (hR_B_lo : 1 < R_B) (hR_B_hi : R_B < 4 / 3)
    (hB_sub_U₀ : ∀ a, e1QuotientBox δ_B R_B ⊆ U₀ a)
    (hB_cov : ∀ a, ∀ z ∈ e1QuotientBox δ_B R_B,
      (z ∈ V a ∧ AtlasInChart O₂ (f (a, z)) a ∧ atlasCoord φ₂ (f (a, z)) a = z) ∨
      (z ∈ O₁ a (!a) ∧ φ₁ a (!a) z ∈ V (!a) ∧
        AtlasInChart O₂ (f (!a, φ₁ a (!a) z)) a ∧
        atlasCoord φ₂ (f (!a, φ₁ a (!a) z)) a = z)) :
    ∃ c : ℂ, c ^ 2 = 1 ∧
      ∀ (a : Bool) (z : Fin 3 → ℂ), z ∈ e1QuotientBox δ_B R_B →
        ∀ (i i' : Bool) (y : Fin 3 → ℂ), y ∈ V i →
          AtlasSame O₁ φ₁ (a, z) (i, y) → AtlasInChart O₂ (f (i, y)) i' →
          E i i' y * lam₁ a i z = c * lam₂ a i' z := by
  classical
  have hA₁ := hObj₁.1.1.1
  have hA₂ := hObj₂.1.1.1
  have hL₁ := hObj₁.1.1.2.1
  have hL₂ := hObj₂.1.1.2.1
  let e : Bool → (Fin 3 → ℂ) → ℂ := fun a z =>
    if z ∈ V a ∧ AtlasInChart O₂ (f (a, z)) a then E a a z
    else E (!a) a (φ₁ a (!a) z) * lam₁ a (!a) z
  have he_branch1 : ∀ a z, z ∈ V a → AtlasInChart O₂ (f (a, z)) a → e a z = E a a z := by
    intro a z h1 h2; dsimp only [e]; simp only [h1, h2, and_self, ↓reduceIte]
  have he_branch2 : ∀ a z, z ∈ e1QuotientBox δ_B R_B → z ∈ O₁ a (!a) → φ₁ a (!a) z ∈ V (!a) →
      AtlasInChart O₂ (f (!a, φ₁ a (!a) z)) a →
      e a z = E (!a) a (φ₁ a (!a) z) * lam₁ a (!a) z := by
    intro a z _ hO hφV hφCh
    by_cases h1 : z ∈ V a ∧ AtlasInChart O₂ (f (a, z)) a
    · dsimp only [e]; simp only [h1.1, h1.2, and_self, ↓reduceIte]
      have hgl := hE_glue a (!a) a a z (φ₁ a (!a) z) h1.1 hφV ⟨hO, rfl⟩ h1.2 hφCh
      have hfc_U₂ : atlasCoord φ₂ (f (a, z)) a ∈ U₂ a :=
        (hA₂.2.1 a (f (a, z)).1).2 (hA₂.2.2.2.2.1 (f (a, z)).1 a h1.2)
      rw [hL₂.2.1 a _ hfc_U₂, one_mul] at hgl
      exact hgl.symm
    · dsimp only [e]; simp only [h1, ↓reduceIte]
  have he_open_dom : ∀ i i', IsOpen {y | y ∈ V i ∧ AtlasInChart O₂ (f (i, y)) i'} := by
    intro i i'
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyV, hyCh⟩
    obtain ⟨j, hj⟩ := hf_map.2 (i, y) hyV
    have hi' := qcr_isAtlasHolAt_change_chart hA₂ hj hyCh
    exact Filter.inter_mem ((hV_nbhd.1 i).1.mem_nhds hyV) hi'.1
  have he_diff : ∀ a, DifferentiableOn ℂ (e a) (e1QuotientBox δ_B R_B) := by
    intro a z hzB
    rcases hB_cov a z hzB with ⟨hzV, hzCh, _⟩ | ⟨hzO, hφV, hφCh, _⟩
    · have hS_nhds : {y | y ∈ V a ∧ AtlasInChart O₂ (f (a, y)) a} ∈ 𝓝 z :=
        (he_open_dom a a).mem_nhds ⟨hzV, hzCh⟩
      have hEd := (hE_diff a a).differentiableAt hS_nhds
      exact (hEd.congr_of_eventuallyEq (Filter.eventually_of_mem hS_nhds
        fun y hy => he_branch1 a y hy.1 hy.2)).differentiableWithinAt
    · have hφ_cont : ContinuousAt (φ₁ a (!a)) z :=
        ((hA₁.2.2.2.1 a (!a)).differentiableAt ((hA₁.2.1 a (!a)).1.mem_nhds hzO)).continuousAt
      have hS_nhds : {y | y ∈ V (!a) ∧ AtlasInChart O₂ (f (!a, y)) a} ∈ 𝓝 (φ₁ a (!a) z) :=
        (he_open_dom (!a) a).mem_nhds ⟨hφV, hφCh⟩
      have hnbhd : ∀ᶠ y in 𝓝 z, y ∈ e1QuotientBox δ_B R_B ∧ y ∈ O₁ a (!a) ∧
          φ₁ a (!a) y ∈ V (!a) ∧ AtlasInChart O₂ (f (!a, φ₁ a (!a) y)) a :=
        Filter.Eventually.and ((qcr_e1QuotientBox_open δ_B R_B).mem_nhds hzB)
          (Filter.Eventually.and ((hA₁.2.1 a (!a)).1.mem_nhds hzO) (hφ_cont.eventually hS_nhds))
      have hE_d : DifferentiableAt ℂ (E (!a) a) (φ₁ a (!a) z) :=
        (hE_diff (!a) a).differentiableAt hS_nhds
      have hφ_d : DifferentiableAt ℂ (φ₁ a (!a)) z :=
        (hA₁.2.2.2.1 a (!a)).differentiableAt ((hA₁.2.1 a (!a)).1.mem_nhds hzO)
      have hlam_d : DifferentiableAt ℂ (lam₁ a (!a)) z :=
        (hL₁.1 a (!a)).differentiableAt ((hA₁.2.1 a (!a)).1.mem_nhds hzO)
      have hprod_d : DifferentiableAt ℂ (fun y => E (!a) a (φ₁ a (!a) y) * lam₁ a (!a) y) z :=
        (hE_d.comp z hφ_d).mul hlam_d
      exact (hprod_d.congr_of_eventuallyEq (hnbhd.mono fun y hy =>
        he_branch2 a y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2)).differentiableWithinAt
  have he_general : ∀ a z, z ∈ e1QuotientBox δ_B R_B →
      ∀ i i' y, y ∈ V i → AtlasSame O₁ φ₁ (a, z) (i, y) → AtlasInChart O₂ (f (i, y)) i' →
      E i i' y * lam₁ a i z = e a z * lam₂ a i' z := by
    intro a z hzB i i' y hyV hsame hyCh
    rcases hB_cov a z hzB with ⟨hzV, hzCh, hzCoord⟩ | ⟨hzO, hφV, hφCh, hφCoord⟩
    · rw [he_branch1 a z hzV hzCh]
      have hgl := hE_glue a i a i' z y hzV hyV hsame hzCh hyCh
      rw [hzCoord] at hgl
      rw [hgl, mul_comm]
    · rw [he_branch2 a z hzB hzO hφV hφCh]
      have hsame_ab : AtlasSame O₁ φ₁ (a, z) (!a, φ₁ a (!a) z) := ⟨hzO, rfl⟩
      have hsame_bi : AtlasSame O₁ φ₁ (!a, φ₁ a (!a) z) (i, y) :=
        qcr_atlasSame_trans hA₁ (qcr_atlasSame_symm hA₁ hsame_ab) hsame
      have hgl := hE_glue (!a) i a i' (φ₁ a (!a) z) y hφV hyV hsame_bi hφCh hyCh
      rw [hφCoord] at hgl
      have hcoc := hL₁.2.2 a (!a) i z hzO hsame_bi.1
      calc
        E i i' y * lam₁ a i z = E i i' y * (lam₁ (!a) i (φ₁ a (!a) z) * lam₁ a (!a) z) := by
          rw [hcoc]
        _ = (E i i' y * lam₁ (!a) i (φ₁ a (!a) z)) * lam₁ a (!a) z := by ring
        _ = (lam₂ a i' z * E (!a) a (φ₁ a (!a) z)) * lam₁ a (!a) z := by rw [hgl]
        _ = E (!a) a (φ₁ a (!a) z) * lam₁ a (!a) z * lam₂ a i' z := by ring
  have he_overlap : ∀ z, z ∈ e1QuotientBox δ_B R_B → z ∈ O₀ false true →
      φ₁ false true z ∈ e1QuotientBox δ_B R_B → e true (φ₁ false true z) = e false z := by
    intro z hzB hzO₀ hφB
    set w := φ₁ false true z
    have hlam_eq : lam₁ false true z = lam₂ false true z := (hφLam_eq false true z hzO₀).2
    have hlam_nz : lam₁ false true z ≠ 0 := by
      have hcoc := hL₁.2.2 false true false z ((hO₀_sub false true).1 hzO₀)
        (hA₁.2.2.2.2.1 false true ((hO₀_sub false true).1 hzO₀))
      rw [hL₁.2.1 false z ((hU₀_sub false).1 (hB_sub_U₀ false hzB))] at hcoc
      intro h0; rw [h0, mul_zero] at hcoc; exact zero_ne_one hcoc
    have hbranch_S : ∃ (i₂ : Bool) (y₂ : Fin 3 → ℂ), y₂ ∈ V i₂ ∧
        AtlasSame O₁ φ₁ (true, w) (i₂, y₂) ∧ AtlasInChart O₂ (f (i₂, y₂)) true ∧
        E i₂ true y₂ * lam₁ true i₂ w = e true w := by
      rcases hB_cov true w hφB with ⟨hwV, hwCh, _⟩ | ⟨hwO, hφwV, hφwCh, _⟩
      · refine ⟨true, w, hwV, qcr_atlasSame_refl hA₁ ((hU₀_sub true).1 (hB_sub_U₀ true hφB)),
          hwCh, ?_⟩
        rw [hL₁.2.1 true w ((hU₀_sub true).1 (hB_sub_U₀ true hφB)), mul_one,
          he_branch1 true w hwV hwCh]
      · refine ⟨false, φ₁ true false w, hφwV, ⟨hwO, rfl⟩, hφwCh, ?_⟩
        exact (he_branch2 true w hφB hwO hφwV hφwCh).symm
    obtain ⟨i₂, y₂, hy₂V, hsame_w, hy₂Ch, hval_S⟩ := hbranch_S
    have hsame_zw : AtlasSame O₁ φ₁ (false, z) (true, w) := ⟨(hO₀_sub false true).1 hzO₀, rfl⟩
    have hsame_z2 : AtlasSame O₁ φ₁ (false, z) (i₂, y₂) := qcr_atlasSame_trans hA₁ hsame_zw hsame_w
    have hgen := he_general false z hzB i₂ true y₂ hy₂V hsame_z2 hy₂Ch
    have hcoc := hL₁.2.2 false true i₂ z ((hO₀_sub false true).1 hzO₀) hsame_w.1
    rw [← hcoc] at hgen
    have hmul : e true w * lam₁ false true z = e false z * lam₁ false true z := by
      calc
        e true w * lam₁ false true z
            = (E i₂ true y₂ * lam₁ true i₂ w) * lam₁ false true z := by rw [hval_S]
        _ = E i₂ true y₂ * (lam₁ true i₂ w * lam₁ false true z) := by ring
        _ = e false z * lam₂ false true z := hgen
        _ = e false z * lam₁ false true z := by rw [hlam_eq]
    exact mul_right_cancel₀ hlam_nz hmul
  let R₁ : ℝ := (1 + R_B) / 2
  have hR₁_gt1 : 1 < R₁ := by dsimp only [R₁]; linarith
  have hR₁_ltB : R₁ < R_B := by dsimp only [R₁]; linarith
  have hR₁_lt43 : R₁ < 4 / 3 := by dsimp only [R₁]; linarith
  have hδR_exists : ∃ δ_R : ℝ, 0 < δ_R ∧ δ_R ≤ ε₀ ∧
      ∀ a : Bool, ∀ x ∈ ball (0 : Point) δ_R, ∀ ζ ∈ closedBall (0 : ℂ) R₁,
        H₁ a (x, ζ) ∈ e1QuotientBox δ_B R_B := by
    have hone : ∀ a : Bool, ∃ δ_a > 0, ∀ x ∈ ball (0 : Point) δ_a, ∀ ζ ∈ closedBall (0 : ℂ) R₁,
        H₁ a (x, ζ) ∈ e1QuotientBox δ_B R_B := by
      intro a
      let S_a : Set (Point × ℂ) :=
        (ball (0 : Point) r₀ ×ˢ ball (0 : ℂ) 2) ∩ (H₁ a ⁻¹' e1QuotientBox δ_B R_B)
      have hS_open : IsOpen S_a :=
        (hE2₀.2.2.2.2.2.1 a).2.1.continuousOn.isOpen_inter_preimage
          (isOpen_ball.prod isOpen_ball) (qcr_e1QuotientBox_open δ_B R_B)
      have hS_sub : ({(0 : Point)} ×ˢ closedBall (0 : ℂ) R₁) ⊆ S_a := by
        rintro ⟨x, ζ⟩ ⟨hx, hζ⟩
        rw [Set.mem_singleton_iff] at hx; subst hx
        have hζ_le : ‖ζ‖ ≤ R₁ := mem_closedBall_zero_iff.mp hζ
        have hζ_43 : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := by rw [mem_ball_zero_iff]; linarith
        refine ⟨⟨mem_ball_self (lt_trans hE2₀.2.1 hE2₀.2.2.1), by rw [mem_ball_zero_iff]; linarith⟩, ?_⟩
        change H₁ a (0, ζ) ∈ e1QuotientBox δ_B R_B
        rw [(hE2₀.2.2.2.2.2.2.2.2.2.1 a ζ hζ_43).1]
        exact qcr_e1QuotientBox_central hδ_B (by linarith)
      obtain ⟨U_x, V_z, hUx_open, _, h0Ux, hKVz, hUV⟩ :=
        generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) R₁) hS_open hS_sub
      obtain ⟨δ_a, hδa_pos, hball_a⟩ := Metric.isOpen_iff.mp hUx_open 0 (h0Ux (Set.mem_singleton 0))
      exact ⟨δ_a, hδa_pos, fun x hx ζ hζ => (hUV (Set.mk_mem_prod (hball_a hx) (hKVz hζ))).2⟩
    obtain ⟨δ_F, hδF_pos, hF⟩ := hone false
    obtain ⟨δ_T, hδT_pos, hT⟩ := hone true
    refine ⟨min ε₀ (min δ_F δ_T), lt_min hE2₀.2.1 (lt_min hδF_pos hδT_pos), min_le_left _ _,
      fun a x hx ζ hζ => ?_⟩
    cases a
    · exact hF x (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx) ζ hζ
    · exact hT x (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx) ζ hζ
  obtain ⟨δ_R, hδR_pos, hδR_le, hH_in_B⟩ := hδR_exists
  let R : Point → ℂ := fun x => e false (H₁ false (x, 0))
  have hLiouville : ∀ x ∈ ball (0 : Point) δ_R,
      (∀ ζ ∈ ball (0 : ℂ) R₁, e false (H₁ false (x, ζ)) = R x) ∧
      (∀ ξ ∈ ball (0 : ℂ) R₁, e true (H₁ true (x, ξ)) = R x) := by
    intro x hx
    have hx_ε₀ : x ∈ ball (0 : Point) ε₀ := ball_subset_ball hδR_le hx
    have hx_r₀ : x ∈ ball (0 : Point) r₀ := ball_subset_ball (le_of_lt hE2₀.2.2.1) hx_ε₀
    let Fx : ℂ → ℂ := fun ζ =>
      if ‖ζ‖ ≤ 1 then e false (H₁ false (x, ζ)) else e true (H₁ true (x, ζ⁻¹))
    have hFx_N : ∀ ζ ∈ ball (0 : ℂ) R₁, Fx ζ = e false (H₁ false (x, ζ)) := by
      intro ζ hζ
      by_cases h1 : ‖ζ‖ ≤ 1
      · dsimp only [Fx]; simp only [h1, ↓reduceIte]
      · dsimp only [Fx]; simp only [h1, ↓reduceIte]
        have hζ_gt1 : 1 < ‖ζ‖ := not_le.mp h1
        have hζ_lt : ‖ζ‖ < R₁ := mem_ball_zero_iff.mp hζ
        have hζ_lo : (4 / 3 : ℝ)⁻¹ < ‖ζ‖ := by
          have : (4 / 3 : ℝ)⁻¹ < 1 := by norm_num
          linarith
        have hζ_hi : ‖ζ‖ < 4 / 3 := by linarith
        have hov := hE2₀.2.2.2.2.2.2.2.1 x hx_ε₀ ζ hζ_lo hζ_hi
        have hζinv_le : ‖ζ⁻¹‖ ≤ R₁ := by
          rw [norm_inv]
          have : ‖ζ‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hζ_gt1
          linarith
        rw [hov.2.1]
        exact he_overlap _ (hH_in_B false x hx ζ (mem_closedBall_zero_iff.mpr (le_of_lt hζ_lt)))
          hov.1 (by rw [← hov.2.1]; exact hH_in_B true x hx ζ⁻¹ (mem_closedBall_zero_iff.mpr hζinv_le))
    have hFx_S : ∀ ζ : ℂ, R₁⁻¹ < ‖ζ‖ → Fx ζ = e true (H₁ true (x, ζ⁻¹)) := by
      intro ζ hζ_lo'
      by_cases h1 : ‖ζ‖ ≤ 1
      · dsimp only [Fx]; simp only [h1, ↓reduceIte]
        have hζ_lo : (4 / 3 : ℝ)⁻¹ < ‖ζ‖ := by
          have : (4 / 3 : ℝ)⁻¹ < R₁⁻¹ := inv_strictAnti₀ (by linarith) hR₁_lt43
          linarith
        have hζ_hi : ‖ζ‖ < 4 / 3 := by linarith
        have hov := hE2₀.2.2.2.2.2.2.2.1 x hx_ε₀ ζ hζ_lo hζ_hi
        have hζinv_le : ‖ζ⁻¹‖ ≤ R₁ := by
          rw [norm_inv]
          have h := inv_strictAnti₀ (by positivity) hζ_lo'
          rw [inv_inv] at h; exact le_of_lt h
        rw [hov.2.1]
        exact (he_overlap _ (hH_in_B false x hx ζ (mem_closedBall_zero_iff.mpr (by linarith)))
          hov.1 (by rw [← hov.2.1]; exact hH_in_B true x hx ζ⁻¹ (mem_closedBall_zero_iff.mpr hζinv_le))).symm
      · dsimp only [Fx]; simp only [h1, ↓reduceIte]
    have hFx_diff : Differentiable ℂ Fx := by
      intro ζ
      by_cases hlt : ‖ζ‖ < R₁
      · have hmem : ball (0 : ℂ) R₁ ∈ 𝓝 ζ := isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt)
        have hH_d : DifferentiableAt ℂ (fun w : ℂ => H₁ false (x, w)) ζ :=
          ((hE2₀.2.2.2.2.2.1 false).2.1 (x, ζ)
            ⟨hx_r₀, by rw [mem_ball_zero_iff]; linarith⟩).differentiableAt.comp ζ
            (differentiableAt_const x |>.prodMk differentiableAt_id)
        have he_d : DifferentiableAt ℂ (e false) (H₁ false (x, ζ)) :=
          (he_diff false).differentiableAt ((qcr_e1QuotientBox_open δ_B R_B).mem_nhds
            (hH_in_B false x hx ζ (mem_closedBall_zero_iff.mpr (le_of_lt hlt))))
        have hd : DifferentiableAt ℂ (fun w : ℂ => e false (H₁ false (x, w))) ζ :=
          DifferentiableAt.comp (g := e false) (f := fun w : ℂ => H₁ false (x, w)) ζ he_d hH_d
        exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun w hw => hFx_N w hw)
      · have hζ_gt : R₁⁻¹ < ‖ζ‖ := by
          have hge : R₁ ≤ ‖ζ‖ := not_lt.mp hlt
          have hinv_lt : R₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR₁_gt1
          linarith
        have hζ_nz : ζ ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans (by positivity : (0 : ℝ) < R₁⁻¹) hζ_gt))
        have hζinv_lt : ‖ζ⁻¹‖ < R₁ := by
          rw [norm_inv]; have h := inv_strictAnti₀ (by positivity) hζ_gt; rwa [inv_inv] at h
        have hopen : IsOpen {w : ℂ | R₁⁻¹ < ‖w‖} := isOpen_Ioi.preimage continuous_norm
        have hmem : {w : ℂ | R₁⁻¹ < ‖w‖} ∈ 𝓝 ζ := hopen.mem_nhds hζ_gt
        have hinv_d : DifferentiableAt ℂ (fun w : ℂ => w⁻¹) ζ := differentiableAt_inv hζ_nz
        have hH_d : DifferentiableAt ℂ (fun w : ℂ => H₁ true (x, w)) ζ⁻¹ :=
          ((hE2₀.2.2.2.2.2.1 true).2.1 (x, ζ⁻¹)
            ⟨hx_r₀, by rw [mem_ball_zero_iff]; linarith⟩).differentiableAt.comp ζ⁻¹
            (differentiableAt_const x |>.prodMk differentiableAt_id)
        have he_d : DifferentiableAt ℂ (e true) (H₁ true (x, ζ⁻¹)) :=
          (he_diff true).differentiableAt ((qcr_e1QuotientBox_open δ_B R_B).mem_nhds
            (hH_in_B true x hx ζ⁻¹ (mem_closedBall_zero_iff.mpr (le_of_lt hζinv_lt))))
        have hd1 : DifferentiableAt ℂ (fun w : ℂ => e true (H₁ true (x, w))) ζ⁻¹ :=
          DifferentiableAt.comp (g := e true) (f := fun w : ℂ => H₁ true (x, w)) ζ⁻¹ he_d hH_d
        have hd2 : DifferentiableAt ℂ (fun w : ℂ => e true (H₁ true (x, w⁻¹))) ζ :=
          DifferentiableAt.comp (g := fun w : ℂ => e true (H₁ true (x, w)))
            (f := fun w : ℂ => w⁻¹) ζ hd1 hinv_d
        exact hd2.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun w hw => hFx_S w hw)
    have hFx_bdd : Bornology.IsBounded (Set.range Fx) := by
      have hcont_a : ∀ a : Bool, ContinuousOn (fun ζ : ℂ => e a (H₁ a (x, ζ))) (closedBall (0 : ℂ) 1) := by
        intro a ζ hζ
        have hζ_le : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
        have hH_c : ContinuousAt (fun w : ℂ => H₁ a (x, w)) ζ :=
          ContinuousAt.comp (g := H₁ a) (f := fun w : ℂ => (x, w))
            ((hE2₀.2.2.2.2.2.1 a).2.1 (x, ζ) ⟨hx_r₀, by rw [mem_ball_zero_iff]; linarith⟩).continuousAt
            (continuousAt_const.prodMk continuousAt_id)
        have he_c : ContinuousAt (e a) (H₁ a (x, ζ)) :=
          ((he_diff a).differentiableAt ((qcr_e1QuotientBox_open δ_B R_B).mem_nhds
            (hH_in_B a x hx ζ (mem_closedBall_zero_iff.mpr (by linarith))))).continuousAt
        exact (ContinuousAt.comp (g := e a) (f := fun w : ℂ => H₁ a (x, w)) he_c hH_c).continuousWithinAt
      obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn (hcont_a false)
      obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn (hcont_a true)
      rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
      refine ⟨max C₁ C₂, ?_⟩
      rintro _ ⟨ζ, rfl⟩
      rw [mem_closedBall_zero_iff]
      by_cases h1 : ‖ζ‖ ≤ 1
      · change ‖if ‖ζ‖ ≤ 1 then e false (H₁ false (x, ζ)) else e true (H₁ true (x, ζ⁻¹))‖ ≤ max C₁ C₂
        simp only [h1, ↓reduceIte]
        exact (hC₁ ζ (mem_closedBall_zero_iff.mpr h1)).trans (le_max_left _ _)
      · change ‖if ‖ζ‖ ≤ 1 then e false (H₁ false (x, ζ)) else e true (H₁ true (x, ζ⁻¹))‖ ≤ max C₁ C₂
        simp only [h1, ↓reduceIte]
        have hζinv_le : ‖ζ⁻¹‖ ≤ 1 := by
          rw [norm_inv]; exact le_of_lt (inv_lt_one_of_one_lt₀ (not_le.mp h1))
        exact (hC₂ ζ⁻¹ (mem_closedBall_zero_iff.mpr hζinv_le)).trans (le_max_right _ _)
    have hconst := Differentiable.apply_eq_apply_of_bounded hFx_diff hFx_bdd
    have hFx0 : Fx 0 = R x := by simp [Fx, R]
    refine ⟨fun ζ hζ => by rw [← hFx_N ζ hζ, hconst ζ 0, hFx0], fun ξ hξ => ?_⟩
    by_cases hξ0 : ξ = 0
    · subst hξ0
      have hcont_S : ContinuousAt (fun w : ℂ => e true (H₁ true (x, w))) 0 := by
        have hH_c : ContinuousAt (fun w : ℂ => H₁ true (x, w)) 0 :=
          ContinuousAt.comp (g := H₁ true) (f := fun w : ℂ => (x, w))
            ((hE2₀.2.2.2.2.2.1 true).2.1 (x, 0) ⟨hx_r₀, mem_ball_self (by norm_num)⟩).continuousAt
            (continuousAt_const.prodMk continuousAt_id)
        have he_c : ContinuousAt (e true) (H₁ true (x, 0)) :=
          ((he_diff true).differentiableAt ((qcr_e1QuotientBox_open δ_B R_B).mem_nhds
            (hH_in_B true x hx 0 (mem_closedBall_self (by linarith))))).continuousAt
        exact ContinuousAt.comp (g := e true) (f := fun w : ℂ => H₁ true (x, w)) he_c hH_c
      have htend : Filter.Tendsto (fun n : ℕ => ((n : ℂ) + 2)⁻¹) Filter.atTop (𝓝 (0 : ℂ)) := by
        have hreal : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hcomp := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hreal
        rw [Complex.ofReal_zero] at hcomp
        exact hcomp.congr fun n => by dsimp only [Function.comp_apply]; push_cast; rfl
      have hval_seq : ∀ᶠ n : ℕ in Filter.atTop,
          e true (H₁ true (x, ((n : ℂ) + 2)⁻¹)) = R x := by
        refine Filter.Eventually.of_forall fun n => ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hnorm : ‖((n : ℂ) + 2)‖ = (n : ℝ) + 2 := by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_add,
            Complex.norm_real, Real.norm_of_nonneg (le_of_lt hn_pos)]
        have hgt : R₁⁻¹ < ‖((n : ℂ) + 2)‖ := by
          rw [hnorm]; have : R₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR₁_gt1; linarith
        have h1 := hFx_S ((n : ℂ) + 2) hgt
        rw [← h1, hconst ((n : ℂ) + 2) 0, hFx0]
      exact tendsto_nhds_unique (hcont_S.tendsto.comp htend)
        (tendsto_const_nhds.congr' (hval_seq.mono fun _ h => h.symm))
    · have hgt : R₁⁻¹ < ‖ξ⁻¹‖ := by
        rw [norm_inv]
        have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
        exact inv_strictAnti₀ hξ_pos (mem_ball_zero_iff.mp hξ)
      have h1 := hFx_S ξ⁻¹ hgt
      rw [inv_inv] at h1
      rw [← h1, hconst ξ⁻¹ 0, hFx0]
  have hR_const : ∀ x ∈ ball (0 : Point) δ_R, R x = R 0 := by
    have hR_diff : ∀ x ∈ ball (0 : Point) δ_R, DifferentiableAt ℂ R x ∧ fderiv ℂ R x = 0 := by
      intro x hx
      have hx_r₀ : x ∈ ball (0 : Point) r₀ := ball_subset_ball (hδR_le.trans (le_of_lt hE2₀.2.2.1)) hx
      have hx_R₀₀ : x ∈ ball (0 : Point) R₀₀ :=
        ball_subset_ball (by linarith [hE2₀.2.1, hE2₀.2.2.1, hE2₀.2.2.2.1]) hx_r₀
      have hx_ρ₁ : x ∈ ball (0 : Point) ρ₁ := ball_subset_ball hR₀₀_le hx_R₀₀
      have hR_d : DifferentiableAt ℂ R x := by
        have hH_d : DifferentiableAt ℂ (fun y : Point => H₁ false (y, 0)) x :=
          ((hE2₀.2.2.2.2.2.1 false).2.1 (x, 0)
            ⟨hx_r₀, mem_ball_self (by norm_num)⟩).differentiableAt.comp x
            (differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ)))
        have he_d : DifferentiableAt ℂ (e false) (H₁ false (x, 0)) :=
          (he_diff false).differentiableAt ((qcr_e1QuotientBox_open δ_B R_B).mem_nhds
            (hH_in_B false x hx 0 (mem_closedBall_self (by linarith))))
        exact he_d.comp x hH_d
      refine ⟨hR_d, ?_⟩
      have hkill_norm : ∀ (a : Bool) (A : SpinIndex),
          fderiv ℂ R x (e1AlphaFieldNorm h₁ E₁ a A (x, 0)).1 = 0 := by
        intro a A
        have hev : (fun p : Point × ℂ => R p.1) =ᶠ[𝓝 (x, (0 : ℂ))] fun p => e a (H₁ a p) := by
          have hmem : ball (0 : Point) δ_R ×ˢ ball (0 : ℂ) R₁ ∈ 𝓝 (x, (0 : ℂ)) :=
            (isOpen_ball.prod isOpen_ball).mem_nhds ⟨hx, mem_ball_self (by linarith)⟩
          refine Filter.eventually_of_mem hmem fun p hp => ?_
          cases a
          · exact ((hLiouville p.1 hp.1).1 p.2 hp.2).symm
          · exact ((hLiouville p.1 hp.1).2 p.2 hp.2).symm
        have hLHS_fd : HasFDerivAt (fun p : Point × ℂ => R p.1)
            ((fderiv ℂ R x).comp (ContinuousLinearMap.fst ℂ Point ℂ)) (x, 0) :=
          HasFDerivAt.comp (g := R) (f := Prod.fst) (x, (0 : ℂ)) hR_d.hasFDerivAt hasFDerivAt_fst
        have hH_d : DifferentiableAt ℂ (H₁ a) (x, 0) :=
          ((hE2₀.2.2.2.2.2.1 a).2.1 (x, 0) ⟨hx_r₀, mem_ball_self (by norm_num)⟩).differentiableAt
        have he_d : DifferentiableAt ℂ (e a) (H₁ a (x, 0)) :=
          (he_diff a).differentiableAt ((qcr_e1QuotientBox_open δ_B R_B).mem_nhds
            (hH_in_B a x hx 0 (mem_closedBall_self (by linarith))))
        have hRHS_fd : HasFDerivAt (fun p : Point × ℂ => e a (H₁ a p))
            ((fderiv ℂ (e a) (H₁ a (x, 0))).comp (fderiv ℂ (H₁ a) (x, 0))) (x, 0) :=
          he_d.hasFDerivAt.comp (x, (0 : ℂ)) hH_d.hasFDerivAt
        have hfd_eq := hev.fderiv_eq (𝕜 := ℂ)
        rw [hLHS_fd.fderiv, hRHS_fd.fderiv] at hfd_eq
        have happ := congrArg (fun L : (Point × ℂ) →L[ℂ] ℂ => L (e1AlphaFieldNorm h₁ E₁ a A (x, 0))) hfd_eq
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst'] at happ
        rw [(hE2₀.2.2.2.2.2.1 a).2.2.2.2.1 (x, 0) ⟨hx_r₀, mem_ball_self (by norm_num)⟩ A,
          map_zero] at happ
        exact happ
      have hkill_space : ∀ (a : Bool) (C : SpinIndex),
          fderiv ℂ R x (e1AlphaSpaceVec E₁ a C (x, 0)) = 0 := by
        intro a C
        have hdet_nz : (e1AlphaFreeMinor E₁ a (x, 0)).det ≠ 0 :=
          (hE2₀.1.2 a (x, 0) hx_R₀₀ (mem_ball_self (by norm_num))).1
        have hM_inv : (e1AlphaFreeMinor E₁ a (x, 0))⁻¹ * e1AlphaFreeMinor E₁ a (x, 0) = 1 :=
          Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_nz)
        have hcomb : ∑ A : SpinIndex,
            (e1AlphaFreeMinor E₁ a (x, 0) A C) • (e1AlphaFieldNorm h₁ E₁ a A (x, 0)).1 =
            e1AlphaSpaceVec E₁ a C (x, 0) := by
          have hfst : ∀ A : SpinIndex, (e1AlphaFieldNorm h₁ E₁ a A (x, 0)).1 =
              ∑ D : SpinIndex, ((e1AlphaFreeMinor E₁ a (x, 0))⁻¹ D A) •
                e1AlphaSpaceVec E₁ a D (x, 0) :=
            fun A => by simp [e1AlphaFieldNorm, e1AlphaField, e1AlphaHorizLift]
          simp_rw [hfst, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          have hinner : ∀ D : SpinIndex,
              (∑ A : SpinIndex, (e1AlphaFreeMinor E₁ a (x, 0) A C *
                (e1AlphaFreeMinor E₁ a (x, 0))⁻¹ D A) • e1AlphaSpaceVec E₁ a D (x, 0)) =
              (if D = C then (1 : ℂ) else (0 : ℂ)) • e1AlphaSpaceVec E₁ a D (x, 0) := by
            intro D
            rw [← Finset.sum_smul]
            congr 1
            have h1 := congrFun (congrFun hM_inv D) C
            simp only [Matrix.mul_apply, Matrix.one_apply] at h1
            rw [← h1]
            refine Finset.sum_congr rfl fun A _ => mul_comm _ _
          simp_rw [hinner]
          simp
        rw [← hcomb, map_sum]
        refine Finset.sum_eq_zero fun A _ => ?_
        rw [map_smul, hkill_norm a A, smul_zero]
      have hkill_col : ∀ idx : Index,
          fderiv ℂ R x ((E₁ x).mulVec (Pi.single idx (1 : ℂ))) = 0 := by
        rintro ⟨C, A'⟩
        fin_cases A'
        · have hsp : e1AlphaSpaceVec E₁ true C (x, 0) =
              -((E₁ x).mulVec (Pi.single (C, 0) (1 : ℂ))) := by
            rw [← Matrix.mulVec_neg]
            unfold e1AlphaSpaceVec
            congr 1; ext ⟨D, B'⟩
            rcases qcr_e1AlphaPiUp_true 0 with ⟨h0, h1⟩
            fin_cases B' <;> by_cases hDC : D = C <;> simp [h0, h1, hDC]
          have hk := hkill_space true C
          rw [hsp, map_neg, neg_eq_zero] at hk
          exact hk
        · have hsp : e1AlphaSpaceVec E₁ false C (x, 0) =
              (E₁ x).mulVec (Pi.single (C, 1) (1 : ℂ)) := by
            unfold e1AlphaSpaceVec
            congr 1; ext ⟨D, B'⟩
            rcases qcr_e1AlphaPiUp_false 0 with ⟨h0, h1⟩
            fin_cases B' <;> by_cases hDC : D = C <;> simp [h0, h1, hDC]
          have hk := hkill_space false C
          rwa [hsp] at hk
      ext v
      have hE_unit : IsUnit (E₁ x).det := qcr_frame_isUnit_det (hE₁.2 x hx_ρ₁).2.1
      have hv_eq : v = ∑ idx : Index,
          (((E₁ x)⁻¹.mulVec v) idx) • (E₁ x).mulVec (Pi.single idx (1 : ℂ)) := by
        have h1 : (E₁ x) * (E₁ x)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hE_unit
        have h2 : (E₁ x)⁻¹.mulVec v =
            ∑ idx : Index, (((E₁ x)⁻¹.mulVec v) idx) • (Pi.single idx (1 : ℂ) : Point) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have h3 : (E₁ x).mulVec ((E₁ x)⁻¹.mulVec v) =
            (E₁ x).mulVec (∑ idx : Index,
              (((E₁ x)⁻¹.mulVec v) idx) • (Pi.single idx (1 : ℂ) : Point)) :=
          congrArg (E₁ x).mulVec h2
        calc
          v = (1 : Matrix Index Index ℂ).mulVec v := (Matrix.one_mulVec v).symm
          _ = (E₁ x).mulVec ((E₁ x)⁻¹.mulVec v) := by rw [← h1, Matrix.mulVec_mulVec]
          _ = (E₁ x).mulVec (∑ idx : Index,
                (((E₁ x)⁻¹.mulVec v) idx) • (Pi.single idx (1 : ℂ) : Point)) := h3
          _ = _ := by rw [Matrix.mulVec_sum]; simp_rw [Matrix.mulVec_smul]
      rw [hv_eq, map_sum, zero_apply]
      refine Finset.sum_eq_zero fun idx _ => ?_
      rw [map_smul, hkill_col idx, smul_zero]
    intro x hx
    exact (convex_ball (0 : Point) δ_R).is_const_of_fderivWithin_eq_zero
      (fun y hy => (hR_diff y hy).1.differentiableWithinAt)
      (fun y hy => by
        rw [fderivWithin_of_isOpen isOpen_ball hy]
        exact (hR_diff y hy).2)
      hx (mem_ball_self hδR_pos)
  set c : ℂ := R 0
  have he_const : ∀ a, ∀ z ∈ e1QuotientBox δ_B R_B, e a z = c := by
    intro a
    refine qcr_star_identity hδ_B (by linarith) (he_diff a) (differentiableOn_const c) ?_
    have hsec_cont : ContinuousAt (e1AlphaSection a) (0 : Fin 3 → ℂ) :=
      (qcr_e1AlphaSection_cont a).continuousAt
    have hsec0 : e1AlphaSection a (0 : Fin 3 → ℂ) = ((0 : Point), (0 : ℂ)) := by
      cases a <;> apply Prod.ext
      · ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [e1AlphaSection, e1AlphaMkPoint]
      · simp [e1AlphaSection]
      · ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [e1AlphaSection, e1AlphaMkPoint]
      · simp [e1AlphaSection]
    have h0B : (0 : Fin 3 → ℂ) ∈ e1QuotientBox δ_B R_B := by
      simp [e1QuotientBox, hδ_B, show 0 < R_B by linarith]
    have hprod_nhds : ball (0 : Point) δ_R ×ˢ ball (0 : ℂ) R₁ ∈ 𝓝 (e1AlphaSection a (0 : Fin 3 → ℂ)) := by
      rw [hsec0]
      exact (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hδR_pos, mem_ball_self (by linarith)⟩
    have hmem : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℂ),
        z ∈ e1QuotientBox δ_B R_B ∧
        e1AlphaSection a z ∈ ball (0 : Point) δ_R ×ˢ ball (0 : ℂ) R₁ :=
      Filter.Eventually.and ((qcr_e1QuotientBox_open δ_B R_B).mem_nhds h0B)
        (hsec_cont.eventually hprod_nhds)
    refine hmem.mono fun z hz => ?_
    rcases hz with ⟨hzB, hsec_in⟩
    have hHz : H₁ a (e1AlphaSection a z) = z :=
      ((hE2₀.2.2.2.2.2.1 a).2.2.1 z (hB_sub_U₀ a hzB)).2.2.2
    rw [← hHz]
    cases a
    · rw [(hLiouville _ hsec_in.1).1 _ hsec_in.2, hR_const _ hsec_in.1]
    · rw [(hLiouville _ hsec_in.1).2 _ hsec_in.2, hR_const _ hsec_in.1]
  have hc_sq : c ^ 2 = 1 := by
    rcases hObj₁.1.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hκ₁_tr, _, _, hκ₁_cal⟩
    rcases hObj₂.1.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hκ₂_cal⟩
    have h0B : (![0, 0, 0] : Fin 3 → ℂ) ∈ e1QuotientBox δ_B R_B :=
      qcr_e1QuotientBox_central hδ_B (by rw [norm_zero]; linarith)
    have h0U₀ : (![0, 0, 0] : Fin 3 → ℂ) ∈ U₀ false := hB_sub_U₀ false h0B
    have h0U₁ : (![0, 0, 0] : Fin 3 → ℂ) ∈ U₁ false := (hU₀_sub false).1 h0U₀
    have h0U₂ : (![0, 0, 0] : Fin 3 → ℂ) ∈ U₂ false := (hU₀_sub false).2 h0U₀
    have h0_sky₁ : e1QuotientSkyLine H₁ 0 false 0 = (false, ![0, 0, 0]) := by
      unfold e1QuotientSkyLine
      simp [(hE2₀.2.2.2.2.2.2.2.2.2.1 false 0 (mem_ball_self (by norm_num))).1]
    have h0_sky₂ : e1QuotientSkyLine H₂ 0 false 0 = (false, ![0, 0, 0]) := by
      unfold e1QuotientSkyLine
      have hH0 : H₂ false (0, 0) = H₁ false (0, 0) :=
        (hH_eq false (0, 0) ⟨mem_ball_self (lt_trans hE2₀.2.1 hE2₀.2.2.1), mem_ball_self (by norm_num)⟩).symm
      simp [hH0, (hE2₀.2.2.2.2.2.2.2.2.2.1 false 0 (mem_ball_self (by norm_num))).1]
    have hin₁ : AtlasInChart O₁ (e1QuotientSkyLine H₁ 0 false 0) false := by
      rw [h0_sky₁]; change ![0, 0, 0] ∈ O₁ false false; rw [(hA₁.2.2.1 false).1]; exact h0U₁
    have hin₂ : AtlasInChart O₂ (e1QuotientSkyLine H₂ 0 false 0) false := by
      rw [h0_sky₂]; change ![0, 0, 0] ∈ O₂ false false; rw [(hA₂.2.2.1 false).1]; exact h0U₂
    have hac₁ : atlasCoord φ₁ (e1QuotientSkyLine H₁ 0 false 0) false = ![0, 0, 0] := by
      rw [h0_sky₁]; exact (hA₁.2.2.1 false).2 _ h0U₁
    have hac₂ : atlasCoord φ₂ (e1QuotientSkyLine H₂ 0 false 0) false = ![0, 0, 0] := by
      rw [h0_sky₂]; exact (hA₂.2.2.1 false).2 _ h0U₂
    have hκ_eq : κ₁ false 0 false = c * κ₂ false 0 false := by
      rcases hB_cov false ![0, 0, 0] h0B with ⟨h0V, h0Ch, _⟩ | ⟨h0O, hφV, hφCh, _⟩
      · have h1 := hE_κ false 0 false false hin₁ (by rw [hac₁]; exact h0V)
          (by rw [hac₁]; exact h0Ch) hin₂
        rw [hac₁] at h1
        rw [h1, ← he_branch1 false ![0, 0, 0] h0V h0Ch, he_const false ![0, 0, 0] h0B]
      · have hin₁T : AtlasInChart O₁ (e1QuotientSkyLine H₁ 0 false 0) true := by
          rw [h0_sky₁]; exact h0O
        have hac₁T : atlasCoord φ₁ (e1QuotientSkyLine H₁ 0 false 0) true = φ₁ false true ![0, 0, 0] := by
          rw [h0_sky₁]; rfl
        have h1 := hE_κ false 0 true false hin₁T (by rw [hac₁T]; exact hφV)
          (by rw [hac₁T]; exact hφCh) hin₂
        rw [hac₁T] at h1
        have htr := hκ₁_tr false 0 false true hin₁ hin₁T
        rw [hac₁] at htr
        have hlam_nz : lam₁ false true ![0, 0, 0] ≠ 0 := by
          have hcoc := hL₁.2.2 false true false ![0, 0, 0] h0O (hA₁.2.2.2.2.1 false true h0O)
          rw [hL₁.2.1 false ![0, 0, 0] h0U₁] at hcoc
          intro h0; rw [h0, mul_zero] at hcoc; exact zero_ne_one hcoc
        have hκ_mul : κ₁ false 0 false = lam₁ false true ![0, 0, 0] * κ₁ false 0 true := by
          rw [htr, ← mul_assoc, mul_inv_cancel₀ hlam_nz, one_mul]
        have hbr : e false ![0, 0, 0] =
            E true false (φ₁ false true ![0, 0, 0]) * lam₁ false true ![0, 0, 0] :=
          he_branch2 false ![0, 0, 0] h0B h0O hφV hφCh
        rw [hκ_mul, h1, ← mul_assoc, mul_comm (lam₁ false true ![0, 0, 0]),
          ← hbr, he_const false ![0, 0, 0] h0B]
    have hvel_eq : curveVel φ₁ (e1QuotientSkyLine H₁ 0) false 0 false =
        curveVel φ₂ (e1QuotientSkyLine H₂ 0) false 0 false := by
      unfold curveVel
      refine Filter.EventuallyEq.deriv_eq ?_
      refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun ζ hζ => ?_
      have hζ_le : ‖ζ‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.mp hζ)
      have hζ_43 : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := by rw [mem_ball_zero_iff]; linarith
      have hH₁ζ := hE2₀.2.2.2.2.2.2.2.2.2.1 false ζ hζ_43
      have hH₂ζ : H₂ false (0, ζ) = ![0, 0, ζ] := by
        rw [← hH_eq false (0, ζ) ⟨mem_ball_self (lt_trans hE2₀.2.1 hE2₀.2.2.1),
          by rw [mem_ball_zero_iff]; linarith⟩, hH₁ζ.1]
      simp only [e1QuotientSkyLine, hζ_le, ↓reduceIte, atlasCoord, hH₁ζ.1, hH₂ζ]
      rw [(hA₁.2.2.1 false).2 _ ((hU₀_sub false).1 hH₁ζ.2),
        (hA₂.2.2.1 false).2 _ ((hU₀_sub false).2 hH₁ζ.2)]
    have hcal₁ := hκ₁_cal false 0 false hin₁
    have hcal₂ := hκ₂_cal false 0 false hin₂
    rw [hac₁] at hcal₁; rw [hac₂] at hcal₂
    simp only [Bool.false_eq_true, ↓reduceIte] at hcal₁ hcal₂
    rw [hκ_eq, hvel_eq, hτ_eq false ![0, 0, 0] h0U₀] at hcal₁
    have h1 : c ^ 2 * (-1 : ℂ) = -1 := by
      calc
        c ^ 2 * (-1 : ℂ) = c ^ 2 * (κ₂ false 0 false ^ 2 *
            τ₂ false ![0, 0, 0] (curveVel φ₂ (e1QuotientSkyLine H₂ 0) false 0 false)) := by
          rw [hcal₂]
        _ = (c * κ₂ false 0 false) ^ 2 *
            τ₂ false ![0, 0, 0] (curveVel φ₂ (e1QuotientSkyLine H₂ 0) false 0 false) := by ring
        _ = -1 := hcal₁
    linear_combination -h1
  exact ⟨c, hc_sq, fun a z hzB i i' y hyV hsame hyCh => by
    rw [he_general a z hzB i i' y hyV hsame hyCh, he_const a z hzB]⟩

private theorem qcr_H_comp_Γ {h : MetricField} {E : Point → Matrix Index Index ℂ}
    {R₀ r ε : ℝ} {U : Bool → Set (Fin 3 → ℂ)} {O : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hE2 : IsE2ShortLeafData h E R₀ r ε U O φ H Γ)
    {a : Bool} {z : Fin 3 → ℂ} {lam : Fin 2 → ℂ}
    (hz : z ∈ U a) (hlam : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r))
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (Γ a ((s : ℂ) • lam) z).1 ∈ ball (0 : Point) r) :
    H a (Γ a lam z) = z := by
  let g : ℝ → Fin 3 → ℂ := fun t => H a (Γ a ((t : ℂ) • lam) z)
  have hg_deriv0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have htl : (t : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) (2 * r) := by
      rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      have hln := mem_ball_zero_iff.mp hlam
      have : t * ‖lam‖ ≤ 1 * ‖lam‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      linarith
    set q := Γ a ((t : ℂ) • lam) z
    have hq1 : q.1 ∈ ball (0 : Point) r := hseg t ht
    have hq2 : q.2 ∈ ball (0 : ℂ) 2 := ((hE2.2.2.2.2.2.1 a).2.2.2.1 z hz _ htl).2.1
    have hΓ_fd := ((hE2.2.2.2.2.2.1 a).2.2.2.1 z hz _ htl).2.2.2
    have hline : HasDerivAt (fun τ : ℝ => (τ : ℂ) • lam) lam t := by
      have heq : (fun τ : ℝ => (τ : ℂ) • lam) = fun τ : ℝ => τ • lam := by
        funext τ; ext A; simp [Complex.real_smul]
      rw [heq]; simpa using (hasDerivAt_id t).smul_const lam
    have hq_deriv : HasDerivAt (fun τ : ℝ => Γ a ((τ : ℂ) • lam) z)
        (lam 0 • e1AlphaFieldNorm h E a 0 q + lam 1 • e1AlphaFieldNorm h E a 1 q) t := by
      have h1 := (hΓ_fd.restrictScalars ℝ).comp_hasDerivAt t hline
      exact h1.congr_deriv (by simp [q])
    have hH_fd : HasFDerivAt (H a) (fderiv ℂ (H a) q) q :=
      ((hE2.2.2.2.2.2.1 a).2.1 q ⟨hq1, hq2⟩).differentiableAt.hasFDerivAt
    have hcomp := (hH_fd.restrictScalars ℝ).comp_hasDerivAt t hq_deriv
    refine hcomp.congr_deriv ?_
    change fderiv ℂ (H a) q (lam 0 • e1AlphaFieldNorm h E a 0 q +
      lam 1 • e1AlphaFieldNorm h E a 1 q) = 0
    rw [map_add, map_smul, map_smul,
      (hE2.2.2.2.2.2.1 a).2.2.2.2.1 q ⟨hq1, hq2⟩ 0,
      (hE2.2.2.2.2.2.1 a).2.2.2.2.1 q ⟨hq1, hq2⟩ 1]
    simp
  have hg_eq : g 1 = g 0 :=
    (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hg_deriv0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have h1 := (hg_deriv0 t ht).hasFDerivAt.hasFDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
        rw [h1.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]; ext; simp)
      ⟨zero_le_one, le_refl 1⟩ ⟨le_refl 0, zero_le_one⟩
  have hg1 : g 1 = H a (Γ a lam z) := by dsimp only [g]; rw [Complex.ofReal_one, one_smul]
  have hg0 : g 0 = z := by
    dsimp only [g]; rw [Complex.ofReal_zero, zero_smul,
      ((hE2.2.2.2.2.2.1 a).2.2.1 z hz).1, ((hE2.2.2.2.2.2.1 a).2.2.1 z hz).2.2.2]
  rw [← hg1, hg_eq, hg0]

private theorem qcr_forward_F_id
    {h₁ h₂ : MetricField} {ρ₁ R₀₁ r₁ ε₁ R₀₂ r₂ ε₂ R₀₀ r₀ ε₀ : ℝ}
    {E₁ E₂ : Point → Matrix Index Index ℂ}
    {U₁ U₂ U₀ : Bool → Set (Fin 3 → ℂ)}
    {O₁ O₂ O₀ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₁ φ₂ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₁ H₂ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₁ Γ₂ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    {ψ : Point → Point}
    {V : Bool → Set (Fin 3 → ℂ)}
    {f : Bool × (Fin 3 → ℂ) → Bool × (Fin 3 → ℂ)}
    (hE₁ : IsRadialFrameOn h₁ ρ₁ E₁) (hR₀₀_le_ρ₁ : R₀₀ ≤ ρ₁)
    (hE2₁ : IsE2ShortLeafData h₁ E₁ R₀₁ r₁ ε₁ U₁ O₁ φ₁ H₁ Γ₁)
    (hE2₂ : IsE2ShortLeafData h₂ E₂ R₀₂ r₂ ε₂ U₂ O₂ φ₂ H₂ Γ₂)
    (hE2₀ : IsE2ShortLeafData h₁ E₁ R₀₀ r₀ ε₀ U₀ O₀ φ₁ H₁ Γ₁)
    (hA₁ : IsHoloAtlas 3 U₁ O₁ φ₁) (hA₂ : IsHoloAtlas 3 U₂ O₂ φ₂)
    (hr₀_le_min : r₀ ≤ min r₁ r₂)
    (hU₀_sub : ∀ a, U₀ a ⊆ U₁ a ∧ U₀ a ⊆ U₂ a)
    (hH_eq : ∀ a, ∀ p ∈ ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2, H₁ a p = H₂ a p)
    (hV_nbhd : IsAtlasNbhd U₁ O₁ φ₁ V {p | ∃ a ζ, p = e1QuotientSkyLine H₁ 0 a ζ})
    (hf_map : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f)
    (hsky : ∀ᶠ x in 𝓝 (0 : Point), ∃ r : Bool → ℂ → Bool × ℂ, ∀ a ζ,
      AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (e1QuotientSkyLine H₁ x a ζ)
        (e1QuotientSkyLine H₂ (ψ x) (r a ζ).1 (r a ζ).2))
    (hcent : ∀ a ζ, AtlasMapsTo O₁ φ₁ O₂ φ₂ V f
      (e1QuotientSkyLine H₁ 0 a ζ) (e1QuotientSkyLine H₂ 0 a ζ))
    (hψ_id : ψ =ᶠ[𝓝 (0 : Point)] id) :
    ∃ δ_B R_B : ℝ, 0 < δ_B ∧ 1 < R_B ∧ R_B < 4 / 3 ∧
      (∀ a, e1QuotientBox δ_B R_B ⊆ U₀ a) ∧
      (∀ a, ∀ z ∈ e1QuotientBox δ_B R_B,
        (z ∈ V a ∧ AtlasInChart O₂ (f (a, z)) a ∧ atlasCoord φ₂ (f (a, z)) a = z) ∨
        (z ∈ O₁ a (!a) ∧ φ₁ a (!a) z ∈ V (!a) ∧
          AtlasInChart O₂ (f (!a, φ₁ a (!a) z)) a ∧
          atlasCoord φ₂ (f (!a, φ₁ a (!a) z)) a = z)) := by
  classical
  have hopen_dom : ∀ i i', IsOpen {y | y ∈ V i ∧ AtlasInChart O₂ (f (i, y)) i'} := by
    intro i i'
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyV, hyCh⟩
    obtain ⟨j, hj⟩ := hf_map.2 (i, y) hyV
    have hi' := qcr_isAtlasHolAt_change_chart hA₂ hj hyCh
    exact Filter.inter_mem ((hV_nbhd.1 i).1.mem_nhds hyV) hi'.1
  let W_dom : Bool → Set (Fin 3 → ℂ) := fun a =>
    U₀ a ∩ ({z | z ∈ V a ∧ AtlasInChart O₂ (f (a, z)) a} ∪
      {z ∈ O₁ a (!a) | φ₁ a (!a) z ∈ V (!a) ∧ AtlasInChart O₂ (f (!a, φ₁ a (!a) z)) a})
  have hW_open : ∀ a, IsOpen (W_dom a) := by
    intro a
    have hS2 : IsOpen {z ∈ O₁ a (!a) | φ₁ a (!a) z ∈ V (!a) ∧
        AtlasInChart O₂ (f (!a, φ₁ a (!a) z)) a} :=
      (hA₁.2.2.2.1 a (!a)).continuousOn.isOpen_inter_preimage
        (hA₁.2.1 a (!a)).1 (hopen_dom (!a) a)
    exact (hE2₀.2.2.2.2.1.1 a).inter ((hopen_dom a a).union hS2)
  have hW_central : ∀ a, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ![0, 0, ζ] ∈ W_dom a := by
    intro a ζ hζ
    have hζ_43 : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := by rw [mem_ball_zero_iff]; linarith
    have hH0 := hE2₀.2.2.2.2.2.2.2.2.2.1 a ζ hζ_43
    have hH0₂ : H₂ a (0, ζ) = ![0, 0, ζ] := by
      rw [← hH_eq a (0, ζ) ⟨mem_ball_self (lt_of_lt_of_le (lt_trans hE2₀.2.1 hE2₀.2.2.1) hr₀_le_min),
        by rw [mem_ball_zero_iff]; linarith⟩, hH0.1]
    have hsky1 : e1QuotientSkyLine H₁ 0 a ζ = (a, ![0, 0, ζ]) := by
      unfold e1QuotientSkyLine; simp only [hζ, ↓reduceIte, hH0.1]
    have hsky2 : e1QuotientSkyLine H₂ 0 a ζ = (a, ![0, 0, ζ]) := by
      unfold e1QuotientSkyLine; simp only [hζ, ↓reduceIte, hH0₂]
    obtain ⟨p₀, hp₀_same, hp₀_V, hp₀_img⟩ := hcent a ζ
    rw [hsky1] at hp₀_same; rw [hsky2] at hp₀_img
    refine ⟨hH0.2, ?_⟩
    by_cases hp1 : p₀.1 = a
    · left
      have hp2 : p₀.2 = ![0, 0, ζ] := by
        have h := hp₀_same.2; rw [hp1, (hA₁.2.2.1 a).2 _ ((hU₀_sub a).1 hH0.2)] at h
        exact h.symm
      have hp_eq : p₀ = (a, ![0, 0, ζ]) := Prod.ext hp1 hp2
      rw [hp_eq] at hp₀_V hp₀_img
      exact ⟨hp₀_V, hp₀_img.1⟩
    · right
      have hp1' : p₀.1 = !a := qcr_bool_ne (Ne.symm hp1)
      have hO : ![0, 0, ζ] ∈ O₁ a (!a) := by have := hp₀_same.1; rwa [hp1'] at this
      have hp2 : p₀.2 = φ₁ a (!a) ![0, 0, ζ] := by
        have := hp₀_same.2; dsimp only at this; rw [hp1'] at this; exact this.symm
      have hp_eq : p₀ = (!a, φ₁ a (!a) ![0, 0, ζ]) := Prod.ext hp1' hp2
      rw [hp_eq] at hp₀_V hp₀_img
      exact ⟨hO, hp₀_V, hp₀_img.1⟩
  obtain ⟨δ_N, ρ_N, hδN_pos, hρN_gt1, hBN_sub⟩ :=
    qcr_e1QuotientBox_sub_open (hW_open false) (le_refl 1) (hW_central false)
  obtain ⟨δ_S, ρ_S, hδS_pos, hρS_gt1, hBS_sub⟩ :=
    qcr_e1QuotientBox_sub_open (hW_open true) (le_refl 1) (hW_central true)
  let δ_B : ℝ := min δ_N δ_S
  let R_B : ℝ := min (min ρ_N ρ_S) (6 / 5 : ℝ)
  have hδB_pos : 0 < δ_B := lt_min hδN_pos hδS_pos
  have hRB_gt1 : 1 < R_B := lt_min (lt_min hρN_gt1 hρS_gt1) (by norm_num)
  have hRB_lt43 : R_B < 4 / 3 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hB_sub_W : ∀ a, e1QuotientBox δ_B R_B ⊆ W_dom a := by
    intro a z hz
    cases a
    · exact hBN_sub ⟨lt_of_lt_of_le hz.1 (min_le_left _ _),
        lt_of_lt_of_le hz.2.1 (min_le_left _ _),
        lt_of_lt_of_le hz.2.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
    · exact hBS_sub ⟨lt_of_lt_of_le hz.1 (min_le_right _ _),
        lt_of_lt_of_le hz.2.1 (min_le_right _ _),
        lt_of_lt_of_le hz.2.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hB_sub_U₀ : ∀ a, e1QuotientBox δ_B R_B ⊆ U₀ a := fun a z hz => (hB_sub_W a hz).1
  let F : Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun a z =>
    if z ∈ V a ∧ AtlasInChart O₂ (f (a, z)) a then atlasCoord φ₂ (f (a, z)) a
    else atlasCoord φ₂ (f (!a, φ₁ a (!a) z)) a
  have hF_b1 : ∀ a z, z ∈ V a → AtlasInChart O₂ (f (a, z)) a → F a z = atlasCoord φ₂ (f (a, z)) a := by
    intro a z h1 h2; dsimp only [F]; simp only [h1, h2, and_self, ↓reduceIte]
  have hF_b2 : ∀ a z, z ∈ O₁ a (!a) → φ₁ a (!a) z ∈ V (!a) →
      AtlasInChart O₂ (f (!a, φ₁ a (!a) z)) a →
      F a z = atlasCoord φ₂ (f (!a, φ₁ a (!a) z)) a := by
    intro a z hO hφV hφCh
    by_cases h1 : z ∈ V a ∧ AtlasInChart O₂ (f (a, z)) a
    · dsimp only [F]; simp only [h1.1, h1.2, and_self, ↓reduceIte]
      have hsame_f := hf_map.1 (a, z) (!a, φ₁ a (!a) z) h1.1 hφV ⟨hO, rfl⟩
      exact (qcr_atlasSame_inChart hA₂ hsame_f h1.2).2.symm
    · dsimp only [F]; simp only [h1, ↓reduceIte]
  have hF_diff : ∀ a, DifferentiableOn ℂ (F a) (e1QuotientBox δ_B R_B) := by
    intro a z hzB
    rcases (hB_sub_W a hzB).2 with ⟨hzV, hzCh⟩ | ⟨hzO, hφV, hφCh⟩
    · obtain ⟨j, hj⟩ := hf_map.2 (a, z) hzV
      have hja := qcr_isAtlasHolAt_change_chart hA₂ hj hzCh
      have hS_nhds : {y | y ∈ V a ∧ AtlasInChart O₂ (f (a, y)) a} ∈ 𝓝 z :=
        (hopen_dom a a).mem_nhds ⟨hzV, hzCh⟩
      exact (hja.2.congr_of_eventuallyEq (Filter.eventually_of_mem hS_nhds
        fun y hy => hF_b1 a y hy.1 hy.2)).differentiableWithinAt
    · obtain ⟨j, hj⟩ := hf_map.2 (!a, φ₁ a (!a) z) hφV
      have hja := qcr_isAtlasHolAt_change_chart hA₂ hj hφCh
      have hφ_d : DifferentiableAt ℂ (φ₁ a (!a)) z :=
        (hA₁.2.2.2.1 a (!a)).differentiableAt ((hA₁.2.1 a (!a)).1.mem_nhds hzO)
      have hS_nhds : {y | y ∈ V (!a) ∧ AtlasInChart O₂ (f (!a, y)) a} ∈ 𝓝 (φ₁ a (!a) z) :=
        (hopen_dom (!a) a).mem_nhds ⟨hφV, hφCh⟩
      have hnbhd : ∀ᶠ y in 𝓝 z, y ∈ O₁ a (!a) ∧ φ₁ a (!a) y ∈ V (!a) ∧
          AtlasInChart O₂ (f (!a, φ₁ a (!a) y)) a :=
        Filter.Eventually.and ((hA₁.2.1 a (!a)).1.mem_nhds hzO) (hφ_d.continuousAt.eventually hS_nhds)
      exact ((hja.2.comp z hφ_d).congr_of_eventuallyEq (hnbhd.mono fun y hy =>
        hF_b2 a y hy.1 hy.2.1 hy.2.2)).differentiableWithinAt
  have hF_id : ∀ a, ∀ z ∈ e1QuotientBox δ_B R_B, F a z = z := by
    intro a
    refine qcr_star_identity_vec hδB_pos (by linarith) (hF_diff a) differentiableOn_id ?_
    have h0_eq : (0 : Fin 3 → ℂ) = ![0, 0, 0] := by ext k; fin_cases k <;> rfl
    have h0_notO₁ : (0 : Fin 3 → ℂ) ∉ O₁ a (!a) := by
      intro hO
      have h1 := (hE2₁.2.2.2.2.2.2.1 a 0 hO).1
      have h2 : (e1AlphaSection a (0 : Fin 3 → ℂ)).2 = 0 := by cases a <;> rfl
      exact h1 h2
    have h0B : (0 : Fin 3 → ℂ) ∈ e1QuotientBox δ_B R_B := by
      rw [h0_eq]; exact qcr_e1QuotientBox_central hδB_pos (by rw [norm_zero]; linarith)
    have h0_b1 : (0 : Fin 3 → ℂ) ∈ V a ∧ AtlasInChart O₂ (f (a, 0)) a := by
      rcases (hB_sub_W a h0B).2 with h1 | h2
      · exact h1
      · exact (h0_notO₁ h2.1).elim
    have hF0 : F a 0 = 0 := by
      rw [hF_b1 a 0 h0_b1.1 h0_b1.2]
      obtain ⟨p₀, hp₀_same, hp₀_V, hp₀_img⟩ := hcent a 0
      have hH0₁ : H₁ a (0, 0) = 0 := by
        rw [(hE2₀.2.2.2.2.2.2.2.2.2.1 a 0 (mem_ball_self (by norm_num))).1, ← h0_eq]
      have hH0₂ : H₂ a (0, 0) = 0 := by
        rw [← hH_eq a (0, 0) ⟨mem_ball_self (lt_of_lt_of_le (lt_trans hE2₀.2.1 hE2₀.2.2.1) hr₀_le_min),
          mem_ball_self (by norm_num)⟩, hH0₁]
      have hsky1 : e1QuotientSkyLine H₁ 0 a 0 = (a, 0) := by unfold e1QuotientSkyLine; simp [hH0₁]
      have hsky2 : e1QuotientSkyLine H₂ 0 a 0 = (a, 0) := by unfold e1QuotientSkyLine; simp [hH0₂]
      rw [hsky1] at hp₀_same; rw [hsky2] at hp₀_img
      have hsame_f := hf_map.1 (a, 0) p₀ h0_b1.1 hp₀_V hp₀_same
      have hsame_out := qcr_atlasSame_trans hA₂ hsame_f hp₀_img
      exact hsame_out.2
    have hF_cont0 : ContinuousAt (F a) 0 :=
      ((hF_diff a).differentiableAt ((qcr_e1QuotientBox_open δ_B R_B).mem_nhds h0B)).continuousAt
    have hU₀0 : (0 : Fin 3 → ℂ) ∈ U₀ a := hB_sub_U₀ a h0B
    have hGood_x : ∃ ε_g > 0, ε_g ≤ ε₀ ∧
        ∀ x ∈ ball (0 : Point) ε_g,
          ψ x = x ∧
          ∃ r : Bool → ℂ → Bool × ℂ, ∀ b ζ,
            AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (e1QuotientSkyLine H₁ x b ζ)
              (e1QuotientSkyLine H₂ (ψ x) (r b ζ).1 (r b ζ).2) := by
      have h1 : ∀ᶠ x in 𝓝 (0 : Point), x ∈ ball (0 : Point) ε₀ ∧ ψ x = x ∧
          ∃ r : Bool → ℂ → Bool × ℂ, ∀ b ζ,
            AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (e1QuotientSkyLine H₁ x b ζ)
              (e1QuotientSkyLine H₂ (ψ x) (r b ζ).1 (r b ζ).2) :=
        Filter.Eventually.and (isOpen_ball.mem_nhds (mem_ball_self hE2₀.2.1)) (hψ_id.and hsky)
      obtain ⟨ε_g, hεg_pos, hεg⟩ := Metric.eventually_nhds_iff_ball.mp h1
      exact ⟨min ε_g ε₀, lt_min hεg_pos hE2₀.2.1, min_le_right _ _,
        fun x hx => (hεg x (ball_subset_ball (min_le_left _ _) hx)).2⟩
    obtain ⟨ε_g, hεg_pos, hεg_le, hGood_x⟩ := hGood_x
    have hΓ_cont0 : ContinuousAt (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => Γ₁ a q.1 q.2) (0, 0) :=
      ((hE2₀.2.2.2.2.2.1 a).1 (0, 0) ⟨mem_ball_self (by linarith [hE2₀.2.1, hE2₀.2.2.1]), hU₀0⟩).continuousAt
    have hΓ00 : Γ₁ a 0 0 = ((0 : Point), (0 : ℂ)) := by
      rw [((hE2₀.2.2.2.2.2.1 a).2.2.1 0 hU₀0).1]
      cases a <;> apply Prod.ext
      · ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [e1AlphaSection, e1AlphaMkPoint]
      · simp [e1AlphaSection]
      · ext ⟨i₁, i₂⟩; fin_cases i₁ <;> fin_cases i₂ <;> simp [e1AlphaSection, e1AlphaMkPoint]
      · simp [e1AlphaSection]
    have hΓ_small : ∀ᶠ q : (Fin 2 → ℂ) × (Fin 3 → ℂ) in 𝓝 (0, 0),
        (Γ₁ a q.1 q.2).1 ∈ ball (0 : Point) ε_g ∧
        (Γ₁ a q.1 q.2).2 ∈ ball (0 : ℂ) (1 / 2 : ℝ) := by
      have h1 := (ContinuousAt.comp (g := Prod.fst) continuous_fst.continuousAt hΓ_cont0).eventually
        (isOpen_ball.mem_nhds (by change (Γ₁ a 0 0).1 ∈ ball (0 : Point) ε_g; rw [hΓ00]; exact mem_ball_self hεg_pos))
      have h2 := (ContinuousAt.comp (g := Prod.snd) continuous_snd.continuousAt hΓ_cont0).eventually
        (isOpen_ball.mem_nhds (by change (Γ₁ a 0 0).2 ∈ ball (0 : ℂ) (1 / 2 : ℝ); rw [hΓ00]; exact mem_ball_self (by norm_num)))
      exact h1.and h2
    change {q : (Fin 2 → ℂ) × (Fin 3 → ℂ) |
        (Γ₁ a q.1 q.2).1 ∈ ball (0 : Point) ε_g ∧
        (Γ₁ a q.1 q.2).2 ∈ ball (0 : ℂ) (1 / 2 : ℝ)} ∈ 𝓝 ((0 : Fin 2 → ℂ), (0 : Fin 3 → ℂ)) at hΓ_small
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hΓ_small
    obtain ⟨A_l, hAl, B_z, hBz, hAB⟩ := hΓ_small
    obtain ⟨δ_l, hδl_pos, hball_l⟩ := Metric.mem_nhds_iff.mp hAl
    obtain ⟨δ_z, hδz_pos, hball_z⟩ := Metric.mem_nhds_iff.mp hBz
    let δ_lam : ℝ := min δ_l (2 * r₀)
    have hδlam_pos : 0 < δ_lam := lt_min hδl_pos (by linarith [hE2₀.2.1, hE2₀.2.2.1])
    have hz_nhds : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℂ),
        z ∈ ball (0 : Fin 3 → ℂ) δ_z ∧
        z ∈ e1QuotientBox δ_B R_B ∧
        (z ∈ V a ∧ AtlasInChart O₂ (f (a, z)) a) ∧
        F a z ∈ U₀ a ∧ ‖F a z 2‖ < 1 / 2 := by
      have h1 : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℂ), z ∈ ball (0 : Fin 3 → ℂ) δ_z :=
        isOpen_ball.mem_nhds (mem_ball_self hδz_pos)
      have h2 : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℂ), z ∈ e1QuotientBox δ_B R_B :=
        (qcr_e1QuotientBox_open δ_B R_B).mem_nhds h0B
      have h3 : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℂ), z ∈ V a ∧ AtlasInChart O₂ (f (a, z)) a :=
        (hopen_dom a a).mem_nhds h0_b1
      have h4 : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℂ), F a z ∈ U₀ a :=
        hF_cont0.eventually ((hE2₀.2.2.2.2.1.1 a).mem_nhds (by rw [hF0]; exact hU₀0))
      have h5 : ∀ᶠ z in 𝓝 (0 : Fin 3 → ℂ), ‖F a z 2‖ < 1 / 2 :=
        (ContinuousAt.comp (g := fun y : Fin 3 → ℂ => ‖y 2‖)
          (continuous_apply 2).norm.continuousAt hF_cont0).eventually
          (isOpen_Iio.mem_nhds (by change ‖F a 0 2‖ < 1 / 2; rw [hF0]; norm_num))
      exact h1.and (h2.and (h3.and (h4.and h5)))
    filter_upwards [hz_nhds] with z ⟨hz_ball, hzB, ⟨hzV, hzCh⟩, hwU₀, hw2_lt⟩
    set w := F a z
    have hzU₀ : z ∈ U₀ a := hB_sub_U₀ a hzB
    have hΓ_fst_eq : ∀ lam ∈ ball (0 : Fin 2 → ℂ) δ_lam, (Γ₁ a lam w).1 = (Γ₁ a lam z).1 := by
      intro lam hlam
      have hlam_l : lam ∈ ball (0 : Fin 2 → ℂ) δ_l := ball_subset_ball (min_le_left _ _) hlam
      have hlam_2r : lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₀) := ball_subset_ball (min_le_right _ _) hlam
      have hseg_z : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Γ₁ a ((s : ℂ) • lam) z).1 ∈ ball (0 : Point) r₀ := by
        intro s hs
        have hsl : (s : ℂ) • lam ∈ ball (0 : Fin 2 → ℂ) δ_l := by
          rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
          have hln := mem_ball_zero_iff.mp hlam_l
          have : s * ‖lam‖ ≤ 1 * ‖lam‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
          linarith
        have hxε : (Γ₁ a ((s : ℂ) • lam) z).1 ∈ ball (0 : Point) ε_g :=
          (hAB (Set.mk_mem_prod (hball_l hsl) (hball_z hz_ball))).1
        exact ball_subset_ball (hεg_le.trans (le_of_lt hE2₀.2.2.1)) hxε
      have hHz : H₁ a (Γ₁ a lam z) = z := qcr_H_comp_Γ hE2₀ hzU₀ hlam_2r hseg_z
      set x := (Γ₁ a lam z).1
      set ζ := (Γ₁ a lam z).2
      have hx_g : x ∈ ball (0 : Point) ε_g :=
        (hAB (Set.mk_mem_prod (hball_l hlam_l) (hball_z hz_ball))).1
      have hζ_half : ζ ∈ ball (0 : ℂ) (1 / 2 : ℝ) :=
        (hAB (Set.mk_mem_prod (hball_l hlam_l) (hball_z hz_ball))).2
      have hζ_le1 : ‖ζ‖ ≤ 1 := by have := mem_ball_zero_iff.mp hζ_half; linarith
      obtain ⟨hψx, r, hr⟩ := hGood_x x hx_g
      have hsky_eq : e1QuotientSkyLine H₁ x a ζ = (a, z) := by
        unfold e1QuotientSkyLine; simp only [hζ_le1, ↓reduceIte]; exact Prod.ext rfl hHz
      have hmap := hr a ζ
      rw [hsky_eq, hψx] at hmap
      obtain ⟨p₀, hp₀_same, hp₀_V, hp₀_img⟩ := hmap
      have hsame_f := hf_map.1 (a, z) p₀ hzV hp₀_V hp₀_same
      have hsame_out := qcr_atlasSame_trans hA₂ hsame_f hp₀_img
      have hsame_w : AtlasSame O₂ φ₂ (a, w) (e1QuotientSkyLine H₂ x (r a ζ).1 (r a ζ).2) := by
        have hw_eq : w = atlasCoord φ₂ (f (a, z)) a := hF_b1 a z hzV hzCh
        have hfw : AtlasSame O₂ φ₂ (f (a, z)) (a, w) := ⟨hzCh, hw_eq.symm⟩
        exact qcr_atlasSame_trans hA₂ (qcr_atlasSame_symm hA₂ hfw) hsame_out
      have hbranch_target : ∃ (c : Bool) (ξ : ℂ), ‖ξ‖ ≤ 1 ∧
          e1QuotientSkyLine H₂ x (r a ζ).1 (r a ζ).2 = (c, H₂ c (x, ξ)) := by
        unfold e1QuotientSkyLine
        by_cases h1 : ‖(r a ζ).2‖ ≤ 1
        · exact ⟨(r a ζ).1, (r a ζ).2, h1, by simp only [h1, ↓reduceIte]⟩
        · have hinv : ‖(r a ζ).2⁻¹‖ ≤ 1 := by
            rw [norm_inv]; exact le_of_lt (inv_lt_one_of_one_lt₀ (not_le.mp h1))
          exact ⟨!(r a ζ).1, (r a ζ).2⁻¹, hinv, by simp only [h1, ↓reduceIte]⟩
      obtain ⟨c, ξ, hξ_le1, htarget_eq⟩ := hbranch_target
      rw [htarget_eq] at hsame_w
      have hc_eq : c = a := by
        by_contra hne
        have hc' : c = !a := qcr_bool_ne (Ne.symm hne)
        rw [hc'] at hsame_w
        have hO₂ : w ∈ O₂ a (!a) := hsame_w.1
        have hinv2 := (hE2₂.2.2.2.2.2.2.1 a w hO₂).2.1
        have hsec2 : (e1AlphaSection a w).2 = w 2 := by cases a <;> rfl
        rw [hsec2, mem_ball_zero_iff, norm_inv] at hinv2
        have hw2_nz : w 2 ≠ 0 := by rw [← hsec2]; exact (hE2₂.2.2.2.2.2.2.1 a w hO₂).1
        have hpos : 0 < ‖w 2‖ := norm_pos_iff.mpr hw2_nz
        have : 1 < 2 * ‖w 2‖ := by
          have := (inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 2)).mp hinv2
          linarith
        linarith
      subst c
      have hx_r₀ : x ∈ ball (0 : Point) r₀ := ball_subset_ball (hεg_le.trans (le_of_lt hE2₀.2.2.1)) hx_g
      have hx_rmin : x ∈ ball (0 : Point) (min r₁ r₂) := ball_subset_ball hr₀_le_min hx_r₀
      have hξ_2 : ξ ∈ ball (0 : ℂ) 2 := by rw [mem_ball_zero_iff]; linarith
      have hHw : H₁ a (x, ξ) = w := by
        have h1 := hsame_w.2
        change φ₂ a a w = H₂ a (x, ξ) at h1
        rw [(hA₂.2.2.1 a).2 w ((hU₀_sub a).2 hwU₀)] at h1
        rw [hH_eq a (x, ξ) ⟨hx_rmin, hξ_2⟩, h1]
      have hinv := ((hE2₀.2.2.2.2.2.1 a).2.2.2.2.2 (x, ξ) ⟨hx_r₀, hξ_2⟩ (by rw [hHw]; exact hwU₀)).2
      have hfree : e1AlphaFree a x = lam := ((hE2₀.2.2.2.2.2.1 a).2.2.2.1 z hzU₀ lam hlam_2r).2.2.1
      rw [hfree, hHw] at hinv
      rw [hinv]
    have hsec_fst : (e1AlphaSection a w).1 = (e1AlphaSection a z).1 := by
      have h0 := hΓ_fst_eq 0 (mem_ball_self hδlam_pos)
      rwa [((hE2₀.2.2.2.2.2.1 a).2.2.1 w hwU₀).1, ((hE2₀.2.2.2.2.2.1 a).2.2.1 z hzU₀).1] at h0
    have hw0 : w 0 = z 0 := by
      cases a
      · have h := congrFun hsec_fst (0, 0); simpa [e1AlphaSection, e1AlphaMkPoint] using h
      · have h := congrFun hsec_fst (0, 1); simpa [e1AlphaSection, e1AlphaMkPoint] using h
    have hw1 : w 1 = z 1 := by
      cases a
      · have h := congrFun hsec_fst (1, 0); simpa [e1AlphaSection, e1AlphaMkPoint] using h
      · have h := congrFun hsec_fst (1, 1); simpa [e1AlphaSection, e1AlphaMkPoint] using h
    have hw2 : w 2 = z 2 := by
      set x₀ := (e1AlphaSection a z).1
      have hα_eq : ∀ A : SpinIndex,
          (e1AlphaFieldNorm h₁ E₁ a A (x₀, z 2)).1 = (e1AlphaFieldNorm h₁ E₁ a A (x₀, w 2)).1 := by
        intro A
        have hev : (fun mu : Fin 2 → ℂ => (Γ₁ a mu w).1) =ᶠ[𝓝 (0 : Fin 2 → ℂ)]
            fun mu => (Γ₁ a mu z).1 :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδlam_pos)) hΓ_fst_eq
        have hfd_w : HasFDerivAt (fun mu : Fin 2 → ℂ => (Γ₁ a mu w).1) _ 0 :=
          hasFDerivAt_fst.comp (0 : Fin 2 → ℂ)
            (((hE2₀.2.2.2.2.2.1 a).2.2.2.1 w hwU₀ 0
              (mem_ball_self (by linarith [hE2₀.2.1, hE2₀.2.2.1]))).2.2.2)
        have hfd_z : HasFDerivAt (fun mu : Fin 2 → ℂ => (Γ₁ a mu z).1) _ 0 :=
          hasFDerivAt_fst.comp (0 : Fin 2 → ℂ)
            (((hE2₀.2.2.2.2.2.1 a).2.2.2.1 z hzU₀ 0
              (mem_ball_self (by linarith [hE2₀.2.1, hE2₀.2.2.1]))).2.2.2)
        have heq_fd := hev.fderiv_eq (𝕜 := ℂ)
        rw [hfd_w.fderiv, hfd_z.fderiv] at heq_fd
        have happ := congrArg (fun L : (Fin 2 → ℂ) →L[ℂ] Point => L (Pi.single A (1 : ℂ))) heq_fd
        have hΓw0 : Γ₁ a 0 w = (x₀, w 2) := by
          rw [((hE2₀.2.2.2.2.2.1 a).2.2.1 w hwU₀).1]
          exact Prod.ext hsec_fst (by cases a <;> rfl)
        have hΓz0 : Γ₁ a 0 z = (x₀, z 2) := by
          rw [((hE2₀.2.2.2.2.2.1 a).2.2.1 z hzU₀).1]
          exact Prod.ext rfl (by cases a <;> rfl)
        rw [hΓw0, hΓz0] at happ
        fin_cases A <;> simpa using happ.symm
      have hx₀_r₀ : x₀ ∈ ball (0 : Point) r₀ := ((hE2₀.2.2.2.2.2.1 a).2.2.1 z hzU₀).2.1
      have hx₀_R₀₀ : x₀ ∈ ball (0 : Point) R₀₀ :=
        ball_subset_ball (by linarith [hE2₀.2.1, hE2₀.2.2.1, hE2₀.2.2.2.1]) hx₀_r₀
      have hx₀_ρ₁ : x₀ ∈ ball (0 : Point) ρ₁ := ball_subset_ball hR₀₀_le_ρ₁ hx₀_R₀₀
      have hz2_4 : z 2 ∈ ball (0 : ℂ) 4 := by
        have h := ((hE2₀.2.2.2.2.2.1 a).2.2.1 z hzU₀).2.2.1
        have hsec2 : (e1AlphaSection a z).2 = z 2 := by cases a <;> rfl
        rw [hsec2] at h; exact ball_subset_ball (by norm_num) h
      have hM_det := (hE2₀.1.2 a (x₀, z 2) hx₀_R₀₀ hz2_4).1
      exact (qcr_alpha_norm_eq_imp_zeta_eq (hE₁.2 x₀ hx₀_ρ₁).2.1 hM_det hα_eq).symm
    ext k; fin_cases k
    · exact hw0
    · exact hw1
    · exact hw2
  refine ⟨δ_B, R_B, hδB_pos, hRB_gt1, hRB_lt43, hB_sub_U₀, fun a z hzB => ?_⟩
  rcases (hB_sub_W a hzB).2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · left; exact ⟨h1, h2, by rw [← hF_b1 a z h1 h2, hF_id a z hzB]⟩
  · right; exact ⟨h1, h2, h3, by rw [← hF_b2 a z h1 h2 h3, hF_id a z hzB]⟩

private theorem qcr_forward_rigidity
    (hBg : T_7_1_ordinary_background_einstein)
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    (hRadUniq : T_8_2_curved_alpha_submersion_core_v1)
    (hIsoHom : T_8_3_physical_isometry_hom_v1)
    (hPenrose : T_e_1_penrose_inverse)
    {Λ : ℂ}
    {h₁ : MetricField} {ρ₁ R₀₁ r₁ ε₁ : ℝ} {E₁ : Point → Matrix Index Index ℂ}
    {U₁ : Bool → Set (Fin 3 → ℂ)} {O₁ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₁ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₁ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₁ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    {lam₁ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {aK₁ : Bool → (Fin 3 → ℂ) → ℂ}
    {τ₁ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β₁ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {κ₁ : Bool → ℂ → Bool → ℂ}
    {h₂ : MetricField} {ρ₂ R₀₂ r₂ ε₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ}
    {U₂ : Bool → Set (Fin 3 → ℂ)} {O₂ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₂ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₂ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₂ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    {lam₂ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {aK₂ : Bool → (Fin 3 → ℂ) → ℂ}
    {τ₂ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β₂ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {κ₂ : Bool → ℂ → Bool → ℂ}
    (hh₁ : IsMarkedNormalEinsteinOn Λ h₁ ρ₁) (hE₁ : IsRadialFrameOn h₁ ρ₁ E₁) (hR₀₁ : R₀₁ ≤ ρ₁)
    (hh₂ : IsMarkedNormalEinsteinOn Λ h₂ ρ₂) (hE₂ : IsRadialFrameOn h₂ ρ₂ E₂) (hR₀₂ : R₀₂ ≤ ρ₂)
    (hE2₁ : IsE2ShortLeafData h₁ E₁ R₀₁ r₁ ε₁ U₁ O₁ φ₁ H₁ Γ₁)
    (hE2₂ : IsE2ShortLeafData h₂ E₂ R₀₂ r₂ ε₂ U₂ O₂ φ₂ H₂ Γ₂)
    (hLam₁ : ∀ a b, ∀ z ∈ O₁ a b, lam₁ a b z = e1TwoChartBundleTrans h₁ E₁ φ₁ Γ₁ a b z)
    (hLam₂ : ∀ a b, ∀ z ∈ O₂ a b, lam₂ a b z = e1TwoChartBundleTrans h₂ E₂ φ₂ Γ₂ a b z)
    (hτ₁ : ∀ a, ∀ z ∈ U₁ a, ∀ W : Point × ℂ,
      alphaThetaForm h₁ E₁ a (e1AlphaSection a z) W =
        τ₁ a z (fderiv ℂ (H₁ a) (e1AlphaSection a z) W))
    (hτ₂ : ∀ a, ∀ z ∈ U₂ a, ∀ W : Point × ℂ,
      alphaThetaForm h₂ E₂ a (e1AlphaSection a z) W =
        τ₂ a z (fderiv ℂ (H₂ a) (e1AlphaSection a z) W))
    (hObj₁ : IsOrdinaryObject Λ U₁ O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ β₁ κ₁)
    (hObj₂ : IsOrdinaryObject Λ U₂ O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ β₂ κ₂)
    (hPhys₁ : IsOrdinaryPhysicalScale O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ h₁)
    (hPhys₂ : IsOrdinaryPhysicalScale O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ h₂)
    (hComp : OrdinaryComparable U₁ O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ β₁ κ₁
        U₂ O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ β₂ κ₂) :
    germPlusRecord Λ h₁ = germPlusRecord Λ h₂ ∧
    h₁ =ᶠ[𝓝 (0 : Point)] h₂ ∧
    E₁ =ᶠ[𝓝 (0 : Point)] E₂ ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ min ε₁ ε₂ ∧
      ∀ x ∈ ball (0 : Point) ε₀, ∀ B : Fin 4 → SpinIndex,
        e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₁ false true) x B =
          e1CurvedContour2Chart h₂ E₂ H₂ Γ₂ (β₂ false true) x B := by
  classical
  have hFMI : FixedMarkIsometric h₁ h₂ :=
    hBg.2.2.2.1 hObj₁.1 hObj₂.1 hPhys₁ hPhys₂ hComp
  have hEin₁ : IsMarkedEinsteinGerm Λ h₁ := (hBg.2.1 hObj₁).2 h₁ hPhys₁ |>.2.2.1
  have hEin₂ : IsMarkedEinsteinGerm Λ h₂ := (hBg.2.1 hObj₂).2 h₂ hPhys₂ |>.2.2.1
  have hPlus : germPlusRecord Λ h₁ = germPlusRecord Λ h₂ :=
    (hRecInv Λ h₁ h₂ hEin₁ hEin₂ hFMI).1
  obtain ⟨ρ₀, R₀₀, r₀, ε₀, U₀, O₀, hρ₀_pos, hρ₀_le, hR₀₀_le_ρ₀, hR₀₀_le_min, hr₀_le_min,
      hε₀_le_min, hhE_eq, hH_eq, hU₀_sub, hO₀_sub, hO₀_def, hE2₀, hΓ_eq, hφLam_eq, hτ_eq,
      hContour_eq⟩ :=
    qcr_bg_and_quotient_coincide hBg hRadUniq hh₁ hE₁ hR₀₁ hh₂ hE₂ hR₀₂ hE2₁ hE2₂
      hLam₁ hLam₂ hτ₁ hτ₂ hObj₁ hObj₂ hPhys₁ hPhys₂ hPlus
  have hh_ev : h₁ =ᶠ[𝓝 (0 : Point)] h₂ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ₀_pos))
      fun x hx => (hhE_eq x hx).1
  have hE_ev : E₁ =ᶠ[𝓝 (0 : Point)] E₂ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ₀_pos))
      fun x hx => (hhE_eq x hx).2
  rcases hComp with ⟨ψ, V, V', f, f', E, b,
    hψ_an, hψ0, hψ_fd, hV_nbhd, hV'_nbhd, hf_map, hf'_map, hff', hf'f,
    hsky, hcent, hEb_diff, hE_glue, hE_dat, hE_κ, hβ_cob⟩
  rcases hObj₁.1.1 with ⟨hA₁, hL₁, _, _, _, _, _, _, _, hβ₁_d, hβ₁_coc, _, _, _, _, _⟩
  rcases hObj₂.1.1 with ⟨hA₂, hL₂, _, _, _, _, _, _, _, hβ₂_d, hβ₂_coc, _, _, _, _, _⟩
  have hpb_h₂ : ActualNonlinearMetricPullback.pullback ψ h₂ =ᶠ[𝓝 (0 : Point)] h₁ :=
    hBg.2.2.1 hObj₁.1 hObj₂.1 hPhys₁ hPhys₂ hψ_an hψ0 hψ_fd hV_nbhd hV'_nbhd
      hf_map hf'_map hff' hf'f hsky hcent (fun i i' => (hEb_diff i i').1) hE_glue hE_dat
  have hpb_h₁ : ActualNonlinearMetricPullback.pullback ψ h₁ =ᶠ[𝓝 (0 : Point)] h₁ := by
    have hψ_in : ∀ᶠ x in 𝓝 (0 : Point), ψ x ∈ ball (0 : Point) ρ₀ :=
      hψ_an.continuousAt.eventually (by rw [hψ0]; exact isOpen_ball.mem_nhds (mem_ball_self hρ₀_pos))
    filter_upwards [hpb_h₂, hψ_in] with x hx hψx
    rw [← hx]
    change (ActualNonlinearMetricPullback.jacobian ψ x).transpose * h₁ (ψ x) *
        ActualNonlinearMetricPullback.jacobian ψ x =
      (ActualNonlinearMetricPullback.jacobian ψ x).transpose * h₂ (ψ x) *
        ActualNonlinearMetricPullback.jacobian ψ x
    rw [(hhE_eq (ψ x) hψx).1]
  have hψ_iso : IsPhysicalSpinIsometry h₁ h₁ ρ₁ E₁ ψ 1 := by
    refine ⟨hψ_an, by rw [hψ0]; exact mem_ball_self hh₁.1, ?_, hpb_h₁⟩
    convert hψ_fd using 1
    ext v
    rw [hψ0, hE₁.1, FullSpinGroup.vectorMatrix_one, mul_one]
    simp
  have hid_iso : IsPhysicalSpinIsometry h₁ h₁ ρ₁ E₁ id 1 :=
    (hIsoHom.2.2.2.2.2 Λ h₁ ρ₁ E₁ hh₁ hE₁).1
  have hψ_id : ψ =ᶠ[𝓝 (0 : Point)] id :=
    (hIsoHom.2.2.2.1 Λ h₁ h₁ ρ₁ ρ₁ E₁ hh₁ hh₁ hE₁).2.1 ψ id 1 hψ_iso hid_iso
      (by rw [hψ0]; rfl)
  have hR₀₀_le_ρ₁ : R₀₀ ≤ ρ₁ := (hR₀₀_le_min.trans (min_le_left _ _)).trans hR₀₁
  obtain ⟨δ_B, R_B, hδB_pos, hRB_gt1, hRB_lt43, hB_sub_U₀, hB_cov⟩ :=
    qcr_forward_F_id hE₁ hR₀₀_le_ρ₁ hE2₁ hE2₂ hE2₀ hA₁ hA₂ hr₀_le_min hU₀_sub hH_eq
      hV_nbhd hf_map hsky hcent hψ_id
  -- Extract constant sign `c` (`c^2 = 1`) via `qcr_const_bundle_iso`
  obtain ⟨c, hc_sq, hE_const⟩ := qcr_const_bundle_iso hE₁ hR₀₀_le_ρ₁ hE2₀ hObj₁ hObj₂
    hU₀_sub hO₀_sub (fun a p hp => hH_eq a p ⟨ball_subset_ball hr₀_le_min hp.1, hp.2⟩)
    hφLam_eq hτ_eq hV_nbhd hf_map (fun i i' => (hEb_diff i i').1) hE_glue hE_κ
    hδB_pos hRB_gt1 hRB_lt43 hB_sub_U₀ hB_cov
  have hc6 : c ^ 6 = 1 := by
    calc c ^ 6 = (c ^ 2) ^ 3 := by ring
      _ = 1 ^ 3 := by rw [hc_sq]
      _ = 1 := by ring
  -- Glue holomorphic cochain `v a` on `e1QuotientBox δ_B R_B`
  have hopen_dom : ∀ i i', IsOpen {y | y ∈ V i ∧ AtlasInChart O₂ (f (i, y)) i'} := by
    intro i i'
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyV, hyCh⟩
    obtain ⟨j, hj⟩ := hf_map.2 (i, y) hyV
    have hi' := qcr_isAtlasHolAt_change_chart hA₂ hj hyCh
    exact Filter.inter_mem ((hV_nbhd.1 i).1.mem_nhds hyV) hi'.1
  have hβ₁_diag : ∀ i, ∀ y ∈ U₁ i, β₁ i i y = 0 := by
    intro i y hy
    have hO : y ∈ O₁ i i := by rw [(hA₁.2.2.1 i).1]; exact hy
    have hcoc := hβ₁_coc i i i y hO (by rw [(hA₁.2.2.1 i).2 y hy]; exact hO)
    rw [(hA₁.2.2.1 i).2 y hy, hL₁.2.1 i y hy] at hcoc
    linear_combination -hcoc
  have hβ₂_diag : ∀ i, ∀ y ∈ U₂ i, β₂ i i y = 0 := by
    intro i y hy
    have hO : y ∈ O₂ i i := by rw [(hA₂.2.2.1 i).1]; exact hy
    have hcoc := hβ₂_coc i i i y hO (by rw [(hA₂.2.2.1 i).2 y hy]; exact hO)
    rw [(hA₂.2.2.1 i).2 y hy, hL₂.2.1 i y hy] at hcoc
    linear_combination -hcoc
  let v : Bool → (Fin 3 → ℂ) → ℂ := fun a z =>
    if z ∈ V a ∧ AtlasInChart O₂ (f (a, z)) a then b a a z
    else lam₁ a (!a) z ^ 6 * b (!a) a (φ₁ a (!a) z) - β₁ a (!a) z
  have hv_b1 : ∀ a z, z ∈ V a → AtlasInChart O₂ (f (a, z)) a → v a z = b a a z := by
    intro a z h1 h2; dsimp only [v]; simp only [h1, h2, and_self, ↓reduceIte]
  have hv_b2 : ∀ a z, z ∈ O₁ a (!a) → φ₁ a (!a) z ∈ V (!a) →
      AtlasInChart O₂ (f (!a, φ₁ a (!a) z)) a →
      v a z = lam₁ a (!a) z ^ 6 * b (!a) a (φ₁ a (!a) z) - β₁ a (!a) z := by
    intro a z hO hφV hφCh
    by_cases h1 : z ∈ V a ∧ AtlasInChart O₂ (f (a, z)) a
    · dsimp only [v]; simp only [h1.1, h1.2, and_self, ↓reduceIte]
      have hcob := hβ_cob a (!a) a a z hO h1.1 hφV h1.2 hφCh
      have hfc_U₂ : atlasCoord φ₂ (f (a, z)) a ∈ U₂ a :=
        (hA₂.2.1 a (f (a, z)).1).2 (hA₂.2.2.2.2.1 (f (a, z)).1 a h1.2)
      rw [hβ₂_diag a _ hfc_U₂, mul_zero, sub_zero] at hcob
      linear_combination hcob
    · dsimp only [v]; simp only [h1, ↓reduceIte]
  have hv_diff : ∀ a, DifferentiableOn ℂ (v a) (e1QuotientBox δ_B R_B) := by
    intro a z hzB
    rcases hB_cov a z hzB with ⟨hzV, hzCh, _⟩ | ⟨hzO, hφV, hφCh, _⟩
    · have hS_nhds : {y | y ∈ V a ∧ AtlasInChart O₂ (f (a, y)) a} ∈ 𝓝 z :=
        (hopen_dom a a).mem_nhds ⟨hzV, hzCh⟩
      have hbd := (hEb_diff a a).2.differentiableAt hS_nhds
      exact (hbd.congr_of_eventuallyEq (Filter.eventually_of_mem hS_nhds
        fun y hy => hv_b1 a y hy.1 hy.2)).differentiableWithinAt
    · have hφ_d : DifferentiableAt ℂ (φ₁ a (!a)) z :=
        (hA₁.2.2.2.1 a (!a)).differentiableAt ((hA₁.2.1 a (!a)).1.mem_nhds hzO)
      have hS_nhds : {y | y ∈ V (!a) ∧ AtlasInChart O₂ (f (!a, y)) a} ∈ 𝓝 (φ₁ a (!a) z) :=
        (hopen_dom (!a) a).mem_nhds ⟨hφV, hφCh⟩
      have hnbhd : ∀ᶠ y in 𝓝 z, y ∈ O₁ a (!a) ∧ φ₁ a (!a) y ∈ V (!a) ∧
          AtlasInChart O₂ (f (!a, φ₁ a (!a) y)) a :=
        Filter.Eventually.and ((hA₁.2.1 a (!a)).1.mem_nhds hzO) (hφ_d.continuousAt.eventually hS_nhds)
      have hbd : DifferentiableAt ℂ (b (!a) a) (φ₁ a (!a) z) :=
        (hEb_diff (!a) a).2.differentiableAt hS_nhds
      have hlam_d : DifferentiableAt ℂ (lam₁ a (!a)) z :=
        (hL₁.1 a (!a)).differentiableAt ((hA₁.2.1 a (!a)).1.mem_nhds hzO)
      have hβ_d : DifferentiableAt ℂ (β₁ a (!a)) z :=
        (hβ₁_d a (!a)).differentiableAt ((hA₁.2.1 a (!a)).1.mem_nhds hzO)
      have hcomb_d : DifferentiableAt ℂ (fun y =>
          lam₁ a (!a) y ^ 6 * b (!a) a (φ₁ a (!a) y) - β₁ a (!a) y) z :=
        ((hlam_d.pow 6).mul (hbd.comp z hφ_d)).sub hβ_d
      exact (hcomb_d.congr_of_eventuallyEq (hnbhd.mono fun y hy =>
        hv_b2 a y hy.1 hy.2.1 hy.2.2)).differentiableWithinAt
  have hv_cob : ∀ z, z ∈ e1QuotientBox δ_B R_B → z ∈ O₀ false true →
      φ₁ false true z ∈ e1QuotientBox δ_B R_B →
      β₁ false true z - β₂ false true z =
        e1QuotientLineTrans h₁ E₁ φ₁ Γ₁ z ^ 6 * v true (φ₁ false true z) - v false z := by
    intro z hzB hzO₀ hφB
    set w := φ₁ false true z
    have hrep : ∀ a u, u ∈ e1QuotientBox δ_B R_B →
        ∃ (i : Bool) (y : Fin 3 → ℂ),
          u ∈ O₁ a i ∧ y = φ₁ a i u ∧ y ∈ V i ∧
          AtlasInChart O₂ (f (i, y)) a ∧ atlasCoord φ₂ (f (i, y)) a = u ∧
          v a u = lam₁ a i u ^ 6 * b i a y - β₁ a i u := by
      intro a u huB
      have huU₁ : u ∈ U₁ a := (hU₀_sub a).1 (hB_sub_U₀ a huB)
      rcases hB_cov a u huB with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
      · refine ⟨a, u, by rw [(hA₁.2.2.1 a).1]; exact huU₁, ((hA₁.2.2.1 a).2 u huU₁).symm,
          h1, h2, h3, ?_⟩
        rw [hv_b1 a u h1 h2, hL₁.2.1 a u huU₁, hβ₁_diag a u huU₁]; ring
      · exact ⟨!a, φ₁ a (!a) u, h1, rfl, h2, h3, h4, hv_b2 a u h1 h2 h3⟩
    obtain ⟨i₁, y₁, hzO₁, hy₁_eq, hy₁V, hy₁Ch, hy₁Coord, hvF⟩ := hrep false z hzB
    obtain ⟨i₂, y₂, hwO₁, hy₂_eq, hy₂V, hy₂Ch, _, hvS⟩ := hrep true w hφB
    have hsame_z1 : AtlasSame O₁ φ₁ (false, z) (i₁, y₁) := ⟨hzO₁, hy₁_eq.symm⟩
    have hsame_zw : AtlasSame O₁ φ₁ (false, z) (true, w) := ⟨(hO₀_sub false true).1 hzO₀, rfl⟩
    have hsame_w2 : AtlasSame O₁ φ₁ (true, w) (i₂, y₂) := ⟨hwO₁, hy₂_eq.symm⟩
    have hsame_12 : AtlasSame O₁ φ₁ (i₁, y₁) (i₂, y₂) :=
      qcr_atlasSame_trans hA₁ (qcr_atlasSame_symm hA₁ hsame_z1)
        (qcr_atlasSame_trans hA₁ hsame_zw hsame_w2)
    have hcob := hβ_cob i₁ i₂ false true y₁ hsame_12.1 hy₁V
      (by rw [hsame_12.2]; exact hy₂V) hy₁Ch (by rw [hsame_12.2]; exact hy₂Ch)
    rw [hy₁Coord, hsame_12.2] at hcob
    have hE1 := hE_const false z hzB i₁ false y₁ hy₁V hsame_z1 hy₁Ch
    rw [hL₂.2.1 false z ((hU₀_sub false).2 (hB_sub_U₀ false hzB)), mul_one] at hE1
    have hβ_coc1 := hβ₁_coc false i₁ i₂ z hzO₁ (by rw [← hy₁_eq]; exact hsame_12.1)
    have hβ_coc2 := hβ₁_coc false true i₂ z ((hO₀_sub false true).1 hzO₀) hwO₁
    rw [← hy₁_eq] at hβ_coc1
    have hlam_coc1 := hL₁.2.2 false i₁ i₂ z hzO₁ (by rw [← hy₁_eq]; exact hsame_12.1)
    have hlam_coc2 := hL₁.2.2 false true i₂ z ((hO₀_sub false true).1 hzO₀) hwO₁
    rw [← hy₁_eq] at hlam_coc1
    have hlam_trans : lam₁ false true z = e1QuotientLineTrans h₁ E₁ φ₁ Γ₁ z := by
      rw [hLam₁ false true z ((hO₀_sub false true).1 hzO₀)]
      simp [e1TwoChartBundleTrans]
    rw [← hlam_trans]
    have h1 : lam₁ false i₁ z ^ 6 * (β₁ i₁ i₂ y₁ - E i₁ false y₁ ^ 6 * β₂ false true z) =
        lam₁ false i₁ z ^ 6 * (lam₁ i₁ i₂ y₁ ^ 6 * b i₂ true y₂ - b i₁ false y₁) :=
      congrArg (lam₁ false i₁ z ^ 6 * ·) hcob
    have hE6 : lam₁ false i₁ z ^ 6 * E i₁ false y₁ ^ 6 = 1 := by
      calc lam₁ false i₁ z ^ 6 * E i₁ false y₁ ^ 6
          = (E i₁ false y₁ * lam₁ false i₁ z) ^ 6 := by ring
        _ = c ^ 6 := by rw [hE1]
        _ = 1 := hc6
    have hL6 : lam₁ false i₁ z ^ 6 * lam₁ i₁ i₂ y₁ ^ 6 =
        lam₁ false true z ^ 6 * lam₁ true i₂ w ^ 6 := by
      calc lam₁ false i₁ z ^ 6 * lam₁ i₁ i₂ y₁ ^ 6
          = (lam₁ i₁ i₂ y₁ * lam₁ false i₁ z) ^ 6 := by ring
        _ = (lam₁ false i₂ z) ^ 6 := by rw [hlam_coc1]
        _ = (lam₁ true i₂ w * lam₁ false true z) ^ 6 := by rw [← hlam_coc2]
        _ = lam₁ false true z ^ 6 * lam₁ true i₂ w ^ 6 := by ring
    linear_combination h1 + hβ_coc1 - hβ_coc2 + β₂ false true z * hE6 +
      b i₂ true y₂ * hL6 + hvF - lam₁ false true z ^ 6 * hvS
  -- Shrink `ε_out ≤ ε₀` so `H₁ a (x, ζ) ∈ e1QuotientBox δ_B R_B` for `‖ζ‖ ≤ R'` (`1 < R' < R_B`)
  let R' : ℝ := (1 + R_B) / 2
  have hR'_gt1 : 1 < R' := by dsimp only [R']; linarith
  have hR'_ltB : R' < R_B := by dsimp only [R']; linarith
  have hεout_exists : ∃ ε_out : ℝ, 0 < ε_out ∧ ε_out ≤ ε₀ ∧
      ∀ a : Bool, ∀ x ∈ ball (0 : Point) ε_out, ∀ ζ ∈ closedBall (0 : ℂ) R',
        H₁ a (x, ζ) ∈ e1QuotientBox δ_B R_B := by
    have hone : ∀ a : Bool, ∃ δ_a > 0, ∀ x ∈ ball (0 : Point) δ_a, ∀ ζ ∈ closedBall (0 : ℂ) R',
        H₁ a (x, ζ) ∈ e1QuotientBox δ_B R_B := by
      intro a
      let S_a : Set (Point × ℂ) :=
        (ball (0 : Point) r₀ ×ˢ ball (0 : ℂ) 2) ∩ (H₁ a ⁻¹' e1QuotientBox δ_B R_B)
      have hS_open : IsOpen S_a :=
        (hE2₀.2.2.2.2.2.1 a).2.1.continuousOn.isOpen_inter_preimage
          (isOpen_ball.prod isOpen_ball) (qcr_e1QuotientBox_open δ_B R_B)
      have hS_sub : ({(0 : Point)} ×ˢ closedBall (0 : ℂ) R') ⊆ S_a := by
        rintro ⟨x, ζ⟩ ⟨hx, hζ⟩
        rw [Set.mem_singleton_iff] at hx; subst hx
        have hζ_le : ‖ζ‖ ≤ R' := mem_closedBall_zero_iff.mp hζ
        have hζ_43 : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := by rw [mem_ball_zero_iff]; linarith
        refine ⟨⟨mem_ball_self (lt_trans hE2₀.2.1 hE2₀.2.2.1), by rw [mem_ball_zero_iff]; linarith⟩, ?_⟩
        change H₁ a (0, ζ) ∈ e1QuotientBox δ_B R_B
        rw [(hE2₀.2.2.2.2.2.2.2.2.2.1 a ζ hζ_43).1]
        exact qcr_e1QuotientBox_central hδB_pos (by linarith)
      obtain ⟨U_x, V_z, hUx_open, _, h0Ux, hKVz, hUV⟩ :=
        generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) R') hS_open hS_sub
      obtain ⟨δ_a, hδa_pos, hball_a⟩ := Metric.isOpen_iff.mp hUx_open 0 (h0Ux (Set.mem_singleton 0))
      exact ⟨δ_a, hδa_pos, fun x hx ζ hζ => (hUV (Set.mk_mem_prod (hball_a hx) (hKVz hζ))).2⟩
    obtain ⟨δ_F, hδF_pos, hF⟩ := hone false
    obtain ⟨δ_T, hδT_pos, hT⟩ := hone true
    refine ⟨min ε₀ (min δ_F δ_T), lt_min hE2₀.2.1 (lt_min hδF_pos hδT_pos), min_le_left _ _,
      fun a x hx ζ hζ => ?_⟩
    cases a
    · exact hF x (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx) ζ hζ
    · exact hT x (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx) ζ hζ
  obtain ⟨ε_out, hεout_pos, hεout_le, hH_out_B⟩ := hεout_exists
  have hPen_par_an : ∀ a, AnalyticOnNhd ℂ
      (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => e1ParallelFactor6 h₁ E₁ Γ₁ a q.1 q.2)
      (ball (0 : Fin 2 → ℂ) (2 * r₀) ×ˢ U₀ a) := fun a =>
    ((hPenrose Λ h₁ ρ₁ E₁ R₀₀ r₀ ε₀ U₀ O₀ φ₁ H₁ Γ₁ hh₁ hE₁ hR₀₀_le_ρ₁ hE2₀).1.1 a).2.1
  have hPen_par_nz : ∀ a, ∀ lam ∈ ball (0 : Fin 2 → ℂ) (2 * r₀), ∀ z ∈ U₀ a,
      e1ParallelFactor6 h₁ E₁ Γ₁ a lam z ≠ 0 := fun a lam hlam z hz =>
    (((hPenrose Λ h₁ ρ₁ E₁ R₀₀ r₀ ε₀ U₀ O₀ φ₁ H₁ Γ₁ hh₁ hE₁ hR₀₀_le_ρ₁ hE2₀).1.1 a).2.2.2
      lam hlam z hz).2.1
  have hPen_par_tr :=
    (hPenrose Λ h₁ ρ₁ E₁ R₀₀ r₀ ε₀ U₀ O₀ φ₁ H₁ Γ₁ hh₁ hE₁ hR₀₀_le_ρ₁ hE2₀).1.2.2.2
  have hPen_lin :=
    (hPenrose Λ h₁ ρ₁ E₁ R₀₀ r₀ ε₀ U₀ O₀ φ₁ H₁ Γ₁ hh₁ hE₁ hR₀₀_le_ρ₁ hE2₀).2.2.2.1.1
  refine ⟨hPlus, hh_ev, hE_ev, ε_out, hεout_pos, hεout_le.trans hε₀_le_min, fun x hx B => ?_⟩
  have hx_ε₀ : x ∈ ball (0 : Point) ε₀ := ball_subset_ball hεout_le hx
  have hx_r₀ : x ∈ ball (0 : Point) r₀ := ball_subset_ball (le_of_lt hE2₀.2.2.1) hx_ε₀
  rw [← hContour_eq x hx_ε₀ B]
  let gN : ℂ → ℂ := fun ζ =>
    e1ParallelFactor6 h₁ E₁ Γ₁ false (e1AlphaFree false x) (H₁ false (x, ζ)) * v false (H₁ false (x, ζ))
  let gS : ℂ → ℂ := fun ξ =>
    e1ParallelFactor6 h₁ E₁ Γ₁ true (e1AlphaFree true x) (H₁ true (x, ξ)) * v true (H₁ true (x, ξ))
  have hg_diff : ∀ a, DifferentiableOn ℂ
      (fun ζ => e1ParallelFactor6 h₁ E₁ Γ₁ a (e1AlphaFree a x) (H₁ a (x, ζ)) * v a (H₁ a (x, ζ)))
      (ball (0 : ℂ) R') := by
    intro a ζ hζ
    have hζ_lt : ‖ζ‖ < R' := mem_ball_zero_iff.mp hζ
    have hHzB : H₁ a (x, ζ) ∈ e1QuotientBox δ_B R_B :=
      hH_out_B a x hx ζ (mem_closedBall_zero_iff.mpr (le_of_lt hζ_lt))
    have hfree_2r : e1AlphaFree a x ∈ ball (0 : Fin 2 → ℂ) (2 * r₀) := by
      rw [mem_ball_zero_iff]
      exact lt_of_le_of_lt (qcr_e1AlphaFree_norm_le a x)
        (by linarith [mem_ball_zero_iff.mp hx_r₀, hE2₀.2.1, hE2₀.2.2.1])
    have hH_d : DifferentiableAt ℂ (fun w : ℂ => H₁ a (x, w)) ζ :=
      ((hE2₀.2.2.2.2.2.1 a).2.1 (x, ζ) ⟨hx_r₀, by rw [mem_ball_zero_iff]; linarith⟩).differentiableAt.comp
        ζ (differentiableAt_const x |>.prodMk differentiableAt_id)
    have ht_d : DifferentiableAt ℂ
        (fun w : ℂ => e1ParallelFactor6 h₁ E₁ Γ₁ a (e1AlphaFree a x) (H₁ a (x, w))) ζ :=
      DifferentiableAt.comp (g := fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) =>
          e1ParallelFactor6 h₁ E₁ Γ₁ a q.1 q.2)
        (f := fun w : ℂ => (e1AlphaFree a x, H₁ a (x, w))) ζ
        ((hPen_par_an a) (e1AlphaFree a x, H₁ a (x, ζ))
          ⟨hfree_2r, hB_sub_U₀ a hHzB⟩).differentiableAt
        (differentiableAt_const (e1AlphaFree a x) |>.prodMk hH_d)
    have hv_d : DifferentiableAt ℂ (fun w : ℂ => v a (H₁ a (x, w))) ζ :=
      DifferentiableAt.comp (g := v a) (f := fun w : ℂ => H₁ a (x, w)) ζ
        ((hv_diff a).differentiableAt ((qcr_e1QuotientBox_open δ_B R_B).mem_nhds hHzB)) hH_d
    exact (ht_d.mul hv_d).differentiableWithinAt
  have hdiff_zero : e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₁ false true) x B -
      e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₂ false true) x B = 0 := by
    have hsub_lin : e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₁ false true) x B -
        e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₂ false true) x B =
        e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (fun z => β₁ false true z - β₂ false true z) x B := by
      have hlin := hPen_lin 1 (-1) (β₁ false true) (β₂ false true)
        ((hβ₁_d false true).mono (hO₀_sub false true).1)
        ((hβ₂_d false true).mono (hO₀_sub false true).2)
        x hx_ε₀ B
      have hfun : (fun z => (1 : ℂ) * β₁ false true z + (-1 : ℂ) * β₂ false true z) =
          fun z => β₁ false true z - β₂ false true z := by funext z; ring
      rw [hfun] at hlin
      rw [hlin]; ring
    rw [hsub_lin]
    unfold e1CurvedContour2Chart e1Spin4Contour
    have hcong : circleIntegral (fun ζ : ℂ =>
        (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) *
          e1QuotientPullback h₁ E₁ H₁ Γ₁ (fun z => β₁ false true z - β₂ false true z) (x, ζ)) 0 1 =
        circleIntegral (fun ζ : ℂ =>
          (∏ i : Fin 4, e1AlphaPiLow false ζ (B i)) * (ζ ^ (-6 : ℤ) * gS ζ⁻¹ - gN ζ)) 0 1 := by
      refine circleIntegral.integral_congr (by norm_num) fun ζ hζ => ?_
      rw [mem_sphere_zero_iff_norm] at hζ
      have hζ_lo : (4 / 3 : ℝ)⁻¹ < ‖ζ‖ := by rw [hζ]; norm_num
      have hζ_hi : ‖ζ‖ < 4 / 3 := by rw [hζ]; norm_num
      have hov := hE2₀.2.2.2.2.2.2.2.1 x hx_ε₀ ζ hζ_lo hζ_hi
      have hHzN_B : H₁ false (x, ζ) ∈ e1QuotientBox δ_B R_B :=
        hH_out_B false x hx ζ (mem_closedBall_zero_iff.mpr (by linarith))
      have hHzS_B : H₁ true (x, ζ⁻¹) ∈ e1QuotientBox δ_B R_B :=
        hH_out_B true x hx ζ⁻¹ (mem_closedBall_zero_iff.mpr (by rw [norm_inv, hζ, inv_one]; linarith))
      have hcob_pt := hv_cob (H₁ false (x, ζ)) hHzN_B hov.1 (by rw [← hov.2.1]; exact hHzS_B)
      have hfree_2r : e1AlphaFree false x ∈ ball (0 : Fin 2 → ℂ) (2 * r₀) := by
        rw [mem_ball_zero_iff]
        exact lt_of_le_of_lt (qcr_e1AlphaFree_norm_le false x)
          (by linarith [mem_ball_zero_iff.mp hx_r₀, hE2₀.2.1, hE2₀.2.2.1])
      have htN_nz : e1ParallelFactor6 h₁ E₁ Γ₁ false (e1AlphaFree false x) (H₁ false (x, ζ)) ≠ 0 :=
        hPen_par_nz false (e1AlphaFree false x) hfree_2r (H₁ false (x, ζ)) (hB_sub_U₀ false hHzN_B)
      have hpar := hPen_par_tr x hx_ε₀ ζ hζ_lo hζ_hi
      have htN_lam : e1ParallelFactor6 h₁ E₁ Γ₁ false (e1AlphaFree false x) (H₁ false (x, ζ)) *
          e1QuotientLineTrans h₁ E₁ φ₁ Γ₁ (H₁ false (x, ζ)) ^ 6 =
          ζ ^ (-6 : ℤ) * e1ParallelFactor6 h₁ E₁ Γ₁ true (e1AlphaFree true x) (H₁ true (x, ζ⁻¹)) := by
        rw [← hpar]; field_simp [htN_nz]
      congr 1
      unfold e1QuotientPullback
      dsimp only
      rw [hcob_pt, mul_sub, ← mul_assoc, htN_lam, ← hov.2.1]
      dsimp only [gN, gS]; ring
    rw [hcong, qcr_circleIntegral_coboundary_zero hR'_gt1 (hg_diff false) (hg_diff true) B, mul_zero]
  exact sub_eq_zero.mp hdiff_zero


/-! ### Section 4: Backward construction of `OrdinaryComparable` -/

private theorem qcr_backward_sky_nbhd
    {h₁ : MetricField} {R₀₀ r₀ ε₀ r₁ r₂ : ℝ} {E₁ : Point → Matrix Index Index ℂ}
    {U₁ U₂ U₀ : Bool → Set (Fin 3 → ℂ)}
    {O₁ O₂ O₀ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₁ φ₂ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₁ H₂ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₁ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    (hA₁ : IsHoloAtlas 3 U₁ O₁ φ₁) (hA₂ : IsHoloAtlas 3 U₂ O₂ φ₂)
    (hr₀_le_min : r₀ ≤ min r₁ r₂)
    (hE2₀ : IsE2ShortLeafData h₁ E₁ R₀₀ r₀ ε₀ U₀ O₀ φ₁ H₁ Γ₁)
    (hU₀_sub : ∀ a, U₀ a ⊆ U₁ a ∧ U₀ a ⊆ U₂ a)
    (hH_eq : ∀ a, ∀ p ∈ ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2, H₁ a p = H₂ a p)
    {δ_s R_s : ℝ} (hδs : 0 < δ_s) (hRs : 1 < R_s) (hsub : ∀ a, e1QuotientBox δ_s R_s ⊆ U₀ a) :
    (∀ᶠ x in 𝓝 (0 : Point), ∃ r : Bool → ℂ → Bool × ℂ, ∀ a ζ,
      AtlasMapsTo O₁ φ₁ O₂ φ₂ (fun _ => e1QuotientBox δ_s R_s) id
        (e1QuotientSkyLine H₁ x a ζ) (e1QuotientSkyLine H₂ (id x) (r a ζ).1 (r a ζ).2)) ∧
    (∀ a ζ, AtlasMapsTo O₁ φ₁ O₂ φ₂ (fun _ => e1QuotientBox δ_s R_s) id
      (e1QuotientSkyLine H₁ 0 a ζ) (e1QuotientSkyLine H₂ 0 a ζ)) := by
  have hδx_exists : ∃ δ_x > 0, δ_x ≤ min r₁ r₂ ∧
      ∀ a, ∀ x ∈ ball (0 : Point) δ_x, ∀ ζ ∈ closedBall (0 : ℂ) 1,
        H₁ a (x, ζ) ∈ e1QuotientBox δ_s R_s := by
    have hone : ∀ a : Bool, ∃ δ_a > 0, ∀ x ∈ ball (0 : Point) δ_a, ∀ ζ ∈ closedBall (0 : ℂ) 1,
        H₁ a (x, ζ) ∈ e1QuotientBox δ_s R_s := by
      intro a
      let S_a : Set (Point × ℂ) :=
        (ball (0 : Point) r₀ ×ˢ ball (0 : ℂ) 2) ∩ (H₁ a ⁻¹' e1QuotientBox δ_s R_s)
      have hS_open : IsOpen S_a :=
        (hE2₀.2.2.2.2.2.1 a).2.1.continuousOn.isOpen_inter_preimage
          (isOpen_ball.prod isOpen_ball) (qcr_e1QuotientBox_open δ_s R_s)
      have hS_sub : ({(0 : Point)} ×ˢ closedBall (0 : ℂ) 1) ⊆ S_a := by
        rintro ⟨x, ζ⟩ ⟨hx, hζ⟩
        rw [Set.mem_singleton_iff] at hx; subst hx
        have hζ_le : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
        refine ⟨⟨mem_ball_self (lt_trans hE2₀.2.1 hE2₀.2.2.1), by rw [mem_ball_zero_iff]; linarith⟩, ?_⟩
        change H₁ a (0, ζ) ∈ e1QuotientBox δ_s R_s
        rw [(hE2₀.2.2.2.2.2.2.2.2.2.1 a ζ (by rw [mem_ball_zero_iff]; linarith)).1]
        exact qcr_e1QuotientBox_central hδs (by linarith)
      obtain ⟨U_x, V_z, hUx_open, _, h0Ux, hKVz, hUV⟩ :=
        generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) 1) hS_open hS_sub
      obtain ⟨δ_a, hδa_pos, hball_a⟩ := Metric.isOpen_iff.mp hUx_open 0 (h0Ux (Set.mem_singleton 0))
      exact ⟨δ_a, hδa_pos, fun x hx ζ hζ => (hUV (Set.mk_mem_prod (hball_a hx) (hKVz hζ))).2⟩
    obtain ⟨δ_F, hδF_pos, hF⟩ := hone false
    obtain ⟨δ_T, hδT_pos, hT⟩ := hone true
    refine ⟨min (min r₁ r₂) (min δ_F δ_T),
      lt_min (lt_of_lt_of_le (lt_trans hE2₀.2.1 hE2₀.2.2.1) hr₀_le_min) (lt_min hδF_pos hδT_pos),
      min_le_left _ _, fun a x hx ζ hζ => ?_⟩
    cases a
    · exact hF x (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx) ζ hζ
    · exact hT x (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hx) ζ hζ
  obtain ⟨δ_x, hδx_pos, hδx_le, hHx⟩ := hδx_exists
  have hpt : ∀ x ∈ ball (0 : Point) δ_x, ∀ a ζ,
      AtlasMapsTo O₁ φ₁ O₂ φ₂ (fun _ => e1QuotientBox δ_s R_s) id
        (e1QuotientSkyLine H₁ x a ζ) (e1QuotientSkyLine H₂ x a ζ) := by
    intro x hx a ζ
    have hx_rmin : x ∈ ball (0 : Point) (min r₁ r₂) := ball_subset_ball hδx_le hx
    unfold e1QuotientSkyLine
    by_cases h1 : ‖ζ‖ ≤ 1
    · simp only [h1, ↓reduceIte]
      have hmem := hHx a x hx ζ (mem_closedBall_zero_iff.mpr h1)
      have hHeq := hH_eq a (x, ζ) ⟨hx_rmin, by rw [mem_ball_zero_iff]; linarith⟩
      exact ⟨(a, H₁ a (x, ζ)), qcr_atlasSame_refl hA₁ ((hU₀_sub a).1 (hsub a hmem)), hmem,
        by rw [← hHeq]; exact qcr_atlasSame_refl hA₂ ((hU₀_sub a).2 (hsub a hmem))⟩
    · simp only [h1, ↓reduceIte]
      have hinv : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact le_of_lt (inv_lt_one_of_one_lt₀ (not_le.mp h1))
      have hmem := hHx (!a) x hx ζ⁻¹ (mem_closedBall_zero_iff.mpr hinv)
      have hHeq := hH_eq (!a) (x, ζ⁻¹) ⟨hx_rmin, by rw [mem_ball_zero_iff]; linarith⟩
      exact ⟨(!a, H₁ (!a) (x, ζ⁻¹)), qcr_atlasSame_refl hA₁ ((hU₀_sub (!a)).1 (hsub (!a) hmem)), hmem,
        by rw [← hHeq]; exact qcr_atlasSame_refl hA₂ ((hU₀_sub (!a)).2 (hsub (!a) hmem))⟩
  exact ⟨Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδx_pos)) fun x hx =>
      ⟨fun a ζ => (a, ζ), hpt x hx⟩, hpt 0 (mem_ball_self hδx_pos)⟩

private theorem qcr_backward_init_atlas
    {h₁ h₂ : MetricField} {R₀₁ r₁ ε₁ R₀₂ r₂ ε₂ R₀₀ r₀ ε₀ ε₀' δ' : ℝ}
    {E₁ E₂ : Point → Matrix Index Index ℂ}
    {U₁ U₂ U₀ : Bool → Set (Fin 3 → ℂ)}
    {O₁ O₂ O₀ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₁ φ₂ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₁ H₂ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₁ Γ₂ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    {lam₁ lam₂ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    (hE2₁ : IsE2ShortLeafData h₁ E₁ R₀₁ r₁ ε₁ U₁ O₁ φ₁ H₁ Γ₁)
    (hE2₂ : IsE2ShortLeafData h₂ E₂ R₀₂ r₂ ε₂ U₂ O₂ φ₂ H₂ Γ₂)
    (hA₁ : IsHoloAtlas 3 U₁ O₁ φ₁) (hA₂ : IsHoloAtlas 3 U₂ O₂ φ₂)
    (hr₀_le_min : r₀ ≤ min r₁ r₂)
    (hε₀'_pos : 0 < ε₀') (hε₀'_le : ε₀' ≤ ε₀)
    (hδ'_pos : 0 < δ')
    (hE2₀ : IsE2ShortLeafData h₁ E₁ R₀₀ r₀ ε₀ U₀ O₀ φ₁ H₁ Γ₁)
    (hU₀_sub : ∀ a, U₀ a ⊆ U₁ a ∧ U₀ a ⊆ U₂ a)
    (hO₀_sub : ∀ a b, O₀ a b ⊆ O₁ a b ∧ O₀ a b ⊆ O₂ a b)
    (hO₀_def : ∀ a b, O₀ a b = {z ∈ O₁ a b ∩ O₂ a b | z ∈ U₀ a ∧ φ₁ a b z ∈ U₀ b})
    (hH_eq : ∀ a, ∀ p ∈ ball (0 : Point) (min r₁ r₂) ×ˢ ball (0 : ℂ) 2, H₁ a p = H₂ a p)
    (hφLam_eq : ∀ a b, ∀ z ∈ O₀ a b, φ₁ a b z = φ₂ a b z ∧ lam₁ a b z = lam₂ a b z)
    (hbox'_sub : ∀ a, e1QuotientBox δ' (11 / 10 : ℝ) ⊆ U₀ a) :
    ∃ δ_init : ℝ, 0 < δ_init ∧
      let V_init : Bool → Set (Fin 3 → ℂ) := fun _ => e1QuotientBox δ_init (21 / 20 : ℝ)
      (∀ a, V_init a ⊆ e1QuotientBox δ' (11 / 10 : ℝ)) ∧
      (∀ a, V_init a ⊆ U₀ a) ∧
      (∀ (i j : Bool) (y : Fin 3 → ℂ), y ∈ V_init i →
        ((y ∈ O₁ i j ∧ φ₁ i j y ∈ V_init j) ∨ (y ∈ O₂ i j ∧ φ₂ i j y ∈ V_init j)) →
        y ∈ O₀ i j) ∧
      IsAtlasNbhd U₁ O₁ φ₁ V_init {p | ∃ a ζ, p = e1QuotientSkyLine H₁ 0 a ζ} ∧
      IsAtlasNbhd U₂ O₂ φ₂ V_init {q | ∃ a ζ, q = e1QuotientSkyLine H₂ 0 a ζ} ∧
      IsAtlasMapOn O₁ φ₁ O₂ φ₂ V_init id ∧
      IsAtlasMapOn O₂ φ₂ O₁ φ₁ V_init id := by
  have hδgap_exists : ∃ δ_gap : ℝ, 0 < δ_gap ∧ δ_gap < δ' / 2 ∧
      ∀ a : Bool, ∀ lam ∈ ball (0 : Fin 2 → ℂ) δ_gap,
        ∀ w ∈ e1QuotientBox (δ' / 2) (21 / 20 : ℝ),
          ‖(Γ₁ a lam w).2 - w 2‖ < 1 / 10 := by
    let emb3 : (ℂ × ℂ) × ℂ → Fin 3 → ℂ := fun q => ![q.1.1, q.1.2, q.2]
    have hemb3_cont : Continuous emb3 := by
      refine continuous_pi fun k => ?_
      fin_cases k
      · exact continuous_fst.comp continuous_fst
      · exact continuous_snd.comp continuous_fst
      · exact continuous_snd
    let K_w : Set (Fin 3 → ℂ) :=
      emb3 '' ((closedBall (0 : ℂ) (δ' / 2) ×ˢ closedBall (0 : ℂ) (δ' / 2)) ×ˢ
        closedBall (0 : ℂ) (21 / 20 : ℝ))
    have hKw_comp : IsCompact K_w :=
      (((isCompact_closedBall (0 : ℂ) (δ' / 2)).prod (isCompact_closedBall (0 : ℂ) (δ' / 2))).prod
        (isCompact_closedBall (0 : ℂ) (21 / 20 : ℝ))).image hemb3_cont
    have hKw_sub : ∀ a, K_w ⊆ U₀ a := by
      rintro a _ ⟨⟨⟨u0, u1⟩, ζ⟩, ⟨⟨hu0, hu1⟩, hζ⟩, rfl⟩
      refine hbox'_sub a ⟨?_, ?_, ?_⟩
      · have := mem_closedBall_zero_iff.mp hu0; simpa [emb3] using show ‖u0‖ < δ' by linarith
      · have := mem_closedBall_zero_iff.mp hu1; simpa [emb3] using show ‖u1‖ < δ' by linarith
      · have := mem_closedBall_zero_iff.mp hζ; simpa [emb3] using show ‖ζ‖ < 11 / 10 by linarith
    have hbox_sub_Kw : e1QuotientBox (δ' / 2) (21 / 20 : ℝ) ⊆ K_w := by
      intro w hw
      refine ⟨((w 0, w 1), w 2), ⟨⟨mem_closedBall_zero_iff.mpr (le_of_lt hw.1),
        mem_closedBall_zero_iff.mpr (le_of_lt hw.2.1)⟩,
        mem_closedBall_zero_iff.mpr (le_of_lt hw.2.2)⟩, ?_⟩
      ext k; fin_cases k <;> rfl
    have hone : ∀ a : Bool, ∃ δ_a > 0, ∀ lam ∈ ball (0 : Fin 2 → ℂ) δ_a,
        ∀ w ∈ K_w, ‖(Γ₁ a lam w).2 - w 2‖ < 1 / 10 := by
      intro a
      let S_a : Set ((Fin 2 → ℂ) × (Fin 3 → ℂ)) :=
        (ball (0 : Fin 2 → ℂ) (2 * r₀) ×ˢ U₀ a) ∩
          {q | ‖(Γ₁ a q.1 q.2).2 - q.2 2‖ < 1 / 10}
      have hS_open : IsOpen S_a := by
        have hcont : ContinuousOn (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) =>
            ‖(Γ₁ a q.1 q.2).2 - q.2 2‖) (ball (0 : Fin 2 → ℂ) (2 * r₀) ×ˢ U₀ a) :=
          ((continuous_snd.comp_continuousOn (hE2₀.2.2.2.2.2.1 a).1.continuousOn).sub
            (((continuous_apply 2).comp continuous_snd).continuousOn)).norm
        exact hcont.isOpen_inter_preimage (isOpen_ball.prod (hE2₀.2.2.2.2.1.1 a)) isOpen_Iio
      have hS_sub : ({(0 : Fin 2 → ℂ)} ×ˢ K_w) ⊆ S_a := by
        rintro ⟨lam, w⟩ ⟨hlam, hw⟩
        rw [Set.mem_singleton_iff] at hlam; subst hlam
        refine ⟨⟨mem_ball_self (by linarith [hE2₀.2.1, hE2₀.2.2.1]), hKw_sub a hw⟩, ?_⟩
        change ‖(Γ₁ a 0 w).2 - w 2‖ < 1 / 10
        rw [((hE2₀.2.2.2.2.2.1 a).2.2.1 w (hKw_sub a hw)).1]
        have hsec2 : (e1AlphaSection a w).2 = w 2 := by cases a <;> rfl
        rw [hsec2, sub_self, norm_zero]; norm_num
      obtain ⟨U_l, V_w, hUl_open, _, h0Ul, hKVw, hUV⟩ :=
        generalized_tube_lemma isCompact_singleton hKw_comp hS_open hS_sub
      obtain ⟨δ_a, hδa_pos, hball_a⟩ := Metric.isOpen_iff.mp hUl_open 0 (h0Ul (Set.mem_singleton 0))
      exact ⟨δ_a, hδa_pos, fun lam hlam w hw => (hUV (Set.mk_mem_prod (hball_a hlam) (hKVw hw))).2⟩
    obtain ⟨δ_F, hδF_pos, hF⟩ := hone false
    obtain ⟨δ_T, hδT_pos, hT⟩ := hone true
    let δ_gap := min (δ' / 4) (min δ_F δ_T)
    refine ⟨δ_gap, lt_min (by linarith) (lt_min hδF_pos hδT_pos),
      lt_of_le_of_lt (min_le_left _ _) (by linarith), fun a lam hlam w hw => ?_⟩
    cases a
    · exact hF lam (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hlam)
        w (hbox_sub_Kw hw)
    · exact hT lam (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hlam)
        w (hbox_sub_Kw hw)
  obtain ⟨δ_gap, hδgap_pos, hδgap_lt, hΓ_gap⟩ := hδgap_exists
  let δ_init : ℝ := min δ_gap (min ε₀' (min ε₁ ε₂))
  have hδinit_pos : 0 < δ_init := lt_min hδgap_pos (lt_min hε₀'_pos (lt_min hE2₁.2.1 hE2₂.2.1))
  let V_init : Bool → Set (Fin 3 → ℂ) := fun _ => e1QuotientBox δ_init (21 / 20 : ℝ)
  have hVinit_sub_box' : ∀ a, V_init a ⊆ e1QuotientBox δ' (11 / 10 : ℝ) := fun _ z hz =>
    ⟨lt_trans (lt_of_lt_of_le hz.1 (min_le_left _ _)) (by linarith),
     lt_trans (lt_of_lt_of_le hz.2.1 (min_le_left _ _)) (by linarith),
     lt_trans hz.2.2 (by norm_num)⟩
  have hVinit_sub_U₀ : ∀ a, V_init a ⊆ U₀ a := fun a z hz => hbox'_sub a (hVinit_sub_box' a hz)
  have hVinit_overlap : ∀ (i j : Bool) (y : Fin 3 → ℂ),
      y ∈ V_init i →
      ((y ∈ O₁ i j ∧ φ₁ i j y ∈ V_init j) ∨ (y ∈ O₂ i j ∧ φ₂ i j y ∈ V_init j)) →
      y ∈ O₀ i j := by
    intro i j y hyV hbranch
    by_cases hij : i = j
    · subst hij
      rw [hO₀_def]
      have hyU₀ : y ∈ U₀ i := hVinit_sub_U₀ i hyV
      exact ⟨⟨by rw [(hA₁.2.2.1 i).1]; exact (hU₀_sub i).1 hyU₀,
        by rw [(hA₂.2.2.1 i).1]; exact (hU₀_sub i).2 hyU₀⟩, hyU₀,
        by rw [(hA₁.2.2.1 i).2 y ((hU₀_sub i).1 hyU₀)]; exact hyU₀⟩
    · have hj : j = !i := qcr_bool_ne hij
      subst hj
      set p := e1AlphaSection i y
      have hp1_norm : ‖p.1‖ < δ_init :=
        lt_of_le_of_lt (qcr_e1AlphaSection_norm_le i y) (max_lt hyV.1 hyV.2.1)
      have hp1_ε₀ : p.1 ∈ ball (0 : Point) ε₀ :=
        ball_subset_ball (((min_le_right _ _).trans (min_le_left _ _)).trans hε₀'_le)
          (mem_ball_zero_iff.mpr hp1_norm)
      have hp1_r₀ : p.1 ∈ ball (0 : Point) r₀ := ball_subset_ball (le_of_lt hE2₀.2.2.1) hp1_ε₀
      have hp1_rmin : p.1 ∈ ball (0 : Point) (min r₁ r₂) := ball_subset_ball hr₀_le_min hp1_r₀
      have hp2_eq : p.2 = y 2 := by cases i <;> rfl
      have hp2_lt : ‖p.2‖ < 4 / 3 := by rw [hp2_eq]; exact lt_trans hyV.2.2 (by norm_num)
      have hsec_H₁ : H₁ i p = y := ((hE2₀.2.2.2.2.2.1 i).2.2.1 y (hVinit_sub_U₀ i hyV)).2.2.2
      have hann : (4 / 3 : ℝ)⁻¹ < ‖p.2‖ ∧ ‖p.2‖ < 4 / 3 := by
        refine ⟨?_, hp2_lt⟩
        have hcommon : ∀ (w : Fin 3 → ℂ), w ∈ V_init (!i) →
            p.2 ≠ 0 → p.2⁻¹ ∈ ball (0 : ℂ) 2 → H₁ (!i) (p.1, p.2⁻¹) = w →
            (4 / 3 : ℝ)⁻¹ < ‖p.2‖ := by
          intro w hwV hp2_nz hp2inv_2 hHw
          have hwU₀ : w ∈ U₀ (!i) := hVinit_sub_U₀ (!i) hwV
          have hinv := ((hE2₀.2.2.2.2.2.1 (!i)).2.2.2.2.2 (p.1, p.2⁻¹)
            ⟨hp1_r₀, hp2inv_2⟩ (by rw [hHw]; exact hwU₀)).2
          rw [hHw] at hinv
          have hfree_lt : e1AlphaFree (!i) p.1 ∈ ball (0 : Fin 2 → ℂ) δ_gap := by
            rw [mem_ball_zero_iff]
            exact lt_of_le_of_lt (qcr_e1AlphaFree_norm_le (!i) p.1)
              (lt_of_lt_of_le hp1_norm (min_le_left _ _))
          have hw_half : w ∈ e1QuotientBox (δ' / 2) (21 / 20 : ℝ) :=
            ⟨lt_trans (lt_of_lt_of_le hwV.1 (min_le_left _ _)) hδgap_lt,
             lt_trans (lt_of_lt_of_le hwV.2.1 (min_le_left _ _)) hδgap_lt, hwV.2.2⟩
          have hgap := hΓ_gap (!i) (e1AlphaFree (!i) p.1) hfree_lt w hw_half
          rw [hinv] at hgap
          have hinv_lt : ‖p.2⁻¹‖ < 4 / 3 := by
            have htri : ‖p.2⁻¹‖ ≤ ‖w 2‖ + ‖p.2⁻¹ - w 2‖ := by
              calc ‖p.2⁻¹‖ = ‖w 2 + (p.2⁻¹ - w 2)‖ := by abel_nf
                _ ≤ ‖w 2‖ + ‖p.2⁻¹ - w 2‖ := norm_add_le _ _
            have hw2_lt := hwV.2.2
            linarith
          rw [norm_inv] at hinv_lt
          have hpos : 0 < ‖p.2‖ := norm_pos_iff.mpr hp2_nz
          have h1 := inv_strictAnti₀ (by positivity) hinv_lt
          rwa [inv_inv] at h1
        rcases hbranch with ⟨hyO₁, hφV⟩ | ⟨hyO₂, hφV⟩
        · have h1 := hE2₁.2.2.2.2.2.2.1 i y hyO₁
          exact hcommon (φ₁ i (!i) y) hφV h1.1 h1.2.1 h1.2.2
        · have h2 := hE2₂.2.2.2.2.2.2.1 i y hyO₂
          have hH_eq_inv : H₁ (!i) (p.1, p.2⁻¹) = φ₂ i (!i) y := by
            rw [hH_eq (!i) (p.1, p.2⁻¹) ⟨hp1_rmin, h2.2.1⟩, h2.2.2]
          exact hcommon (φ₂ i (!i) y) hφV h2.1 h2.2.1 hH_eq_inv
      cases i
      · have hov := hE2₀.2.2.2.2.2.2.2.1 p.1 hp1_ε₀ p.2 hann.1 hann.2
        have h1 := hov.1
        rwa [hsec_H₁] at h1
      · have hp2_nz : p.2 ≠ 0 :=
          norm_ne_zero_iff.mp (ne_of_gt (lt_trans (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) hann.1))
        have hpinv_lo : (4 / 3 : ℝ)⁻¹ < ‖p.2⁻¹‖ := by
          rw [norm_inv]; exact inv_strictAnti₀ (norm_pos_iff.mpr hp2_nz) hann.2
        have hpinv_hi : ‖p.2⁻¹‖ < 4 / 3 := by
          rw [norm_inv]; have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹) hann.1
          rwa [inv_inv] at h
        have hov := hE2₀.2.2.2.2.2.2.2.1 p.1 hp1_ε₀ p.2⁻¹ hpinv_lo hpinv_hi
        have hsym := hE2₀.2.2.2.2.1.2.2.2.2.1 false true hov.1
        rw [← hov.2.1, inv_inv, hsec_H₁] at hsym
        exact hsym
  have hVinit_nbhd₁ : IsAtlasNbhd U₁ O₁ φ₁ V_init {p | ∃ a ζ, p = e1QuotientSkyLine H₁ 0 a ζ} := by
    refine ⟨fun a => ⟨qcr_e1QuotientBox_open _ _, fun z hz => (hU₀_sub a).1 (hVinit_sub_U₀ a hz)⟩, ?_⟩
    rintro p ⟨a, ζ, rfl⟩
    unfold e1QuotientSkyLine
    by_cases h1 : ‖ζ‖ ≤ 1
    · simp only [h1, ↓reduceIte]
      have hH0 := hE2₀.2.2.2.2.2.2.2.2.2.1 a ζ (by rw [mem_ball_zero_iff]; linarith)
      rw [hH0.1]
      exact ⟨(a, ![0, 0, ζ]), qcr_atlasSame_refl hA₁ ((hU₀_sub a).1 hH0.2),
        qcr_e1QuotientBox_central hδinit_pos (by linarith)⟩
    · simp only [h1, ↓reduceIte]
      have hinv : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact le_of_lt (inv_lt_one_of_one_lt₀ (not_le.mp h1))
      have hH0 := hE2₀.2.2.2.2.2.2.2.2.2.1 (!a) ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)
      rw [hH0.1]
      exact ⟨(!a, ![0, 0, ζ⁻¹]), qcr_atlasSame_refl hA₁ ((hU₀_sub (!a)).1 hH0.2),
        qcr_e1QuotientBox_central hδinit_pos (by linarith)⟩
  have hVinit_nbhd₂ : IsAtlasNbhd U₂ O₂ φ₂ V_init {q | ∃ a ζ, q = e1QuotientSkyLine H₂ 0 a ζ} := by
    refine ⟨fun a => ⟨qcr_e1QuotientBox_open _ _, fun z hz => (hU₀_sub a).2 (hVinit_sub_U₀ a hz)⟩, ?_⟩
    rintro q ⟨a, ζ, rfl⟩
    unfold e1QuotientSkyLine
    by_cases h1 : ‖ζ‖ ≤ 1
    · simp only [h1, ↓reduceIte]
      have hH0 := hE2₀.2.2.2.2.2.2.2.2.2.1 a ζ (by rw [mem_ball_zero_iff]; linarith)
      have hH0₂ : H₂ a (0, ζ) = ![0, 0, ζ] := by
        rw [← hH_eq a (0, ζ) ⟨mem_ball_self (lt_of_lt_of_le (lt_trans hE2₀.2.1 hE2₀.2.2.1) hr₀_le_min),
          by rw [mem_ball_zero_iff]; linarith⟩, hH0.1]
      rw [hH0₂]
      exact ⟨(a, ![0, 0, ζ]), qcr_atlasSame_refl hA₂ ((hU₀_sub a).2 hH0.2),
        qcr_e1QuotientBox_central hδinit_pos (by linarith)⟩
    · simp only [h1, ↓reduceIte]
      have hinv : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact le_of_lt (inv_lt_one_of_one_lt₀ (not_le.mp h1))
      have hH0 := hE2₀.2.2.2.2.2.2.2.2.2.1 (!a) ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)
      have hH0₂ : H₂ (!a) (0, ζ⁻¹) = ![0, 0, ζ⁻¹] := by
        rw [← hH_eq (!a) (0, ζ⁻¹) ⟨mem_ball_self (lt_of_lt_of_le (lt_trans hE2₀.2.1 hE2₀.2.2.1) hr₀_le_min),
          by rw [mem_ball_zero_iff]; linarith⟩, hH0.1]
      rw [hH0₂]
      exact ⟨(!a, ![0, 0, ζ⁻¹]), qcr_atlasSame_refl hA₂ ((hU₀_sub (!a)).2 hH0.2),
        qcr_e1QuotientBox_central hδinit_pos (by linarith)⟩
  have hVinit_map12 : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V_init id := by
    refine ⟨fun p q hp hq hsame => ?_, fun p hp => ⟨p.1, ?_, ?_⟩⟩
    · have hO₀ : p.2 ∈ O₀ p.1 q.1 :=
        hVinit_overlap p.1 q.1 p.2 hp (Or.inl ⟨hsame.1, by rw [hsame.2]; exact hq⟩)
      exact ⟨(hO₀_sub p.1 q.1).2 hO₀, by dsimp only [id]; rw [← (hφLam_eq p.1 q.1 p.2 hO₀).1, hsame.2]⟩
    · exact Filter.eventually_of_mem ((qcr_e1QuotientBox_open _ _).mem_nhds hp) fun y hy => by
        change y ∈ O₂ p.1 p.1; rw [(hA₂.2.2.1 p.1).1]; exact (hU₀_sub p.1).2 (hVinit_sub_U₀ p.1 hy)
    · exact differentiableAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((qcr_e1QuotientBox_open _ _).mem_nhds hp) fun y hy =>
          (hA₂.2.2.1 p.1).2 y ((hU₀_sub p.1).2 (hVinit_sub_U₀ p.1 hy)))
  have hVinit_map21 : IsAtlasMapOn O₂ φ₂ O₁ φ₁ V_init id := by
    refine ⟨fun p q hp hq hsame => ?_, fun p hp => ⟨p.1, ?_, ?_⟩⟩
    · have hO₀ : p.2 ∈ O₀ p.1 q.1 :=
        hVinit_overlap p.1 q.1 p.2 hp (Or.inr ⟨hsame.1, by rw [hsame.2]; exact hq⟩)
      exact ⟨(hO₀_sub p.1 q.1).1 hO₀, by dsimp only [id]; rw [(hφLam_eq p.1 q.1 p.2 hO₀).1, hsame.2]⟩
    · exact Filter.eventually_of_mem ((qcr_e1QuotientBox_open _ _).mem_nhds hp) fun y hy => by
        change y ∈ O₁ p.1 p.1; rw [(hA₁.2.2.1 p.1).1]; exact (hU₀_sub p.1).1 (hVinit_sub_U₀ p.1 hy)
    · exact differentiableAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem ((qcr_e1QuotientBox_open _ _).mem_nhds hp) fun y hy =>
          (hA₁.2.2.1 p.1).2 y ((hU₀_sub p.1).1 (hVinit_sub_U₀ p.1 hy)))
  exact ⟨δ_init, hδinit_pos, hVinit_sub_box', hVinit_sub_U₀, hVinit_overlap,
    hVinit_nbhd₁, hVinit_nbhd₂, hVinit_map12, hVinit_map21⟩

private theorem qcr_backward_comparable
    (hBg : T_7_1_ordinary_background_einstein)
    (hRadUniq : T_8_2_curved_alpha_submersion_core_v1)
    (hPenrose : T_e_1_penrose_inverse)
    (hCompEquiv : T_2_3_ordinary_comparable_equiv)
    {Λ : ℂ}
    {h₁ : MetricField} {ρ₁ R₀₁ r₁ ε₁ : ℝ} {E₁ : Point → Matrix Index Index ℂ}
    {U₁ : Bool → Set (Fin 3 → ℂ)} {O₁ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₁ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₁ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₁ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    {lam₁ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {aK₁ : Bool → (Fin 3 → ℂ) → ℂ}
    {τ₁ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β₁ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {κ₁ : Bool → ℂ → Bool → ℂ}
    {h₂ : MetricField} {ρ₂ R₀₂ r₂ ε₂ : ℝ} {E₂ : Point → Matrix Index Index ℂ}
    {U₂ : Bool → Set (Fin 3 → ℂ)} {O₂ : Bool → Bool → Set (Fin 3 → ℂ)}
    {φ₂ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {H₂ : Bool → Point × ℂ → Fin 3 → ℂ}
    {Γ₂ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ}
    {lam₂ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {aK₂ : Bool → (Fin 3 → ℂ) → ℂ}
    {τ₂ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β₂ : Bool → Bool → (Fin 3 → ℂ) → ℂ}
    {κ₂ : Bool → ℂ → Bool → ℂ}
    (hh₁ : IsMarkedNormalEinsteinOn Λ h₁ ρ₁) (hE₁ : IsRadialFrameOn h₁ ρ₁ E₁) (hR₀₁ : R₀₁ ≤ ρ₁)
    (hh₂ : IsMarkedNormalEinsteinOn Λ h₂ ρ₂) (hE₂ : IsRadialFrameOn h₂ ρ₂ E₂) (hR₀₂ : R₀₂ ≤ ρ₂)
    (hE2₁ : IsE2ShortLeafData h₁ E₁ R₀₁ r₁ ε₁ U₁ O₁ φ₁ H₁ Γ₁)
    (hE2₂ : IsE2ShortLeafData h₂ E₂ R₀₂ r₂ ε₂ U₂ O₂ φ₂ H₂ Γ₂)
    (hLam₁ : ∀ a b, ∀ z ∈ O₁ a b, lam₁ a b z = e1TwoChartBundleTrans h₁ E₁ φ₁ Γ₁ a b z)
    (hLam₂ : ∀ a b, ∀ z ∈ O₂ a b, lam₂ a b z = e1TwoChartBundleTrans h₂ E₂ φ₂ Γ₂ a b z)
    (hτ₁ : ∀ a, ∀ z ∈ U₁ a, ∀ W : Point × ℂ,
      alphaThetaForm h₁ E₁ a (e1AlphaSection a z) W =
        τ₁ a z (fderiv ℂ (H₁ a) (e1AlphaSection a z) W))
    (hτ₂ : ∀ a, ∀ z ∈ U₂ a, ∀ W : Point × ℂ,
      alphaThetaForm h₂ E₂ a (e1AlphaSection a z) W =
        τ₂ a z (fderiv ℂ (H₂ a) (e1AlphaSection a z) W))
    (hObj₁ : IsOrdinaryObject Λ U₁ O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ β₁ κ₁)
    (hObj₂ : IsOrdinaryObject Λ U₂ O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ β₂ κ₂)
    (hPhys₁ : IsOrdinaryPhysicalScale O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ h₁)
    (hPhys₂ : IsOrdinaryPhysicalScale O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ h₂)
    (hPlus : germPlusRecord Λ h₁ = germPlusRecord Λ h₂)
    (hEqC : ∃ ε_eq : ℝ, 0 < ε_eq ∧
      ∀ x ∈ ball (0 : Point) ε_eq, ∀ B : Fin 4 → SpinIndex,
        e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₁ false true) x B =
          e1CurvedContour2Chart h₂ E₂ H₂ Γ₂ (β₂ false true) x B) :
    OrdinaryComparable U₁ O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ β₁ κ₁
        U₂ O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ β₂ κ₂ ∧
      OrdinaryComparable U₂ O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ β₂ κ₂
        U₁ O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ β₁ κ₁ := by
  classical
  obtain ⟨ρ₀, R₀₀, r₀, ε₀, U₀, O₀, hρ₀_pos, hρ₀_le, hR₀₀_le_ρ₀, hR₀₀_le_min, hr₀_le_min,
      hε₀_le_min, hhE_eq, hH_eq, hU₀_sub, hO₀_sub, hO₀_def, hE2₀, hΓ_eq, hφLam_eq, hτ_eq,
      hContour_eq⟩ :=
    qcr_bg_and_quotient_coincide hBg hRadUniq hh₁ hE₁ hR₀₁ hh₂ hE₂ hR₀₂ hE2₁ hE2₂
      hLam₁ hLam₂ hτ₁ hτ₂ hObj₁ hObj₂ hPhys₁ hPhys₂ hPlus
  obtain ⟨ε_eq, hεeq_pos, hEqC_on⟩ := hEqC
  let ε₀' : ℝ := min ε₀ ε_eq
  have hε₀'_pos : 0 < ε₀' := lt_min hE2₀.2.1 hεeq_pos
  have hε₀'_le : ε₀' ≤ ε₀ := min_le_left _ _
  have hE2₀' : IsE2ShortLeafData h₁ E₁ R₀₀ r₀ ε₀' U₀ O₀ φ₁ H₁ Γ₁ :=
    ⟨hE2₀.1, hε₀'_pos, lt_of_le_of_lt hε₀'_le hE2₀.2.2.1, hE2₀.2.2.2.1, hE2₀.2.2.2.2.1,
      hE2₀.2.2.2.2.2.1, hE2₀.2.2.2.2.2.2.1,
      fun x hx => hE2₀.2.2.2.2.2.2.2.1 x (ball_subset_ball hε₀'_le hx),
      fun a x hx => hE2₀.2.2.2.2.2.2.2.2.1 a x (ball_subset_ball hε₀'_le hx),
      hE2₀.2.2.2.2.2.2.2.2.2.1, hE2₀.2.2.2.2.2.2.2.2.2.2⟩
  have hR₀₀_le_ρ₁ : R₀₀ ≤ ρ₁ := (hR₀₀_le_min.trans (min_le_left _ _)).trans hR₀₁
  have hPen_lin := (hPenrose Λ h₁ ρ₁ E₁ R₀₀ r₀ ε₀' U₀ O₀ φ₁ H₁ Γ₁ hh₁ hE₁ hR₀₀_le_ρ₁ hE2₀').2.2.2.1.1
  obtain ⟨δ', C_cob, hδ'_pos, _, _, hbox'_sub, hcob_zero, _⟩ :=
    (hPenrose Λ h₁ ρ₁ E₁ R₀₀ r₀ ε₀' U₀ O₀ φ₁ H₁ Γ₁ hh₁ hE₁ hR₀₀_le_ρ₁ hE2₀').2.2.2.2
  rcases hObj₁.1.1 with ⟨hA₁, hL₁, _, _, _, _, haK₁_tr_all, _, _, hβ₁_d, hβ₁_coc, _, hκ₁_tr_all, _, _, _⟩
  rcases hObj₂.1.1 with ⟨hA₂, hL₂, _, _, _, _, haK₂_tr_all, _, hτ₂_tr_all, hβ₂_d, hβ₂_coc, _, _, _, _, _⟩
  let d : (Fin 3 → ℂ) → ℂ := fun z => β₁ false true z - β₂ false true z
  have hd_diff : DifferentiableOn ℂ d (O₀ false true) :=
    ((hβ₁_d false true).mono (hO₀_sub false true).1).sub
      ((hβ₂_d false true).mono (hO₀_sub false true).2)
  have hd_zero : ∀ x ∈ ball (0 : Point) ε₀', ∀ B, e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ d x B = 0 := by
    intro x hx B
    have hlin := hPen_lin 1 (-1) (β₁ false true) (β₂ false true)
      ((hβ₁_d false true).mono (hO₀_sub false true).1)
      ((hβ₂_d false true).mono (hO₀_sub false true).2) x hx B
    have hfun : (fun z => (1 : ℂ) * β₁ false true z + (-1 : ℂ) * β₂ false true z) = d := by
      funext z; dsimp only [d]; ring
    rw [← hfun, hlin, hEqC_on x (ball_subset_ball (min_le_right _ _) hx) B,
      ← hContour_eq x (ball_subset_ball hε₀'_le hx) B]
    ring
  obtain ⟨hv_an, hv_eq_FT, _⟩ := hcob_zero d hd_diff hd_zero
  let v : Bool → (Fin 3 → ℂ) → ℂ := e1CoboundaryCochain h₁ E₁ H₁ Γ₁ d
  obtain ⟨δ_init, hδinit_pos, hVinit_sub_box', hVinit_sub_U₀, hVinit_overlap,
      hVinit_nbhd₁, hVinit_nbhd₂, hVinit_map12, hVinit_map21⟩ :=
    qcr_backward_init_atlas hE2₁ hE2₂ hA₁ hA₂ hr₀_le_min hε₀'_pos hε₀'_le hδ'_pos
      hE2₀ hU₀_sub hO₀_sub hO₀_def hH_eq hφLam_eq hbox'_sub
  let V_init : Bool → Set (Fin 3 → ℂ) := fun _ => e1QuotientBox δ_init (21 / 20 : ℝ)
  have hVinit_inv12 : ∀ p q, AtlasMapsTo O₁ φ₁ O₂ φ₂ V_init id p q →
      AtlasMapsTo O₂ φ₂ O₁ φ₁ V_init id q p := by
    rintro p q ⟨p₀, h1, hV, h2⟩
    exact ⟨p₀, qcr_atlasSame_symm hA₂ h2, hV, qcr_atlasSame_symm hA₁ h1⟩
  have hVinit_inv21 : ∀ p q, AtlasMapsTo O₂ φ₂ O₁ φ₁ V_init id q p →
      AtlasMapsTo O₁ φ₁ O₂ φ₂ V_init id p q := by
    rintro p q ⟨q₀, h1, hV, h2⟩
    exact ⟨q₀, qcr_atlasSame_symm hA₁ h2, hV, qcr_atlasSame_symm hA₂ h1⟩
  have hVinit_sky := qcr_backward_sky_nbhd hA₁ hA₂ hr₀_le_min hE2₀ hU₀_sub hH_eq
    hδinit_pos (by norm_num) hVinit_sub_U₀
  -- Apply `hBg.2.2.2.2` to obtain calibrated root/bundle lift `(W, E)` over `id`
  obtain ⟨⟨W, E, hW_nbhd, hW_sub, hE_diff, hE_glue, hE_root, hE_κ⟩, _⟩ :=
    hBg.2.2.2.2 hObj₁.1 hObj₂.1 analyticAt_id rfl (hasFDerivAt_id 0) hVinit_nbhd₁ hVinit_nbhd₂
      hVinit_map12 hVinit_map21 hVinit_inv12 hVinit_inv21 hVinit_sky.1 hVinit_sky.2
  -- Shrink to a common box `V_comp a = e1QuotientBox δ_c R_B ⊆ W_dom a ∩ V_init a`
  let W_dom : Bool → Set (Fin 3 → ℂ) := fun a =>
    V_init a ∩ ({z | z ∈ W a ∧ AtlasInChart O₂ (a, z) a} ∪
      {z ∈ O₁ a (!a) | φ₁ a (!a) z ∈ W (!a) ∧ AtlasInChart O₂ (!a, φ₁ a (!a) z) a})
  have hWdom_open : ∀ a, IsOpen (W_dom a) := by
    intro a
    have hS1 : IsOpen {z | z ∈ W a ∧ AtlasInChart O₂ (a, z) a} :=
      (hW_nbhd.1 a).1.inter (hA₂.2.1 a a).1
    have hS2 : IsOpen {z ∈ O₁ a (!a) | φ₁ a (!a) z ∈ W (!a) ∧ AtlasInChart O₂ (!a, φ₁ a (!a) z) a} :=
      (hA₁.2.2.2.1 a (!a)).continuousOn.isOpen_inter_preimage
        (hA₁.2.1 a (!a)).1 ((hW_nbhd.1 (!a)).1.inter (hA₂.2.1 (!a) a).1)
    exact (qcr_e1QuotientBox_open _ _).inter (hS1.union hS2)
  have hWdom_central : ∀ a, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → ![0, 0, ζ] ∈ W_dom a := by
    intro a ζ hζ
    have hζ_43 : ζ ∈ ball (0 : ℂ) (4 / 3 : ℝ) := by rw [mem_ball_zero_iff]; linarith
    have hH0 := hE2₀.2.2.2.2.2.2.2.2.2.1 a ζ hζ_43
    have hsky1 : e1QuotientSkyLine H₁ 0 a ζ = (a, ![0, 0, ζ]) := by
      unfold e1QuotientSkyLine; simp only [hζ, ↓reduceIte]; rw [hH0.1]
    obtain ⟨q, hq_same, hqW⟩ := hW_nbhd.2 (a, ![0, 0, ζ]) ⟨a, ζ, hsky1.symm⟩
    have hzV : ![0, 0, ζ] ∈ V_init a := qcr_e1QuotientBox_central hδinit_pos (by linarith)
    refine ⟨hzV, ?_⟩
    by_cases hq1 : q.1 = a
    · left
      have hq2 : q.2 = ![0, 0, ζ] := by
        have h := hq_same.2; rw [hq1, (hA₁.2.2.1 a).2 _ ((hU₀_sub a).1 hH0.2)] at h; exact h.symm
      rw [hq1, hq2] at hqW
      exact ⟨hqW, by change ![0, 0, ζ] ∈ O₂ a a; rw [(hA₂.2.2.1 a).1]; exact (hU₀_sub a).2 hH0.2⟩
    · right
      have hq1' : q.1 = !a := qcr_bool_ne (Ne.symm hq1)
      have hO₁ : ![0, 0, ζ] ∈ O₁ a (!a) := by have := hq_same.1; rwa [hq1'] at this
      have hq2 : q.2 = φ₁ a (!a) ![0, 0, ζ] := by
        have := hq_same.2; dsimp only at this; rw [hq1'] at this; exact this.symm
      rw [hq1', hq2] at hqW
      have hO₀ : ![0, 0, ζ] ∈ O₀ a (!a) :=
        hVinit_overlap a (!a) ![0, 0, ζ] hzV (Or.inl ⟨hO₁, hW_sub (!a) hqW⟩)
      have hsym : φ₁ a (!a) ![0, 0, ζ] ∈ O₀ (!a) a := hE2₀.2.2.2.2.1.2.2.2.2.1 a (!a) hO₀
      exact ⟨hO₁, hqW, (hO₀_sub (!a) a).2 hsym⟩
  obtain ⟨δ_N, ρ_N, hδN_pos, hρN_gt1, hBN_sub⟩ :=
    qcr_e1QuotientBox_sub_open (hWdom_open false) (le_refl 1) (hWdom_central false)
  obtain ⟨δ_S, ρ_S, hδS_pos, hρS_gt1, hBS_sub⟩ :=
    qcr_e1QuotientBox_sub_open (hWdom_open true) (le_refl 1) (hWdom_central true)
  let δ_c : ℝ := min δ_N δ_S
  let R_B : ℝ := min (min ρ_N ρ_S) (21 / 20 : ℝ)
  have hδc_pos : 0 < δ_c := lt_min hδN_pos hδS_pos
  have hRB_gt1 : 1 < R_B := lt_min (lt_min hρN_gt1 hρS_gt1) (by norm_num)
  have hRB_lt43 : R_B < 4 / 3 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let V_comp : Bool → Set (Fin 3 → ℂ) := fun _ => e1QuotientBox δ_c R_B
  have hVcomp_sub_Wdom : ∀ a, V_comp a ⊆ W_dom a := by
    intro a z hz
    cases a
    · exact hBN_sub ⟨lt_of_lt_of_le hz.1 (min_le_left _ _),
        lt_of_lt_of_le hz.2.1 (min_le_left _ _),
        lt_of_lt_of_le hz.2.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
    · exact hBS_sub ⟨lt_of_lt_of_le hz.1 (min_le_right _ _),
        lt_of_lt_of_le hz.2.1 (min_le_right _ _),
        lt_of_lt_of_le hz.2.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
  have hVcomp_sub_Vinit : ∀ a, V_comp a ⊆ V_init a := fun a z hz => (hVcomp_sub_Wdom a hz).1
  have hVcomp_sub_U₀ : ∀ a, V_comp a ⊆ U₀ a := fun a z hz => hVinit_sub_U₀ a (hVcomp_sub_Vinit a hz)
  have hVcomp_sub_box' : ∀ a, V_comp a ⊆ e1QuotientBox δ' (11 / 10 : ℝ) :=
    fun a z hz => hVinit_sub_box' a (hVcomp_sub_Vinit a hz)
  have hB_cov : ∀ a, ∀ z ∈ e1QuotientBox δ_c R_B,
      (z ∈ W a ∧ AtlasInChart O₂ (id (a, z)) a ∧ atlasCoord φ₂ (id (a, z)) a = z) ∨
      (z ∈ O₁ a (!a) ∧ φ₁ a (!a) z ∈ W (!a) ∧
        AtlasInChart O₂ (id (!a, φ₁ a (!a) z)) a ∧
        atlasCoord φ₂ (id (!a, φ₁ a (!a) z)) a = z) := by
    intro a z hz
    rcases (hVcomp_sub_Wdom a hz).2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · left
      exact ⟨h1, h2, (hA₂.2.2.1 a).2 z ((hU₀_sub a).2 (hVcomp_sub_U₀ a hz))⟩
    · right
      have hO₀ : z ∈ O₀ a (!a) :=
        hVinit_overlap a (!a) z (hVcomp_sub_Vinit a hz) (Or.inl ⟨h1, hW_sub (!a) h2⟩)
      have hcoord : φ₂ (!a) a (φ₁ a (!a) z) = z := by
        rw [(hφLam_eq a (!a) z hO₀).1]
        exact hA₂.2.2.2.2.2.1 a (!a) z ((hO₀_sub a (!a)).2 hO₀)
      exact ⟨h1, h2, h3, hcoord⟩
  have hfW_map : IsAtlasMapOn O₁ φ₁ O₂ φ₂ W id :=
    ⟨fun p q hp hq => hVinit_map12.1 p q (hW_sub p.1 hp) (hW_sub q.1 hq),
     fun p hp => hVinit_map12.2 p (hW_sub p.1 hp)⟩
  obtain ⟨c, hc_sq, hE_const⟩ := qcr_const_bundle_iso hE₁ hR₀₀_le_ρ₁ hE2₀ hObj₁ hObj₂ hU₀_sub hO₀_sub
    (fun a p hp => hH_eq a p ⟨ball_subset_ball hr₀_le_min hp.1, hp.2⟩)
    hφLam_eq hτ_eq hW_nbhd hfW_map hE_diff hE_glue hE_κ
    hδc_pos hRB_gt1 hRB_lt43 hVcomp_sub_U₀ hB_cov
  have hc_nz : c ≠ 0 := by intro h0; rw [h0] at hc_sq; norm_num at hc_sq
  have hc4 : c ^ 4 = 1 := by calc c ^ 4 = (c ^ 2) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [hc_sq]
    _ = 1 := by ring
  have hc6 : c ^ 6 = 1 := by calc c ^ 6 = (c ^ 2) ^ 3 := by ring
    _ = 1 ^ 3 := by rw [hc_sq]
    _ = 1 := by ring
  -- Deduce `aK₂ a z = aK₁ a z` on `V_comp a`
  have haK_eq : ∀ a, ∀ z ∈ V_comp a, aK₂ a z = aK₁ a z := by
    intro a z hz
    have hzU₀ : z ∈ U₀ a := hVcomp_sub_U₀ a hz
    rcases hB_cov a z hz with ⟨hzW, hzCh, hzCoord⟩ | ⟨hzO, hφW, hφCh, hφCoord⟩
    · have hrt := (hE_root a a z hzW hzCh).2
      rw [hzCoord] at hrt
      have hEc := hE_const a z hz a a z hzW (qcr_atlasSame_refl hA₁ ((hU₀_sub a).1 hzU₀)) hzCh
      rw [hL₁.2.1 a z ((hU₀_sub a).1 hzU₀), hL₂.2.1 a z ((hU₀_sub a).2 hzU₀), mul_one, mul_one] at hEc
      have hjac : (transJac (fun y' => atlasCoord φ₂ (id (a, y')) a) z).det = 1 := by
        have hev : (fun y' => atlasCoord φ₂ (id (a, y')) a) =ᶠ[𝓝 z] id :=
          Filter.eventually_of_mem ((hA₂.1 a).mem_nhds ((hU₀_sub a).2 hzU₀)) fun y hy =>
            (hA₂.2.2.1 a).2 y hy
        unfold transJac
        rw [hev.fderiv_eq, fderiv_id]
        simp
      rw [hjac, mul_one, hEc, hc4, one_mul] at hrt
      exact hrt
    · have hrt := (hE_root (!a) a (φ₁ a (!a) z) hφW hφCh).2
      rw [hφCoord] at hrt
      have hEc := hE_const a z hz (!a) a (φ₁ a (!a) z) hφW ⟨hzO, rfl⟩ hφCh
      rw [hL₂.2.1 a z ((hU₀_sub a).2 hzU₀), mul_one] at hEc
      have hO₀ : z ∈ O₀ a (!a) :=
        hVinit_overlap a (!a) z (hVcomp_sub_Vinit a hz) (Or.inl ⟨hzO, hW_sub (!a) hφW⟩)
      have hcomp_id : (fun y' => φ₂ (!a) a (φ₁ a (!a) y')) =ᶠ[𝓝 z] id := by
        refine Filter.eventually_of_mem ((hE2₀.2.2.2.2.1.2.1 a (!a)).1.mem_nhds hO₀) fun y hy => ?_
        dsimp only [id]
        rw [(hφLam_eq a (!a) y hy).1]
        exact hA₂.2.2.2.2.2.1 a (!a) y ((hO₀_sub a (!a)).2 hy)
      have hφ₁_d : DifferentiableAt ℂ (φ₁ a (!a)) z :=
        (hA₁.2.2.2.1 a (!a)).differentiableAt ((hA₁.2.1 a (!a)).1.mem_nhds hzO)
      have hφ₂_d : DifferentiableAt ℂ (φ₂ (!a) a) (φ₁ a (!a) z) :=
        (hA₂.2.2.2.1 (!a) a).differentiableAt ((hA₂.2.1 (!a) a).1.mem_nhds hφCh)
      have hchain : (fderiv ℂ (φ₂ (!a) a) (φ₁ a (!a) z)).comp (fderiv ℂ (φ₁ a (!a)) z) =
          ContinuousLinearMap.id ℂ (Fin 3 → ℂ) := by
        have h1 := (hφ₂_d.hasFDerivAt.comp z hφ₁_d.hasFDerivAt).fderiv
        rw [← h1]
        have h2 := hcomp_id.fderiv_eq (𝕜 := ℂ)
        rw [fderiv_id] at h2
        exact h2
      have hdet_mul : (transJac (fun y' => atlasCoord φ₂ (id (!a, y')) a) (φ₁ a (!a) z)).det *
          (transJac (φ₁ a (!a)) z).det = 1 := by
        unfold transJac
        rw [← Matrix.det_mul, ← LinearMap.toMatrix'_comp]
        have hlm : (fderiv ℂ (fun y' => φ₂ (!a) a y') (φ₁ a (!a) z)).toLinearMap.comp
            (fderiv ℂ (φ₁ a (!a)) z).toLinearMap = LinearMap.id :=
          congrArg ContinuousLinearMap.toLinearMap hchain
        dsimp only [id, atlasCoord]
        rw [hlm, LinearMap.toMatrix'_id, Matrix.det_one]
      have haK₁_tr := haK₁_tr_all a (!a) z hzO
      have hmul := congrArg (· * (transJac (φ₁ a (!a)) z).det) hrt
      calc
        aK₂ a z = aK₂ a z * ((transJac (fun y' => atlasCoord φ₂ (id (!a, y')) a) (φ₁ a (!a) z)).det *
            (transJac (φ₁ a (!a)) z).det) := by rw [hdet_mul, mul_one]
        _ = (aK₂ a z * (transJac (fun y' => atlasCoord φ₂ (id (!a, y')) a) (φ₁ a (!a) z)).det) *
            (transJac (φ₁ a (!a)) z).det := by ring
        _ = E (!a) a (φ₁ a (!a) z) ^ 4 * (aK₁ (!a) (φ₁ a (!a) z) * (transJac (φ₁ a (!a)) z).det) := by
          rw [hmul]; ring
        _ = E (!a) a (φ₁ a (!a) z) ^ 4 * (lam₁ a (!a) z ^ 4 * aK₁ a z) := by rw [haK₁_tr]
        _ = (E (!a) a (φ₁ a (!a) z) * lam₁ a (!a) z) ^ 4 * aK₁ a z := by ring
        _ = c ^ 4 * aK₁ a z := by rw [hEc]
        _ = aK₁ a z := by rw [hc4, one_mul]
  -- Extend coboundary `β₁ i j y - β₂ i j y = lam₁ i j y ^ 6 * v j (φ₁ i j y) - v i y` to all `(i, j)`
  have hβ₁_diag : ∀ i, ∀ y ∈ U₁ i, β₁ i i y = 0 := by
    intro i y hy
    have hO : y ∈ O₁ i i := by rw [(hA₁.2.2.1 i).1]; exact hy
    have hcoc := hβ₁_coc i i i y hO (by rw [(hA₁.2.2.1 i).2 y hy]; exact hO)
    rw [(hA₁.2.2.1 i).2 y hy, hL₁.2.1 i y hy] at hcoc
    linear_combination -hcoc
  have hβ₂_diag : ∀ i, ∀ y ∈ U₂ i, β₂ i i y = 0 := by
    intro i y hy
    have hO : y ∈ O₂ i i := by rw [(hA₂.2.2.1 i).1]; exact hy
    have hcoc := hβ₂_coc i i i y hO (by rw [(hA₂.2.2.1 i).2 y hy]; exact hO)
    rw [(hA₂.2.2.1 i).2 y hy, hL₂.2.1 i y hy] at hcoc
    linear_combination -hcoc
  have hv_cob_all : ∀ i j y, y ∈ O₀ i j → y ∈ V_comp i → φ₁ i j y ∈ V_comp j →
      β₁ i j y - β₂ i j y = lam₁ i j y ^ 6 * v j (φ₁ i j y) - v i y := by
    intro i j y hyO₀ hyV hφV
    cases i <;> cases j
    · rw [hβ₁_diag false y ((hU₀_sub false).1 (hVcomp_sub_U₀ false hyV)),
        hβ₂_diag false y ((hU₀_sub false).2 (hVcomp_sub_U₀ false hyV)),
        (hA₁.2.2.1 false).2 y ((hU₀_sub false).1 (hVcomp_sub_U₀ false hyV)),
        hL₁.2.1 false y ((hU₀_sub false).1 (hVcomp_sub_U₀ false hyV))]; ring
    · have hlam_tr : lam₁ false true y = e1QuotientLineTrans h₁ E₁ φ₁ Γ₁ y := by
        rw [hLam₁ false true y ((hO₀_sub false true).1 hyO₀)]; simp [e1TwoChartBundleTrans]
      rw [hlam_tr]
      exact hv_eq_FT y hyO₀ (hVcomp_sub_box' false hyV) (hVcomp_sub_box' true hφV)
    · set w := φ₁ true false y
      have hwO₀ : w ∈ O₀ false true := hE2₀.2.2.2.2.1.2.2.2.2.1 true false hyO₀
      have hφw : φ₁ false true w = y := hE2₀.2.2.2.2.1.2.2.2.2.2.1 true false y hyO₀
      have hFT : β₁ false true w - β₂ false true w = lam₁ false true w ^ 6 * v true y - v false w := by
        have hlam_tr : lam₁ false true w = e1QuotientLineTrans h₁ E₁ φ₁ Γ₁ w := by
          rw [hLam₁ false true w ((hO₀_sub false true).1 hwO₀)]; simp [e1TwoChartBundleTrans]
        rw [hlam_tr, ← hφw]
        exact hv_eq_FT w hwO₀ (hVcomp_sub_box' false hφV) (by rw [hφw]; exact hVcomp_sub_box' true hyV)
      have hcoc₁ := hβ₁_coc true false true y ((hO₀_sub true false).1 hyO₀) ((hO₀_sub false true).1 hwO₀)
      rw [hβ₁_diag true y ((hU₀_sub true).1 (hVcomp_sub_U₀ true hyV))] at hcoc₁
      have hcoc₂ := hβ₂_coc true false true y ((hO₀_sub true false).2 hyO₀)
        (by rw [← (hφLam_eq true false y hyO₀).1]; exact (hO₀_sub false true).2 hwO₀)
      rw [hβ₂_diag true y ((hU₀_sub true).2 (hVcomp_sub_U₀ true hyV)),
        ← (hφLam_eq true false y hyO₀).1, ← (hφLam_eq true false y hyO₀).2] at hcoc₂
      have hL_inv := hL₁.2.2 true false true y ((hO₀_sub true false).1 hyO₀) ((hO₀_sub false true).1 hwO₀)
      rw [hL₁.2.1 true y ((hU₀_sub true).1 (hVcomp_sub_U₀ true hyV))] at hL_inv
      have hL6 : lam₁ true false y ^ 6 * lam₁ false true w ^ 6 = 1 := by
        calc lam₁ true false y ^ 6 * lam₁ false true w ^ 6
            = (lam₁ false true w * lam₁ true false y) ^ 6 := by ring
          _ = 1 ^ 6 := by rw [hL_inv]
          _ = 1 := by ring
      linear_combination -hcoc₁ + hcoc₂ - lam₁ true false y ^ 6 * hFT - v true y * hL6
    · rw [hβ₁_diag true y ((hU₀_sub true).1 (hVcomp_sub_U₀ true hyV)),
        hβ₂_diag true y ((hU₀_sub true).2 (hVcomp_sub_U₀ true hyV)),
        (hA₁.2.2.1 true).2 y ((hU₀_sub true).1 (hVcomp_sub_U₀ true hyV)),
        hL₁.2.1 true y ((hU₀_sub true).1 (hVcomp_sub_U₀ true hyV))]; ring
  -- Construct `OrdinaryComparable` directly with `ψ = id, V = V_comp, f = id, E_comp = c * lam₂, b_comp = v - β₂`
  have hComp12 : OrdinaryComparable U₁ O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ β₁ κ₁
      U₂ O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ β₂ κ₂ := by
    let E_comp : Bool → Bool → (Fin 3 → ℂ) → ℂ := fun i i' y => c * lam₂ i i' y
    let b_comp : Bool → Bool → (Fin 3 → ℂ) → ℂ := fun i i' y => v i y - β₂ i i' y
    have hVcomp_nbhd₁ : IsAtlasNbhd U₁ O₁ φ₁ V_comp {p | ∃ a ζ, p = e1QuotientSkyLine H₁ 0 a ζ} := by
      refine ⟨fun a => ⟨qcr_e1QuotientBox_open _ _, fun z hz => (hU₀_sub a).1 (hVcomp_sub_U₀ a hz)⟩, ?_⟩
      rintro p ⟨a, ζ, rfl⟩
      unfold e1QuotientSkyLine
      by_cases h1 : ‖ζ‖ ≤ 1
      · simp only [h1, ↓reduceIte]
        have hH0 := hE2₀.2.2.2.2.2.2.2.2.2.1 a ζ (by rw [mem_ball_zero_iff]; linarith)
        rw [hH0.1]
        exact ⟨(a, ![0, 0, ζ]), qcr_atlasSame_refl hA₁ ((hU₀_sub a).1 hH0.2),
          qcr_e1QuotientBox_central hδc_pos (by linarith)⟩
      · simp only [h1, ↓reduceIte]
        have hinv : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact le_of_lt (inv_lt_one_of_one_lt₀ (not_le.mp h1))
        have hH0 := hE2₀.2.2.2.2.2.2.2.2.2.1 (!a) ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)
        rw [hH0.1]
        exact ⟨(!a, ![0, 0, ζ⁻¹]), qcr_atlasSame_refl hA₁ ((hU₀_sub (!a)).1 hH0.2),
          qcr_e1QuotientBox_central hδc_pos (by linarith)⟩
    have hVcomp_nbhd₂ : IsAtlasNbhd U₂ O₂ φ₂ V_comp {q | ∃ a ζ, q = e1QuotientSkyLine H₂ 0 a ζ} := by
      refine ⟨fun a => ⟨qcr_e1QuotientBox_open _ _, fun z hz => (hU₀_sub a).2 (hVcomp_sub_U₀ a hz)⟩, ?_⟩
      rintro q ⟨a, ζ, rfl⟩
      unfold e1QuotientSkyLine
      by_cases h1 : ‖ζ‖ ≤ 1
      · simp only [h1, ↓reduceIte]
        have hH0 := hE2₀.2.2.2.2.2.2.2.2.2.1 a ζ (by rw [mem_ball_zero_iff]; linarith)
        have hH0₂ : H₂ a (0, ζ) = ![0, 0, ζ] := by
          rw [← hH_eq a (0, ζ) ⟨mem_ball_self (lt_of_lt_of_le (lt_trans hE2₀.2.1 hE2₀.2.2.1) hr₀_le_min),
            by rw [mem_ball_zero_iff]; linarith⟩, hH0.1]
        rw [hH0₂]
        exact ⟨(a, ![0, 0, ζ]), qcr_atlasSame_refl hA₂ ((hU₀_sub a).2 hH0.2),
          qcr_e1QuotientBox_central hδc_pos (by linarith)⟩
      · simp only [h1, ↓reduceIte]
        have hinv : ‖ζ⁻¹‖ ≤ 1 := by rw [norm_inv]; exact le_of_lt (inv_lt_one_of_one_lt₀ (not_le.mp h1))
        have hH0 := hE2₀.2.2.2.2.2.2.2.2.2.1 (!a) ζ⁻¹ (by rw [mem_ball_zero_iff]; linarith)
        have hH0₂ : H₂ (!a) (0, ζ⁻¹) = ![0, 0, ζ⁻¹] := by
          rw [← hH_eq (!a) (0, ζ⁻¹) ⟨mem_ball_self (lt_of_lt_of_le (lt_trans hE2₀.2.1 hE2₀.2.2.1) hr₀_le_min),
            by rw [mem_ball_zero_iff]; linarith⟩, hH0.1]
        rw [hH0₂]
        exact ⟨(!a, ![0, 0, ζ⁻¹]), qcr_atlasSame_refl hA₂ ((hU₀_sub (!a)).2 hH0.2),
          qcr_e1QuotientBox_central hδc_pos (by linarith)⟩
    have hVcomp_map12 : IsAtlasMapOn O₁ φ₁ O₂ φ₂ V_comp id :=
      ⟨fun p q hp hq => hVinit_map12.1 p q (hVcomp_sub_Vinit p.1 hp) (hVcomp_sub_Vinit q.1 hq),
       fun p hp => hVinit_map12.2 p (hVcomp_sub_Vinit p.1 hp)⟩
    have hVcomp_map21 : IsAtlasMapOn O₂ φ₂ O₁ φ₁ V_comp id :=
      ⟨fun p q hp hq => hVinit_map21.1 p q (hVcomp_sub_Vinit p.1 hp) (hVcomp_sub_Vinit q.1 hq),
       fun p hp => hVinit_map21.2 p (hVcomp_sub_Vinit p.1 hp)⟩
    have hVcomp_sky := qcr_backward_sky_nbhd hA₁ hA₂ hr₀_le_min hE2₀ hU₀_sub hH_eq
      hδc_pos hRB_gt1 hVcomp_sub_U₀
    refine ⟨id, V_comp, V_comp, id, id, E_comp, b_comp,
      analyticAt_id, rfl, hasFDerivAt_id 0, hVcomp_nbhd₁, hVcomp_nbhd₂,
      hVcomp_map12, hVcomp_map21,
      fun p q ⟨p₀, h1, hV, h2⟩ => ⟨p₀, qcr_atlasSame_symm hA₂ h2, hV, qcr_atlasSame_symm hA₁ h1⟩,
      fun p q ⟨q₀, h1, hV, h2⟩ => ⟨q₀, qcr_atlasSame_symm hA₁ h2, hV, qcr_atlasSame_symm hA₂ h1⟩,
      hVcomp_sky.1, hVcomp_sky.2, ?_, ?_, ?_, ?_, ?_⟩
    · intro i i'
      refine ⟨?_, ?_⟩
      · exact (differentiableOn_const c).mul ((hL₂.1 i i').mono fun _ hy => hy.2)
      · exact ((hv_an i).differentiableOn.mono fun y hy => hVcomp_sub_box' i hy.1).sub
          ((hβ₂_d i i').mono fun _ hy => hy.2)
    · intro i i₂ i' i₂' y y₂ hyV hy₂V hsame hyCh hy₂Ch
      have hO₀ : y ∈ O₀ i i₂ := hVinit_overlap i i₂ y (hVcomp_sub_Vinit i hyV)
        (Or.inl ⟨hsame.1, by rw [hsame.2]; exact hVcomp_sub_Vinit i₂ hy₂V⟩)
      have hφ_eq := (hφLam_eq i i₂ y hO₀).1
      have hlam_eq := (hφLam_eq i i₂ y hO₀).2
      have hsame₂ : AtlasSame O₂ φ₂ (i, y) (i₂, y₂) :=
        ⟨(hO₀_sub i i₂).2 hO₀, by rw [← hφ_eq, hsame.2]⟩
      have hsame₂_eq : φ₂ i i₂ y = y₂ := hsame₂.2
      have htr_i' := qcr_atlasInChart_transition hA₂ hyCh
        (qcr_atlasSame_inChart hA₂ (qcr_atlasSame_symm hA₂ hsame₂) hy₂Ch).1
      have hcoc1 := hL₂.2.2 i i₂ i₂' y hsame₂.1 (by rw [hsame₂_eq]; exact hy₂Ch)
      have hcoc2 := hL₂.2.2 i i' i₂' y hyCh htr_i'.1
      dsimp only [E_comp, id, atlasCoord]
      rw [hlam_eq, ← hsame₂_eq]
      calc
        c * lam₂ i₂ i₂' (φ₂ i i₂ y) * lam₂ i i₂ y = c * (lam₂ i₂ i₂' (φ₂ i i₂ y) * lam₂ i i₂ y) := by ring
        _ = c * lam₂ i i₂' y := by rw [hcoc1]
        _ = c * (lam₂ i' i₂' (φ₂ i i' y) * lam₂ i i' y) := by rw [← hcoc2]
        _ = lam₂ i' i₂' (φ₂ i i' y) * (c * lam₂ i i' y) := by ring
    · intro i i' y hyV hyCh
      have hyO₂ : y ∈ O₂ i i' := hyCh
      have hlam_nz : lam₂ i i' y ≠ 0 := by
        have hcoc := hL₂.2.2 i i' i y hyO₂ (hA₂.2.2.2.2.1 i i' hyO₂)
        rw [hL₂.2.1 i y ((hU₀_sub i).2 (hVcomp_sub_U₀ i hyV))] at hcoc
        intro h0; rw [h0, mul_zero] at hcoc; exact zero_ne_one hcoc
      dsimp only [E_comp, id, atlasCoord]
      refine ⟨mul_ne_zero hc_nz hlam_nz, ?_, fun w => ?_⟩
      · have htr := haK₂_tr_all i i' y hyO₂
        rw [haK_eq i y hyV] at htr
        calc
          aK₂ i' (φ₂ i i' y) * (transJac (fun y' => φ₂ i i' y') y).det
              = lam₂ i i' y ^ 4 * aK₁ i y := htr
          _ = (c ^ 4 * lam₂ i i' y ^ 4) * aK₁ i y := by rw [hc4, one_mul]
          _ = (c * lam₂ i i' y) ^ 4 * aK₁ i y := by ring
      · have htr := hτ₂_tr_all i i' y hyO₂ w
        rw [← hτ_eq i y (hVcomp_sub_U₀ i hyV)] at htr
        calc
          τ₂ i' (φ₂ i i' y) (fderiv ℂ (fun y' => φ₂ i i' y') y w)
              = lam₂ i i' y ^ 2 * τ₁ i y w := htr
          _ = (c ^ 2 * lam₂ i i' y ^ 2) * τ₁ i y w := by rw [hc_sq, one_mul]
          _ = (c * lam₂ i i' y) ^ 2 * τ₁ i y w := by ring
    · intro a ζ i i' hin₁ hyV hyCh hin₂
      set y := atlasCoord φ₁ (e1QuotientSkyLine H₁ 0 a ζ) i
      dsimp only [E_comp, id]
      rcases hB_cov i y hyV with ⟨hyW, _, _⟩ | ⟨hyO₁, hφW, hφCh, hφCoord⟩
      · have h1 := hE_κ a ζ i i' hin₁ hyW hyCh hin₂
        have hEc := hE_const i y hyV i i' y hyW (qcr_atlasSame_refl hA₁ ((hU₀_sub i).1 (hVcomp_sub_U₀ i hyV))) hyCh
        rw [hL₁.2.1 i y ((hU₀_sub i).1 (hVcomp_sub_U₀ i hyV)), mul_one] at hEc
        rw [h1, hEc]
      · have hsame_sky : AtlasSame O₁ φ₁ (e1QuotientSkyLine H₁ 0 a ζ) (i, y) := ⟨hin₁, rfl⟩
        have hsame_next : AtlasSame O₁ φ₁ (i, y) (!i, φ₁ i (!i) y) := ⟨hyO₁, rfl⟩
        have hsame_sky2 := qcr_atlasSame_trans hA₁ hsame_sky hsame_next
        have hin₁' : AtlasInChart O₁ (e1QuotientSkyLine H₁ 0 a ζ) (!i) := hsame_sky2.1
        have hac₁' : atlasCoord φ₁ (e1QuotientSkyLine H₁ 0 a ζ) (!i) = φ₁ i (!i) y := hsame_sky2.2
        have hsame₂_next : AtlasSame O₂ φ₂ (!i, φ₁ i (!i) y) (i, y) := ⟨hφCh, hφCoord⟩
        have hyCh' : AtlasInChart O₂ (!i, φ₁ i (!i) y) i' :=
          (qcr_atlasSame_inChart hA₂ (qcr_atlasSame_symm hA₂ hsame₂_next) hyCh).1
        have h1 := hE_κ a ζ (!i) i' hin₁' (by rw [hac₁']; exact hφW) (by rw [hac₁']; exact hyCh') hin₂
        rw [hac₁'] at h1
        have hκtr := hκ₁_tr_all a ζ i (!i) hin₁ hin₁'
        have hlam_nz : lam₁ i (!i) y ≠ 0 := by
          have hcoc := hL₁.2.2 i (!i) i y hyO₁ (hA₁.2.2.2.2.1 i (!i) hyO₁)
          rw [hL₁.2.1 i y ((hU₀_sub i).1 (hVcomp_sub_U₀ i hyV))] at hcoc
          intro h0; rw [h0, mul_zero] at hcoc; exact zero_ne_one hcoc
        have hκmul : κ₁ a ζ i = lam₁ i (!i) y * κ₁ a ζ (!i) := by
          rw [hκtr, ← mul_assoc, mul_inv_cancel₀ hlam_nz, one_mul]
        have hEc := hE_const i y hyV (!i) i' (φ₁ i (!i) y) hφW hsame_next hyCh'
        rw [hκmul, h1, ← mul_assoc, mul_comm (lam₁ i (!i) y), hEc]
    · intro i j i' j' y hyO₁ hyV hφV hyCh hφCh
      have hO₀ : y ∈ O₀ i j := hVinit_overlap i j y (hVcomp_sub_Vinit i hyV)
        (Or.inl ⟨hyO₁, hVcomp_sub_Vinit j hφV⟩)
      have hφ_eq := (hφLam_eq i j y hO₀).1
      have hlam_eq := (hφLam_eq i j y hO₀).2
      have hyO₂ : y ∈ O₂ i j := (hO₀_sub i j).2 hO₀
      have hφ₂_in : φ₂ i j y ∈ O₂ j j' := by rw [← hφ_eq]; exact hφCh
      have hy_j' : y ∈ O₂ i j' := (hA₂.2.2.2.2.2.2.1 i j j' y hyO₂ hφ₂_in).1
      have hφi'_j' : φ₂ i i' y ∈ O₂ i' j' :=
        (hA₂.2.2.2.2.2.2.1 i' i j' (φ₂ i i' y) (hA₂.2.2.2.2.1 i i' hyCh)
          (by rw [hA₂.2.2.2.2.2.1 i i' y hyCh]; exact hy_j')).1
      have hcoc_a := hβ₂_coc i i' j' y hyCh hφi'_j'
      have hcoc_b := hβ₂_coc i j j' y hyO₂ hφ₂_in
      have hcob := hv_cob_all i j y hO₀ hyV hφV
      dsimp only [E_comp, b_comp, id, atlasCoord]
      rw [← hφ_eq, ← hlam_eq] at hcoc_b
      have hE6 : (c * lam₂ i i' y) ^ 6 = lam₂ i i' y ^ 6 := by
        calc (c * lam₂ i i' y) ^ 6 = c ^ 6 * lam₂ i i' y ^ 6 := by ring
          _ = lam₂ i i' y ^ 6 := by rw [hc6, one_mul]
      rw [hE6]
      linear_combination hcob - hcoc_b + hcoc_a
  exact ⟨hComp12, hCompEquiv.2.2.2.2.1 hObj₁.1.1 hObj₂.1.1 hComp12⟩

/-! ### Section 5: Main solution theorem -/

theorem S_7_2_quotient_contour_rigidity_v1
    (hBg : T_7_1_ordinary_background_einstein)
    (hRecInv : T_4_1_record_fixed_mark_invariant)
    (hRadUniq : T_8_2_curved_alpha_submersion_core_v1)
    (hIsoHom : T_8_3_physical_isometry_hom_v1)
    (hPenrose : T_e_1_penrose_inverse)
    (hCompEquiv : T_2_3_ordinary_comparable_equiv) :
    T_7_2_quotient_contour_rigidity := by
  intro Λ h₁ ρ₁ R₀₁ r₁ ε₁ E₁ U₁ O₁ φ₁ H₁ Γ₁ lam₁ aK₁ τ₁ β₁ κ₁
    h₂ ρ₂ R₀₂ r₂ ε₂ E₂ U₂ O₂ φ₂ H₂ Γ₂ lam₂ aK₂ τ₂ β₂ κ₂
    hh₁ hE₁ hR₀₁ hh₂ hE₂ hR₀₂ hE2₁ hE2₂ hLam₁ hLam₂ hτ₁ hτ₂ hObj₁ hObj₂ hPhys₁ hPhys₂
  exact ⟨qcr_forward_rigidity hBg hRecInv hRadUniq hIsoHom hPenrose
      hh₁ hE₁ hR₀₁ hh₂ hE₂ hR₀₂ hE2₁ hE2₂ hLam₁ hLam₂ hτ₁ hτ₂ hObj₁ hObj₂ hPhys₁ hPhys₂,
    qcr_backward_comparable hBg hRadUniq hPenrose hCompEquiv
      hh₁ hE₁ hR₀₁ hh₂ hE₂ hR₀₂ hE2₁ hE2₂ hLam₁ hLam₂ hτ₁ hτ₂ hObj₁ hObj₂ hPhys₁ hPhys₂⟩

end ProjectiveTwistorEinsteinGerms.Cards
