module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_ordinary_counits_and_cross_inverses
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_3_ordinary_comparable_equiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_metric_level
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_ray_record_classification
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_3_1_residue_contour_rep_independent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_1_ordinary_background_iso_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_quotient_contour_rigidity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_2_short_leaf_e2_bridge
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_neg_massless_free_records
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_e_1_penrose_inverse

/-!
# Proof of Theorem 7.4 and Theorem 2.4 Cross-Inverses (`S_7_4_ordinary_counits_and_cross_inverses_v1`)

Completes Branch W3b and unites all three sides `(𝒜_Λ, 𝔖_Λ, 𝔚_Λ)` of Theorem 2.4 for every
`Λ : ℂ` (including `Λ = 0`) and arbitrary Weyl type, with NO generated-image assumption on
`W ∈ 𝔚_Λ` and NO contactness assumption on `τ`:
1. **Independent decoder `d_rec : 𝔚_Λ → 𝒜_Λ` on ALL independent `W ∈ 𝔚_Λ`**: combines Boundary B1
   (`T_7_1_ordinary_background_iso_quotient`), the W1→W3a bridge (`T_7_2_short_leaf_e2_bridge`),
   and two-quotient rigidity (`T_7_2_quotient_contour_rigidity`) to produce unique decoded free
   curvature records `(ordinaryFreePlus, ordinaryFreeMinus)` and a valid original input
   `ordinaryTupleDecodeInput Λ W` recovering both records identically.
2. **Both counits (`d_rec ∘ Γ = 1`, `Γ ∘ d_rec ≃ 1`) and full equivalence classification**:
   combines Proposition 7.3 (`T_7_3_ordinary_registration`), curved massless uniqueness
   (`T_7_3_neg_massless_free_records`), `T_e_1_penrose_inverse`, and `T_7_2_quotient_contour_rigidity`
   to prove `Γ(d_rec(W)) ≃ W` on ALL independent `W ∈ 𝔚_Λ` and
   `OrdinaryTupleComparable W₁ W₂ ↔ OriginalInputEquiv (d_rec W₁) (d_rec W₂)`.
3. **Theorem 2.4 cross-inverses `𝒢 ∘ d_rec` and `Γ ∘ ℰ` for any fixed presentation `P`
   (`IsP59RepairPresentation P ∧ HasSinglePRoundTrip P`)**:
   unites any such single-`P` round-trip witness and `T_2_4_ray_record_classification` with `Γ` and
   `d_rec` to establish `(Γ ∘ ℰ) ∘ (𝒢 ∘ d_rec) ≃ id_{𝔚_Λ}`, `(𝒢 ∘ d_rec) ∘ (Γ ∘ ℰ) ≃ id_{𝔖_Λ}`
   with two-sided faithfulness and fixed-mark isometries, and mutual equivalence preservation.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-! ### Section 1: Small helper lemmas (`lam`-congruence, massless helpers, Čech helpers) -/

private theorem dec_cech_same_fun {m : ℤ} {δ₁ ρ₁ δ₂ ρ₂ : ℝ} {F : CechPt → ℂ}
    (h1 : IsCechRep δ₁ ρ₁ F) (h2 : IsCechRep δ₂ ρ₂ F) :
    CechCohomologous m δ₁ ρ₁ F δ₂ ρ₂ F := by
  refine ⟨min δ₁ δ₂, min ρ₁ ρ₂, lt_min h1.1 h2.1, lt_min h1.2.1 h2.2.1,
    min_le_left _ _, min_le_right _ _, min_le_left _ _, min_le_right _ _,
    fun _ => 0, fun _ => 0, differentiableOn_const 0, differentiableOn_const 0, ?_⟩
  intro p _
  simp [cechDiff]

private theorem dec_atlasInChart_mem_O {ι : Type} {n : ℕ}
    {U : ι → Set (Fin n → ℂ)} {O : ι → ι → Set (Fin n → ℂ)}
    {φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)}
    (hAtlas : IsHoloAtlas n U O φ) {p : ι × (Fin n → ℂ)} {i j : ι}
    (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord φ p i ∈ O i j := by
  have h1 : φ p.1 i p.2 ∈ O i p.1 := hAtlas.2.2.2.2.1 p.1 i hi
  have h2 : φ i p.1 (φ p.1 i p.2) = p.2 := hAtlas.2.2.2.2.2.1 p.1 i p.2 hi
  have h3 : φ i p.1 (φ p.1 i p.2) ∈ O p.1 j := by rw [h2]; exact hj
  exact (hAtlas.2.2.2.2.2.2.1 i p.1 j (φ p.1 i p.2) h1 h3).1

private theorem dec_isLineCentralCalibration_lam_congr {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {lam₁ lam₂ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {σ : Bool → ℂ → ι × (Fin 3 → ℂ)} {k : Bool → ℂ → ι → ℂ}
    (hAtlas : IsHoloAtlas 3 U O φ)
    (hlam : ∀ i j, ∀ z ∈ O i j, lam₁ i j z = lam₂ i j z)
    (hk : IsLineCentralCalibration O φ lam₁ τ σ k) :
    IsLineCentralCalibration O φ lam₂ τ σ k :=
  ⟨hk.1, fun a ζ i j hi hj => by
    rw [← hlam i j _ (dec_atlasInChart_mem_O hAtlas hi hj)]
    exact hk.2.1 a ζ i j hi hj,
    hk.2.2⟩

private theorem dec_isOrdinaryPhysicalScale_lam_congr {ι : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ lam₂ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {h : MetricField}
    (hAtlas : IsHoloAtlas 3 U O φ)
    (hlam : ∀ i j, ∀ z ∈ O i j, lam₁ i j z = lam₂ i j z)
    (hPhys : IsOrdinaryPhysicalScale O φ ℓ lam₁ aK τ h) :
    IsOrdinaryPhysicalScale O φ ℓ lam₂ aK τ h := by
  refine ⟨hPhys.1, hPhys.2.mono fun x hx => ?_⟩
  obtain ⟨Ex, m, k, u, h1, h2, h3, h4, h5, h6, h7⟩ := hx
  exact ⟨Ex, m, k, u, h1, h2, h3, h4, h5,
    dec_isLineCentralCalibration_lam_congr hAtlas hlam h6, h7⟩

private theorem dec_isOrdinaryObject_lam_congr {ι : Type} {Λ : ℂ}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ lam₂ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ} {κ : Bool → ℂ → ι → ℂ}
    (hlam : ∀ i j, ∀ z ∈ O i j, lam₁ i j z = lam₂ i j z)
    (hObj : IsOrdinaryObject Λ U O φ ℓ lam₁ aK τ β κ) :
    IsOrdinaryObject Λ U O φ ℓ lam₂ aK τ β κ := by
  have hAtlas : IsHoloAtlas 3 U O φ := hObj.1.1.1
  have hL1 : IsHoloLineBundle U O φ lam₁ := hObj.1.1.2.1
  have hL2 : IsHoloLineBundle U O φ lam₂ := by
    refine ⟨fun i j => (hL1.1 i j).congr (fun z hz => (hlam i j z hz).symm),
      fun i z hz => ?_, fun i j l z hij hjl => ?_⟩
    · have hzO : z ∈ O i i := by rw [(hAtlas.2.2.1 i).1]; exact hz
      rw [← hlam i i z hzO]; exact hL1.2.1 i z hz
    · have hil : z ∈ O i l := (hAtlas.2.2.2.2.2.2.1 i j l z hij hjl).1
      rw [← hlam i j z hij, ← hlam j l _ hjl, ← hlam i l z hil]
      exact hL1.2.2 i j l z hij hjl
  have hP := hObj.1.1
  refine ⟨⟨⟨hAtlas, hL2, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1,
    hP.2.2.2.2.2.1,
    fun i j y hy => by rw [← hlam i j y hy]; exact hP.2.2.2.2.2.2.1 i j y hy,
    hP.2.2.2.2.2.2.2.1,
    fun i j y hy w => by rw [← hlam i j y hy]; exact hP.2.2.2.2.2.2.2.2.1 i j y hy w,
    hP.2.2.2.2.2.2.2.2.2.1,
    fun i j l y hij hjl => by rw [← hlam i j y hij]; exact hP.2.2.2.2.2.2.2.2.2.2.1 i j l y hij hjl,
    hP.2.2.2.2.2.2.2.2.2.2.2.1,
    fun a ζ i j hi hj => by
      rw [← hlam i j _ (dec_atlasInChart_mem_O hAtlas hi hj)]
      exact hP.2.2.2.2.2.2.2.2.2.2.2.2.1 a ζ i j hi hj,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩, hObj.1.2⟩, ?_⟩
  obtain ⟨g, hgPhys, hgΛ⟩ := hObj.2
  exact ⟨g, dec_isOrdinaryPhysicalScale_lam_congr hAtlas hlam hgPhys, hgΛ⟩

private theorem dec_ordinaryComparable_lam_congr_source {ι κ' : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ lam₂ : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ}
    {U' : κ' → Set (Fin 3 → ℂ)} {O' : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ' : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ' : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
    {lam' : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK' : κ' → (Fin 3 → ℂ) → ℂ}
    {τ' : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β' : κ' → κ' → (Fin 3 → ℂ) → ℂ}
    {κc' : Bool → ℂ → κ' → ℂ}
    (hlam : ∀ i j, ∀ z ∈ O i j, lam₁ i j z = lam₂ i j z)
    (hC : OrdinaryComparable U O φ ℓ lam₁ aK τ β κ U' O' φ' ℓ' lam' aK' τ' β' κc') :
    OrdinaryComparable U O φ ℓ lam₂ aK τ β κ U' O' φ' ℓ' lam' aK' τ' β' κc' := by
  obtain ⟨ψ, V, V', f, f', E, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hC
  refine ⟨ψ, V, V', f, f', E, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, h14, h15, ?_⟩
  · intro i i₂ i' i₂' y y₂ hy hy₂ hsame hi' hi₂'
    rw [← hlam i i₂ y hsame.1]
    exact h13 i i₂ i' i₂' y y₂ hy hy₂ hsame hi' hi₂'
  · intro i j i' j' y hij hy hφy hi' hj'
    rw [← hlam i j y hij]
    exact h16 i j i' j' y hij hy hφy hi' hj'

private theorem dec_ordinaryComparable_lam_congr_target {ι κ' : Type}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ}
    {U' : κ' → Set (Fin 3 → ℂ)} {O' : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ' : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ' : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
    {lam₁' lam₂' : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK' : κ' → (Fin 3 → ℂ) → ℂ}
    {τ' : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β' : κ' → κ' → (Fin 3 → ℂ) → ℂ}
    {κc' : Bool → ℂ → κ' → ℂ}
    (hAtlas' : IsHoloAtlas 3 U' O' φ')
    (hlam' : ∀ i' j', ∀ z ∈ O' i' j', lam₁' i' j' z = lam₂' i' j' z)
    (hC : OrdinaryComparable U O φ ℓ lam aK τ β κ U' O' φ' ℓ' lam₁' aK' τ' β' κc') :
    OrdinaryComparable U O φ ℓ lam aK τ β κ U' O' φ' ℓ' lam₂' aK' τ' β' κc' := by
  obtain ⟨ψ, V, V', f, f', E, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hC
  refine ⟨ψ, V, V', f, f', E, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, h14, h15, h16⟩
  intro i i₂ i' i₂' y y₂ hy hy₂ hsame hi' hi₂'
  have hsame' : AtlasSame O' φ' (f (i, y)) (f (i₂, y₂)) := h6.1 (i, y) (i₂, y₂) hy hy₂ hsame
  have hi₂'_of_i : AtlasInChart O' (f (i, y)) i₂' :=
    (hAtlas'.2.2.2.2.2.2.1 (f (i, y)).1 (f (i₂, y₂)).1 i₂' (f (i, y)).2
      hsame'.1 (by rw [hsame'.2]; exact hi₂')).1
  rw [← hlam' i' i₂' _ (dec_atlasInChart_mem_O hAtlas' hi' hi₂'_of_i)]
  exact h13 i i₂ i' i₂' y y₂ hy hy₂ hsame hi' hi₂'

private theorem dec_isOrdinaryObject_zero_cocycle {ι : Type} {Λ : ℂ}
    {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)}
    {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ}
    {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)}
    {β : ι → ι → (Fin 3 → ℂ) → ℂ} {κ : Bool → ℂ → ι → ℂ}
    (hObj : IsOrdinaryObject Λ U O φ ℓ lam aK τ β κ) :
    IsOrdinaryObject Λ U O φ ℓ lam aK τ (fun _ _ _ => 0) κ := by
  have hP := hObj.1.1
  exact ⟨⟨⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1,
    hP.2.2.2.2.2.1, hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.1,
    fun _ _ => differentiableOn_const 0,
    fun _ _ _ _ _ _ => by ring,
    hP.2.2.2.2.2.2.2.2.2.2.2⟩, hObj.1.2⟩, hObj.2⟩

private theorem dec_minusProjection_sub {r : ℕ} (T₁ T₂ : HighestSpinor.Array r) :
    HighestSpinor.minusProjection (fun u p => T₁ u p - T₂ u p) =
      HighestSpinor.minusProjection T₁ - HighestSpinor.minusProjection T₂ := by
  have havg : HighestSpinor.average (fun u p => T₁ u p - T₂ u p) =
      fun u p => HighestSpinor.average T₁ u p - HighestSpinor.average T₂ u p := by
    funext u p
    unfold HighestSpinor.average
    simp_rw [Finset.sum_sub_distrib]
    ring
  have hrec : HighestSpinor.record (HighestSpinor.average (fun u p => T₁ u p - T₂ u p)) =
      HighestSpinor.record (HighestSpinor.average T₁) -
        HighestSpinor.record (HighestSpinor.average T₂) := by
    funext k
    simp only [HighestSpinor.record, havg, Pi.sub_apply]
  unfold HighestSpinor.minusProjection HighestSpinor.plusProjection HighestSpinor.inputOf
  rw [hrec, map_sub, map_sub]

private theorem dec_negMasslessFreeRecord_congr_germ
    {ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ} {ε : ℝ} (hε : 0 < ε)
    (heq : ∀ x ∈ ball (0 : Point) ε, ∀ B : Fin 4 → SpinIndex, ψ₁ x B = ψ₂ x B) :
    negMasslessFreeRecord ψ₁ = negMasslessFreeRecord ψ₂ := by
  funext r
  unfold negMasslessFreeRecord
  congr 1
  funext u p
  unfold negMasslessArray
  have hev : (fun x => ψ₁ x (fun i => u (Sum.inr i))) =ᶠ[𝓝 (0 : Point)]
      fun x => ψ₂ x (fun i => u (Sum.inr i)) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε)) fun x hx =>
      heq x hx (fun i => u (Sum.inr i))
  rw [(hev.iteratedFDeriv ℂ r).eq_of_nhds]

private theorem dec_isNegMasslessOn_congr_bg
    {h₁ h₂ : MetricField} {E₁ E₂ : Point → Matrix Index Index ℂ} {ρ₀ : ℝ}
    {ψ : Point → (Fin 4 → SpinIndex) → ℂ}
    (heq_h : ∀ y ∈ ball (0 : Point) ρ₀, h₁ y = h₂ y)
    (heq_E : ∀ y ∈ ball (0 : Point) ρ₀, E₁ y = E₂ y)
    (hψ : IsNegMasslessOn h₂ E₂ ρ₀ ψ) :
    IsNegMasslessOn h₁ E₁ ρ₀ ψ := by
  refine ⟨hψ.1, hψ.2.1, hψ.2.2.1, fun x hx A B => ?_⟩
  have hnbhd : ball (0 : Point) ρ₀ ∈ 𝓝 x := isOpen_ball.mem_nhds hx
  have hcp_congr : ∀ {f₁ f₂ : Point → ℂ} (m : Index),
      (∀ y ∈ ball (0 : Point) ρ₀, f₁ y = f₂ y) →
      coordPartial m f₁ x = coordPartial m f₂ x := by
    intro f₁ f₂ m hf
    have hsh_cont : Continuous (shift x m) := by
      have hseq : shift x m = fun s : ℂ => x + s • (Pi.single m (1 : ℂ) : Point) := by
        funext s j; by_cases hj : j = m
        · subst hj; simp [shift]
        · simp [shift, hj]
      rw [hseq]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hpre : (shift x m) ⁻¹' ball (0 : Point) ρ₀ ∈ 𝓝 (0 : ℂ) := by
      apply hsh_cont.continuousAt.preimage_mem_nhds
      rw [shift_zero]; exact hnbhd
    have hev : (fun s => f₁ (shift x m s)) =ᶠ[𝓝 (0 : ℂ)] fun s => f₂ (shift x m s) :=
      Filter.eventually_of_mem hpre fun s hs => hf (shift x m s) hs
    exact hev.deriv_eq
  have hconn_eq : ∀ m : Index, e1FrameConnMatrix h₁ E₁ x m = e1FrameConnMatrix h₂ E₂ x m := by
    intro m
    unfold e1FrameConnMatrix
    rw [heq_E x hx]
    congr 1
    congr 1
    · ext r c
      exact hcp_congr m fun y hy => congrFun (congrFun (heq_E y hy) r) c
    · congr 1
      ext r c
      unfold e1CoordConnMatrix connection CoordinateCurvature.lowerConnection metricFirst
      rw [show ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₁ x =
          ActualMetricCovariantSlotCommutator.ordinaryMetricInverse h₂ x by
        unfold ActualMetricCovariantSlotCommutator.ordinaryMetricInverse; rw [heq_h x hx]]
      simp only [Matrix.of_apply, Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl; intro k _
      congr 1
      have h1 := hcp_congr m fun y hy => congrFun (congrFun (heq_h y hy) c) k
      have h2 := hcp_congr c fun y hy => congrFun (congrFun (heq_h y hy) m) k
      have h3 := hcp_congr k fun y hy => congrFun (congrFun (heq_h y hy) m) c
      rw [h1, h2, h3]
  have hcov_eq : ∀ (A' : SpinIndex) (B' : Fin 4 → SpinIndex),
      e1FrameCovDeriv h₁ E₁ ψ x A A' B' = e1FrameCovDeriv h₂ E₂ ψ x A A' B' := by
    intro A' B'
    unfold e1FrameCovDeriv e1FrameVec e1PrimedSpinConnDir e1PrimedSpinConn
    rw [heq_E x hx]
    simp_rw [hconn_eq]
  unfold e1MasslessDiv
  rw [hcov_eq, hcov_eq]
  exact hψ.2.2.2 x hx A B

private theorem dec_isNegMasslessOn_sub
    {h : MetricField} {E : Point → Matrix Index Index ℂ} {ρ₀ : ℝ}
    {ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ}
    (h₁ : IsNegMasslessOn h E ρ₀ ψ₁) (h₂ : IsNegMasslessOn h E ρ₀ ψ₂) :
    IsNegMasslessOn h E ρ₀ (fun x B => ψ₁ x B - ψ₂ x B) := by
  refine ⟨h₁.1, fun B x hx => (h₁.2.1 B x hx).fun_sub (h₂.2.1 B x hx),
    fun x hx B σ => by dsimp only; rw [h₁.2.2.1 x hx B σ, h₂.2.2.1 x hx B σ],
    fun x hx A B => ?_⟩
  have hcov_sub : ∀ (A' : SpinIndex) (B' : Fin 4 → SpinIndex),
      e1FrameCovDeriv h E (fun y C => ψ₁ y C - ψ₂ y C) x A A' B' =
        e1FrameCovDeriv h E ψ₁ x A A' B' - e1FrameCovDeriv h E ψ₂ x A A' B' := by
    intro A' B'
    dsimp only [e1FrameCovDeriv]
    have hd1 : DifferentiableAt ℂ (fun y => ψ₁ y B') x := (h₁.2.1 B' x hx).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun y => ψ₂ y B') x := (h₂.2.1 B' x hx).differentiableAt
    have hfd : fderiv ℂ (fun y => ψ₁ y B' - ψ₂ y B') x =
        fderiv ℂ (fun y => ψ₁ y B') x - fderiv ℂ (fun y => ψ₂ y B') x :=
      (hd1.hasFDerivAt.fun_sub hd2.hasFDerivAt).fderiv
    rw [hfd, sub_apply]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  unfold e1MasslessDiv
  rw [hcov_sub, hcov_sub]
  have hdiv1 := h₁.2.2.2 x hx A B
  have hdiv2 := h₂.2.2.2 x hx A B
  unfold e1MasslessDiv at hdiv1 hdiv2
  linear_combination hdiv1 - hdiv2

private theorem dec_negMasslessFreeRecord_sub
    {ρ₀ : ℝ} {ψ₁ ψ₂ : Point → (Fin 4 → SpinIndex) → ℂ} (hρ₀ : 0 < ρ₀)
    (h₁ : ∀ B, AnalyticOnNhd ℂ (fun x => ψ₁ x B) (ball (0 : Point) ρ₀))
    (h₂ : ∀ B, AnalyticOnNhd ℂ (fun x => ψ₂ x B) (ball (0 : Point) ρ₀)) (r : ℕ) :
    negMasslessFreeRecord (fun x B => ψ₁ x B - ψ₂ x B) r =
      negMasslessFreeRecord ψ₁ r - negMasslessFreeRecord ψ₂ r := by
  have harr : negMasslessArray (fun x B => ψ₁ x B - ψ₂ x B) r =
      fun u p => negMasslessArray ψ₁ r u p - negMasslessArray ψ₂ r u p := by
    funext u p
    unfold negMasslessArray
    have hcd1 : ContDiffAt ℂ r (fun x => ψ₁ x (fun i => u (Sum.inr i))) 0 :=
      (h₁ _ 0 (mem_ball_self hρ₀)).contDiffAt.of_le le_top
    have hcd2 : ContDiffAt ℂ r (fun x => ψ₂ x (fun i => u (Sum.inr i))) 0 :=
      (h₂ _ 0 (mem_ball_self hρ₀)).contDiffAt.of_le le_top
    have hsub : iteratedFDeriv ℂ r ((fun x => ψ₁ x (fun i => u (Sum.inr i))) -
        fun x => ψ₂ x (fun i => u (Sum.inr i))) 0 =
        iteratedFDeriv ℂ r (fun x => ψ₁ x (fun i => u (Sum.inr i))) 0 -
          iteratedFDeriv ℂ r (fun x => ψ₂ x (fun i => u (Sum.inr i))) 0 :=
      iteratedFDeriv_sub_apply hcd1 hcd2
    exact congrArg (fun M : ContinuousMultilinearMap ℂ (fun _ : Fin r => Point) ℂ =>
      M (fun k => Pi.single (p k, u (Sum.inl k)) (1 : ℂ))) hsub
  unfold negMasslessFreeRecord
  rw [harr, dec_minusProjection_sub]

/-! ### Section 2: Exact recovery of `germInput` records for any `IsMarkedEinsteinGerm` -/

private theorem dec_germ_records_exact
    (hML : T_2_4_metric_level)
    (hRepInd : T_3_1_residue_contour_rep_independent)
    (Λ : ℂ) (g₀ : MetricField) (hg₀ : IsMarkedEinsteinGerm Λ g₀) :
    (∃ δ ρ : ℝ, IsOriginalInput (germInput Λ g₀ δ ρ)) ∧
    residueFlatRecordPlus (residueFlatContourPlus (residueEncoderPlus (germPlusRecord Λ g₀))) =
      germPlusRecord Λ g₀ ∧
    residueFlatRecordMinus (residueFlatContourMinus (residueEncoderMinus (germMinusRecord Λ g₀))) =
      germMinusRecord Λ g₀ := by
  obtain ⟨hUp_fac, hUm_fac, δ₀, ρ₀, hIn₀⟩ := (hML Λ).2.1 g₀ hg₀
  obtain ⟨_, _, _, hgp_rec⟩ := hRepInd.1.2 (germPlusRecord Λ g₀) hUp_fac
    δ₀ ρ₀ (residueEncoderPlus (germPlusRecord Λ g₀)) δ₀ ρ₀ hIn₀.1
    (dec_cech_same_fun hIn₀.1 hIn₀.1)
  obtain ⟨_, _, _, hgm_rec⟩ := hRepInd.2.2 (germMinusRecord Λ g₀) hUm_fac
    δ₀ ρ₀ (residueEncoderMinus (germMinusRecord Λ g₀)) δ₀ ρ₀ hIn₀.2
    (dec_cech_same_fun hIn₀.2 hIn₀.2)
  exact ⟨⟨δ₀, ρ₀, hIn₀⟩, funext hgp_rec, funext hgm_rec⟩

/-! ### Section 3: Normalized short-leaf quotient comparison for ANY independent `W ∈ 𝔚_Λ` -/

private theorem dec_exists_normalized_comparable
    (hOrdEq : T_2_3_ordinary_comparable_equiv)
    (hB1 : T_7_1_ordinary_background_iso_quotient)
    (hE2Bridge : T_7_2_short_leaf_e2_bridge)
    {ι : Type} {Λ : ℂ} (W : OrdinaryTuple ι) (hW : IsOrdinaryTuple Λ W) :
    ∃ (h : MetricField) (ρ : ℝ) (E_q : Point → Matrix Index Index ℂ)
      (R₀ r ε : ℝ)
      (U_q : Bool → Set (Fin 3 → ℂ)) (O_q : Bool → Bool → Set (Fin 3 → ℂ))
      (φ_q : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
      (H_q : Bool → Point × ℂ → Fin 3 → ℂ)
      (Γ_q : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
      (aK_q : Bool → (Fin 3 → ℂ) → ℂ)
      (τ_q : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
      (β_q : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (κ_q : Bool → ℂ → Bool → ℂ),
      IsMarkedEinsteinGerm Λ h ∧
      IsNormalizedQuotientOrdinary Λ h ρ E_q R₀ r ε U_q O_q φ_q H_q Γ_q aK_q τ_q β_q κ_q ∧
      OrdinaryComparable W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ
        U_q O_q φ_q (e1QuotientSkyLine H_q)
        (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β_q κ_q ∧
      OrdinaryComparable U_q O_q φ_q (e1QuotientSkyLine H_q)
        (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β_q κ_q
        W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ := by
  obtain ⟨_, h, ρ, R₀, r, E_q, U_q, O_q, φ_q, Ψ_q, H_q, Γ_q, ℓ_q, tFactor, lam_q, aK_q, τ_q,
    β_pulled, κ_q, _, _, _, _, _,
    _, _, _, _, hhEin, hhNorm, hEqRad, _, _, hΨ0,
    hR₀_pos, hR₀_le, hFlat_body, hSLQ, htF_diff, htF_base, hLamQ_sl, hτQ_desc,
    _, hOrdPull, hPhysQ,
    _, _, _, _, _, _, _, _, _, _, _, _,
    hComp_fwd, hComp_bwd, _⟩ := hB1 hW
  have hFlatComm : HasFlatCommutingAlpha h E_q R₀ := ⟨hR₀_pos, hFlat_body⟩
  obtain ⟨U', O', ε, hU'_sub, hO'_eq, _, hE2, _, hLam_eq, _, _, _, _, hRestr⟩ :=
    hE2Bridge Λ h ρ E_q R₀ r U_q O_q φ_q Ψ_q H_q Γ_q ℓ_q tFactor lam_q aK_q τ_q
      hhNorm hEqRad hΨ0 hR₀_pos hR₀_le hFlatComm hSLQ htF_diff htF_base
      hOrdPull.1.1.2.1 hLamQ_sl hτQ_desc
  have hO'_sub : ∀ i j, O' i j ⊆ O_q i j := fun i j z hz => by
    rw [hO'_eq i j] at hz; exact hz.1
  have hβ_diff' : ∀ i j, DifferentiableOn ℂ (β_pulled i j) (O' i j) :=
    fun i j => (hOrdPull.1.1.2.2.2.2.2.2.2.2.2.1 i j).mono (hO'_sub i j)
  have hβ_coc' : ∀ i j l, ∀ z ∈ O' i j, φ_q i j z ∈ O' j l →
      β_pulled i l z = β_pulled i j z + lam_q i j z ^ 6 * β_pulled j l (φ_q i j z) :=
    fun i j l z hij hjl =>
      hOrdPull.1.1.2.2.2.2.2.2.2.2.2.2.1 i j l z (hO'_sub i j hij) (hO'_sub j l hjl)
  have hR := hRestr κ_q β_pulled β_pulled hOrdPull hPhysQ hβ_diff' hβ_coc'
  have ⟨_, hε_pos, _, _, hAtlas', hΓH, _, _, hH_in_U, _, _⟩ := hE2
  have hSky_mem : ∀ a ζ, (e1QuotientSkyLine H_q 0 a ζ).2 ∈ U' (e1QuotientSkyLine H_q 0 a ζ).1 := by
    intro a ζ
    unfold e1QuotientSkyLine
    by_cases hζ : ‖ζ‖ ≤ 1
    · simp only [hζ, ↓reduceIte]
      exact (hH_in_U a 0 (mem_ball_self hε_pos) ζ (by rw [mem_ball_zero_iff]; linarith)).1
    · simp only [hζ, ↓reduceIte]
      push Not at hζ
      have hinv : ‖ζ⁻¹‖ < (4 / 3 : ℝ) := by
        rw [norm_inv]
        have h1 : ‖ζ‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hζ
        linarith
      exact (hH_in_U (!a) 0 (mem_ball_self hε_pos) ζ⁻¹ (by simpa [mem_ball_zero_iff] using hinv)).1
  have hClassRefl : OrdinaryClassEquiv U' O' φ_q (e1QuotientSkyLine H_q) lam_q β_pulled β_pulled :=
    hOrdEq.1 hAtlas' hSky_mem
  have hComp_restr := hR.2.2 hClassRefl
  have hObj_norm : IsOrdinaryObject Λ U' O' φ_q (e1QuotientSkyLine H_q)
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β_pulled κ_q :=
    dec_isOrdinaryObject_lam_congr hLam_eq hR.1
  have hPhys_norm : IsOrdinaryPhysicalScale O' φ_q (e1QuotientSkyLine H_q)
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q h :=
    dec_isOrdinaryPhysicalScale_lam_congr hAtlas' hLam_eq hR.2.1
  have hτ_sec : ∀ c : Bool, ∀ z ∈ U' c, ∀ v : Point × ℂ,
      alphaThetaForm h E_q c (e1AlphaSection c z) v =
        τ_q c z (fderiv ℂ (H_q c) (e1AlphaSection c z) v) := by
    intro c z hz v
    have hz_q : z ∈ U_q c := (hU'_sub c).2 hz
    have h0_mem : (0 : Fin 2 → ℂ) ∈ ball (0 : Fin 2 → ℂ) (2 * r) :=
      mem_ball_self (by linarith [hSLQ.1])
    have hdesc := hτQ_desc c z hz_q 0 h0_mem v
    have ht0 : tFactor c 0 z = 1 := (htF_base c z hz_q).1
    have hΓ0 : Γ_q c 0 z = e1AlphaSection c z := ((hΓH c).2.2.1 z hz).1
    rw [ht0, hΓ0] at hdesc
    simpa using hdesc
  have hW_to_norm : OrdinaryComparable W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ
      U' O' φ_q (e1QuotientSkyLine H_q)
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β_pulled κ_q :=
    dec_ordinaryComparable_lam_congr_target hAtlas' hLam_eq
      (hOrdEq.2.2.2.2.2 hW.1.1 hOrdPull.1.1 hR.1.1.1 hComp_fwd hComp_restr.2)
  have hnorm_to_W : OrdinaryComparable U' O' φ_q (e1QuotientSkyLine H_q)
      (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β_pulled κ_q
      W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ :=
    dec_ordinaryComparable_lam_congr_source hLam_eq
      (hOrdEq.2.2.2.2.2 hR.1.1.1 hOrdPull.1.1 hW.1.1 hComp_restr.1 hComp_bwd)
  exact ⟨h, ρ, E_q, R₀, r / 2, ε, U', O', φ_q, H_q, Γ_q, aK_q, τ_q, β_pulled, κ_q,
    hhEin, ⟨hhNorm, hEqRad, hΨ0, hR₀_le, hE2, hObj_norm, hPhys_norm, hτ_sec⟩,
    hW_to_norm, hnorm_to_W⟩

/-! ### Section 4: Main theorem assembly (Theorem 7.4 & Theorem 2.4 cross-inverses) -/

theorem S_7_4_ordinary_counits_and_cross_inverses_v1
    (hT_2_3_ordinary_comparable_equiv : T_2_3_ordinary_comparable_equiv)
    (hT_2_4_metric_level : T_2_4_metric_level)
    (hT_2_4_ray_record_classification : T_2_4_ray_record_classification)
    (hT_3_1_residue_contour_rep_independent : T_3_1_residue_contour_rep_independent)
    (hT_7_1_ordinary_background_iso_quotient : T_7_1_ordinary_background_iso_quotient)
    (hT_7_2_quotient_contour_rigidity : T_7_2_quotient_contour_rigidity)
    (hT_7_2_short_leaf_e2_bridge : T_7_2_short_leaf_e2_bridge)
    (hT_7_3_neg_massless_free_records : T_7_3_neg_massless_free_records)
    (hT_7_3_ordinary_registration : T_7_3_ordinary_registration)
    (hT_e_1_penrose_inverse : T_e_1_penrose_inverse) :
    T_7_4_ordinary_counits_and_cross_inverses := by
  -- Clause (1): Independent decoder `d_rec : 𝔚_Λ → 𝒜_Λ` on ALL independent `W ∈ 𝔚_Λ`
  have hClause1 : ∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      (∃! p : ((r : ℕ) → Spinor.FreePlus ℂ r) × ((r : ℕ) → Spinor.FreeMinus ℂ r),
        IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ p.1 p.2) ∧
      IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ
        (ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ)
        (ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ) ∧
      IsOriginalInput (ordinaryTupleDecodeInput Λ W) ∧
      generationPlus (ordinaryTupleDecodeInput Λ W) =
        ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ ∧
      generationMinus (ordinaryTupleDecodeInput Λ W) =
        ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ := by
    intro Λ ι W hW
    obtain ⟨h, ρ, E_q, R₀, r, ε, U_q, O_q, φ_q, H_q, Γ_q, aK_q, τ_q, β_q, κ_q,
      hhEin, hNorm, hW_to_Z, hZ_to_W⟩ :=
      dec_exists_normalized_comparable hT_2_3_ordinary_comparable_equiv
        hT_7_1_ordinary_background_iso_quotient hT_7_2_short_leaf_e2_bridge W hW
    let Uplus := germPlusRecord Λ h
    let Uminus := negMasslessFreeRecord (e1CurvedContour2Chart h E_q H_q Γ_q (β_q false true))
    have hDec₀ : IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ Uplus Uminus :=
      ⟨h, ρ, E_q, R₀, r, ε, U_q, O_q, φ_q, H_q, Γ_q, aK_q, τ_q, β_q, κ_q,
        hNorm, hW_to_Z, rfl, rfl⟩
    have hUniq : ∀ p : ((r : ℕ) → Spinor.FreePlus ℂ r) × ((r : ℕ) → Spinor.FreeMinus ℂ r),
        IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ p.1 p.2 →
        p = (Uplus, Uminus) := by
      rintro ⟨U1, U2⟩ ⟨h', ρ', E', R₀', r', ε', U', O', φ', H', Γ', aK', τ', β', κ',
        hNorm', hW_to_Z', hU1, hU2⟩
      have hZ_to_Z' := hT_2_3_ordinary_comparable_equiv.2.2.2.2.2
        hNorm.2.2.2.2.2.1.1.1 hW.1.1 hNorm'.2.2.2.2.2.1.1.1 hZ_to_W hW_to_Z'
      have hRig := (hT_7_2_quotient_contour_rigidity Λ
        h ρ R₀ r ε E_q U_q O_q φ_q H_q Γ_q
          (e1TwoChartBundleTrans h E_q φ_q Γ_q) aK_q τ_q β_q κ_q
        h' ρ' R₀' r' ε' E' U' O' φ' H' Γ'
          (e1TwoChartBundleTrans h' E' φ' Γ') aK' τ' β' κ'
        hNorm.1 hNorm.2.1 hNorm.2.2.2.1
        hNorm'.1 hNorm'.2.1 hNorm'.2.2.2.1
        hNorm.2.2.2.2.1 hNorm'.2.2.2.2.1
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
        hNorm.2.2.2.2.2.2.2 hNorm'.2.2.2.2.2.2.2
        hNorm.2.2.2.2.2.1 hNorm'.2.2.2.2.2.1
        hNorm.2.2.2.2.2.2.1 hNorm'.2.2.2.2.2.2.1).1 hZ_to_Z'
      obtain ⟨ε₀, hε₀_pos, _, hP_eq⟩ := hRig.2.2.2
      exact Prod.ext (hU1.trans hRig.1.symm)
        (hU2.trans (dec_negMasslessFreeRecord_congr_germ hε₀_pos hP_eq).symm)
    have hex_dec : ∃ U1 U2, IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ U1 U2 :=
      ⟨Uplus, Uminus, hDec₀⟩
    have hFP : ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ = Uplus := by
      unfold ordinaryFreePlus
      rw [dite_eq_left hex_dec]
      exact congrArg Prod.fst (hUniq (_, _) (Classical.choose_spec (Classical.choose_spec hex_dec)))
    have hFM : ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ = Uminus := by
      unfold ordinaryFreeMinus
      rw [dite_eq_left hex_dec]
      exact congrArg Prod.snd (hUniq (_, _) (Classical.choose_spec (Classical.choose_spec hex_dec)))
    -- Plus side: `IsCechClassRep (ordinaryEncodePlusRep Uplus)` and exact flat-contour recovery
    obtain ⟨⟨δp, ρp, hIn_h⟩, hgp_rec, _⟩ :=
      dec_germ_records_exact hT_2_4_metric_level hT_3_1_residue_contour_rep_independent Λ h hhEin
    have hex_p : ∃ p : ℝ × ℝ, IsCechRep p.1 p.2 (residueEncoderPlus Uplus) := ⟨(δp, ρp), hIn_h.1⟩
    have hrep_p : IsCechClassRep (ordinaryEncodePlusRep Uplus) := by
      unfold IsCechClassRep ordinaryEncodePlusRep
      rw [dite_eq_left hex_p]
      exact Classical.choose_spec hex_p
    have hfn_p : (ordinaryEncodePlusRep Uplus).2.2 = residueEncoderPlus Uplus := by
      unfold ordinaryEncodePlusRep; rw [dite_eq_left hex_p]
    -- Minus side: `P_Z(β_q false true)` is curved massless, hence factorial and valid Čech rep
    have hPI := hT_e_1_penrose_inverse Λ h ρ E_q R₀ r ε U_q O_q φ_q H_q Γ_q
      hNorm.1 hNorm.2.1 hNorm.2.2.2.1 hNorm.2.2.2.2.1
    have hβ_diff : DifferentiableOn ℂ (β_q false true) (O_q false true) :=
      hNorm.2.2.2.2.2.1.1.1.2.2.2.2.2.2.2.2.2.1 false true
    have hPZ_ml : IsNegMasslessOn h E_q ε (e1CurvedContour2Chart h E_q H_q Γ_q (β_q false true)) :=
      hPI.2.2.2.1.2.1 (β_q false true) hβ_diff
    obtain ⟨hUm_fac, δm, ρm, hrep_m0⟩ :=
      hT_7_3_neg_massless_free_records.2.1 ε
        (e1CurvedContour2Chart h E_q H_q Γ_q (β_q false true)) hPZ_ml.1 hPZ_ml.2.1
    have hex_m : ∃ p : ℝ × ℝ, IsCechRep p.1 p.2 (residueEncoderMinus Uminus) := ⟨(δm, ρm), hrep_m0⟩
    have hrep_m : IsCechClassRep (ordinaryEncodeMinusRep Uminus) := by
      unfold IsCechClassRep ordinaryEncodeMinusRep
      rw [dite_eq_left hex_m]
      exact Classical.choose_spec hex_m
    have hfn_m : (ordinaryEncodeMinusRep Uminus).2.2 = residueEncoderMinus Uminus := by
      unfold ordinaryEncodeMinusRep; rw [dite_eq_left hex_m]
    have hcoh_m : CechCohomologous (-6)
        (ordinaryEncodeMinusRep Uminus).1 (ordinaryEncodeMinusRep Uminus).2.1
        (ordinaryEncodeMinusRep Uminus).2.2 δm ρm (residueEncoderMinus Uminus) := by
      rw [hfn_m]
      exact dec_cech_same_fun (by rwa [← hfn_m]) hrep_m0
    obtain ⟨_, _, _, hgm_rec⟩ := hT_3_1_residue_contour_rep_independent.2.2 Uminus hUm_fac
      (ordinaryEncodeMinusRep Uminus).1 (ordinaryEncodeMinusRep Uminus).2.1
      (ordinaryEncodeMinusRep Uminus).2.2 δm ρm hrep_m hcoh_m
    have hgen_p : generationPlus (ordinaryTupleDecodeInput Λ W) = Uplus := by
      unfold generationPlus ordinaryTupleDecodeInput ordinaryDecodeInput
      rw [hFP, hfn_p]
      exact hgp_rec
    have hgen_m : generationMinus (ordinaryTupleDecodeInput Λ W) = Uminus := by
      unfold generationMinus ordinaryTupleDecodeInput ordinaryDecodeInput
      rw [hFM]
      exact funext hgm_rec
    refine ⟨⟨(Uplus, Uminus), hDec₀, hUniq⟩, ?_, ?_, ?_, ?_⟩
    · rw [hFP, hFM]; exact hDec₀
    · unfold ordinaryTupleDecodeInput ordinaryDecodeInput
      rw [hFP, hFM]
      exact ⟨hrep_p, hrep_m⟩
    · rw [hFP]; exact hgen_p
    · rw [hFM]; exact hgen_m
  -- Clause (2a): First counit `d_rec ∘ Γ = 1`
  have hClause2a : ∀ (Λ : ℂ) (a : OriginalInputRep), IsOriginalInput a →
      IsOrdinaryTuple Λ (ordinaryRegister Λ a) ∧
      IsOriginalInput (ordinaryTupleDecodeInput Λ (ordinaryRegister Λ a)) ∧
      OriginalInputEquiv (ordinaryTupleDecodeInput Λ (ordinaryRegister Λ a)) a ∧
      OriginalInputEquiv a (ordinaryTupleDecodeInput Λ (ordinaryRegister Λ a)) := by
    intro Λ a ha
    have hR := hT_7_3_ordinary_registration.2.1 Λ a ha
    exact ⟨hR.2.1, hR.2.2.2.2.2.1, hR.2.2.2.2.2.2.1, hR.2.2.2.2.2.2.2⟩
  -- Clause (2b): Second counit `Γ ∘ d_rec ≃ 1` on ALL independent `W ∈ 𝔚_Λ`
  have hClause2b : ∀ (Λ : ℂ) (ι : Type) (W : OrdinaryTuple ι), IsOrdinaryTuple Λ W →
      OrdinaryTupleComparable (ordinaryRegister Λ (ordinaryTupleDecodeInput Λ W)) W ∧
      OrdinaryTupleComparable W (ordinaryRegister Λ (ordinaryTupleDecodeInput Λ W)) := by
    intro Λ ι W hW
    obtain ⟨h₁, ρ₁, E₁, R₀₁, r₁, ε₁, U₁, O₁, φ₁, H₁, Γ₁, aK₁, τ₁, β₁, κ₁,
      _, hNorm₁, hW_to_Z₁, hZ₁_to_W⟩ :=
      dec_exists_normalized_comparable hT_2_3_ordinary_comparable_equiv
        hT_7_1_ordinary_background_iso_quotient hT_7_2_short_leaf_e2_bridge W hW
    have hC1 := hClause1 Λ ι W hW
    have hDec₁ : IsOrdinaryDecodedRecords Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ
        (germPlusRecord Λ h₁)
        (negMasslessFreeRecord (e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₁ false true))) :=
      ⟨h₁, ρ₁, E₁, R₀₁, r₁, ε₁, U₁, O₁, φ₁, H₁, Γ₁, aK₁, τ₁, β₁, κ₁,
        hNorm₁, hW_to_Z₁, rfl, rfl⟩
    have hPair_eq : (ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ,
        ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ) =
        (germPlusRecord Λ h₁,
          negMasslessFreeRecord (e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₁ false true))) :=
      (hC1.1.unique hC1.2.1 hDec₁)
    have hFP₁ : generationPlus (ordinaryTupleDecodeInput Λ W) = germPlusRecord Λ h₁ :=
      hC1.2.2.2.1.trans (congrArg Prod.fst hPair_eq)
    have hFM₁ : generationMinus (ordinaryTupleDecodeInput Λ W) =
        negMasslessFreeRecord (e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₁ false true)) :=
      hC1.2.2.2.2.trans (congrArg Prod.snd hPair_eq)
    set aW := ordinaryTupleDecodeInput Λ W
    set W₂ := ordinaryRegister Λ aW
    have hW₂_reg := (hT_7_3_ordinary_registration.2.1 Λ aW hC1.2.2.1).1
    obtain ⟨h₂, ρ₂, E₂, R₀₂, r₂, ε₂, H₂, Γ₂, ψ₂, hNorm₂, hℓ₂, hlam₂, hψ₂_ml, hβ₂, hP₂, hM₂⟩ := hW₂_reg
    have hplus_eq : germPlusRecord Λ h₁ = germPlusRecord Λ h₂ :=
      hFP₁.symm.trans hP₂.symm
    have hPI₁ := hT_e_1_penrose_inverse Λ h₁ ρ₁ E₁ R₀₁ r₁ ε₁ U₁ O₁ φ₁ H₁ Γ₁
      hNorm₁.1 hNorm₁.2.1 hNorm₁.2.2.2.1 hNorm₁.2.2.2.2.1
    have hPI₂ := hT_e_1_penrose_inverse Λ h₂ ρ₂ E₂ R₀₂ r₂ ε₂ W₂.U W₂.O W₂.φ H₂ Γ₂
      hNorm₂.1 hNorm₂.2.1 hNorm₂.2.2.2.1 hNorm₂.2.2.2.2.1
    have hP0₁ : ∀ x ∈ ball (0 : Point) ε₁, ∀ B : Fin 4 → SpinIndex,
        e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (fun _ => 0) x B = 0 := by
      intro x hx B
      simpa using hPI₁.2.2.2.1.2.2 (fun _ => 0) (fun _ => 0)
        (differentiableOn_const 0) (differentiableOn_const 0) x hx B
    have hP0₂ : ∀ x ∈ ball (0 : Point) ε₂, ∀ B : Fin 4 → SpinIndex,
        e1CurvedContour2Chart h₂ E₂ H₂ Γ₂ (fun _ => 0) x B = 0 := by
      intro x hx B
      simpa using hPI₂.2.2.2.1.2.2 (fun _ => 0) (fun _ => 0)
        (differentiableOn_const 0) (differentiableOn_const 0) x hx B
    have hRig0 := hT_7_2_quotient_contour_rigidity Λ
      h₁ ρ₁ R₀₁ r₁ ε₁ E₁ U₁ O₁ φ₁ H₁ Γ₁
        (e1TwoChartBundleTrans h₁ E₁ φ₁ Γ₁) aK₁ τ₁ (fun _ _ _ => 0) κ₁
      h₂ ρ₂ R₀₂ r₂ ε₂ E₂ W₂.U W₂.O W₂.φ H₂ Γ₂
        (e1TwoChartBundleTrans h₂ E₂ W₂.φ Γ₂) W₂.aK W₂.τ (fun _ _ _ => 0) W₂.κ
      hNorm₁.1 hNorm₁.2.1 hNorm₁.2.2.2.1
      hNorm₂.1 hNorm₂.2.1 hNorm₂.2.2.2.1
      hNorm₁.2.2.2.2.1 hNorm₂.2.2.2.2.1
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      hNorm₁.2.2.2.2.2.2.2 hNorm₂.2.2.2.2.2.2.2
      (dec_isOrdinaryObject_zero_cocycle hNorm₁.2.2.2.2.2.1)
      (dec_isOrdinaryObject_zero_cocycle hNorm₂.2.2.2.2.2.1)
      hNorm₁.2.2.2.2.2.2.1 hNorm₂.2.2.2.2.2.2.1
    have hComp0 := (hRig0.2 hplus_eq
      ⟨min ε₁ ε₂, lt_min hNorm₁.2.2.2.2.1.2.1 hNorm₂.2.2.2.2.1.2.1,
        fun x hx B => by
          rw [hP0₁ x (Metric.ball_subset_ball (min_le_left _ _) hx) B,
            hP0₂ x (Metric.ball_subset_ball (min_le_right _ _) hx) B]⟩).1
    have hbg_eq := hRig0.1 hComp0
    obtain ⟨δ_bg, hδ_bg_pos, hbg_ball⟩ :=
      Metric.eventually_nhds_iff_ball.mp (hbg_eq.2.1.and hbg_eq.2.2.1)
    let ψ₁ := e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₁ false true)
    have hψ₁_ml : IsNegMasslessOn h₁ E₁ ε₁ ψ₁ :=
      hPI₁.2.2.2.1.2.1 (β₁ false true) (hNorm₁.2.2.2.2.2.1.1.1.2.2.2.2.2.2.2.2.2.1 false true)
    have hε₁_le_ρ₁ : ε₁ ≤ ρ₁ := by
      have hε₁_lt_r₁ := hNorm₁.2.2.2.2.1.2.2.1
      have h2r₁_lt_R₀₁ := hNorm₁.2.2.2.2.1.2.2.2.1
      have hε₁_pos := hNorm₁.2.2.2.2.1.2.1
      linarith [hNorm₁.2.2.2.1]
    set ρ₀ : ℝ := min δ_bg (min ε₁ ρ₂)
    have hρ₀_pos : 0 < ρ₀ := lt_min hδ_bg_pos (lt_min hNorm₁.2.2.2.2.1.2.1 hNorm₂.1.1)
    have hρ₀_le_ε₁ : ρ₀ ≤ ε₁ := le_trans (min_le_right _ _) (min_le_left _ _)
    have hρ₀_le_ρ₁ : ρ₀ ≤ ρ₁ := le_trans hρ₀_le_ε₁ hε₁_le_ρ₁
    have hρ₀_le_ρ₂ : ρ₀ ≤ ρ₂ := le_trans (min_le_right _ _) (min_le_right _ _)
    have hρ₀_le_bg : ρ₀ ≤ δ_bg := min_le_left _ _
    have hψ₁_ρ₀ : IsNegMasslessOn h₁ E₁ ρ₀ ψ₁ :=
      ⟨hρ₀_pos, fun B x hx => hψ₁_ml.2.1 B x (Metric.ball_subset_ball hρ₀_le_ε₁ hx),
        fun x hx B σ => hψ₁_ml.2.2.1 x (Metric.ball_subset_ball hρ₀_le_ε₁ hx) B σ,
        fun x hx A B => hψ₁_ml.2.2.2 x (Metric.ball_subset_ball hρ₀_le_ε₁ hx) A B⟩
    have hψ₂_ρ₀ : IsNegMasslessOn h₁ E₁ ρ₀ ψ₂ :=
      dec_isNegMasslessOn_congr_bg
        (fun y hy => (hbg_ball y (Metric.ball_subset_ball hρ₀_le_bg hy)).1)
        (fun y hy => (hbg_ball y (Metric.ball_subset_ball hρ₀_le_bg hy)).2)
        ⟨hρ₀_pos, fun B x hx => hψ₂_ml.2.1 B x (Metric.ball_subset_ball hρ₀_le_ρ₂ hx),
          fun x hx B σ => hψ₂_ml.2.2.1 x (Metric.ball_subset_ball hρ₀_le_ρ₂ hx) B σ,
          fun x hx A B => hψ₂_ml.2.2.2 x (Metric.ball_subset_ball hρ₀_le_ρ₂ hx) A B⟩
    have hdiff_ml : IsNegMasslessOn h₁ E₁ ρ₀ (fun x B => ψ₁ x B - ψ₂ x B) :=
      dec_isNegMasslessOn_sub hψ₁_ρ₀ hψ₂_ρ₀
    have hdiff_zero : ∀ r : ℕ, negMasslessFreeRecord (fun x B => ψ₁ x B - ψ₂ x B) r = 0 := by
      intro r
      rw [dec_negMasslessFreeRecord_sub hρ₀_pos hψ₁_ρ₀.2.1 hψ₂_ρ₀.2.1 r, hM₂]
      have hEq : negMasslessFreeRecord ψ₁ r = generationMinus aW r := congrFun hFM₁.symm r
      rw [hEq]
      exact sub_self _
    have hψ_eq : ∀ x ∈ ball (0 : Point) ρ₀, ∀ B : Fin 4 → SpinIndex, ψ₁ x B = ψ₂ x B := by
      intro x hx B
      exact sub_eq_zero.mp (hT_7_3_neg_massless_free_records.2.2.1 Λ h₁ ρ₁ ρ₀ E₁
        (fun y C => ψ₁ y C - ψ₂ y C) hNorm₁.1 hNorm₁.2.1 hρ₀_pos hρ₀_le_ρ₁ hdiff_ml hdiff_zero x hx B)
    have hε₀_pos : 0 < min ρ₀ (min ε₁ ε₂) :=
      lt_min hρ₀_pos (lt_min hNorm₁.2.2.2.2.1.2.1 hNorm₂.2.2.2.2.1.2.1)
    have hP_match : ∀ x ∈ ball (0 : Point) (min ρ₀ (min ε₁ ε₂)), ∀ B : Fin 4 → SpinIndex,
        e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₁ false true) x B =
          e1CurvedContour2Chart h₂ E₂ H₂ Γ₂ (W₂.β false true) x B := by
      intro x hx B
      have hβ₂' : W₂.β false true = e1PenroseInverse h₂ E₂ W₂.φ Γ₂ ψ₂ := hβ₂ false true
      rw [hβ₂']
      have h2 := (hPI₂.2.2.1.2.1 ρ₂ ψ₂ hNorm₂.2.2.2.1 le_rfl hψ₂_ml).2.2 x
        (Metric.ball_subset_ball (le_trans (min_le_right _ _) (min_le_right _ _)) hx) B
      rw [h2]
      exact hψ_eq x (Metric.ball_subset_ball (min_le_left _ _) hx) B
    have hComp_Z := (hT_7_2_quotient_contour_rigidity Λ
      h₁ ρ₁ R₀₁ r₁ ε₁ E₁ U₁ O₁ φ₁ H₁ Γ₁
        (e1TwoChartBundleTrans h₁ E₁ φ₁ Γ₁) aK₁ τ₁ β₁ κ₁
      h₂ ρ₂ R₀₂ r₂ ε₂ E₂ W₂.U W₂.O W₂.φ H₂ Γ₂
        (e1TwoChartBundleTrans h₂ E₂ W₂.φ Γ₂) W₂.aK W₂.τ W₂.β W₂.κ
      hNorm₁.1 hNorm₁.2.1 hNorm₁.2.2.2.1
      hNorm₂.1 hNorm₂.2.1 hNorm₂.2.2.2.1
      hNorm₁.2.2.2.2.1 hNorm₂.2.2.2.2.1
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      hNorm₁.2.2.2.2.2.2.2 hNorm₂.2.2.2.2.2.2.2
      hNorm₁.2.2.2.2.2.1 hNorm₂.2.2.2.2.2.1
      hNorm₁.2.2.2.2.2.2.1 hNorm₂.2.2.2.2.2.2.1).2 hplus_eq ⟨min ρ₀ (min ε₁ ε₂), hε₀_pos, hP_match⟩
    have hW₂_to_W : OrdinaryTupleComparable W₂ W := by
      unfold OrdinaryTupleComparable
      rw [hℓ₂, hlam₂]
      exact hT_2_3_ordinary_comparable_equiv.2.2.2.2.2
        hNorm₂.2.2.2.2.2.1.1.1 hNorm₁.2.2.2.2.2.1.1.1 hW.1.1 hComp_Z.2 hZ₁_to_W
    have hW_to_W₂ : OrdinaryTupleComparable W W₂ := by
      unfold OrdinaryTupleComparable
      rw [hℓ₂, hlam₂]
      exact hT_2_3_ordinary_comparable_equiv.2.2.2.2.2
        hW.1.1 hNorm₁.2.2.2.2.2.1.1.1 hNorm₂.2.2.2.2.2.1.1.1 hW_to_Z₁ hComp_Z.1
    exact ⟨hW₂_to_W, hW_to_W₂⟩
  -- Clause (2c): Full equivalence classification on ALL independent `𝔚_Λ`
  have hClause2c : ∀ (Λ : ℂ) (ι₁ ι₂ : Type) (W₁ : OrdinaryTuple ι₁) (W₂ : OrdinaryTuple ι₂),
      IsOrdinaryTuple Λ W₁ → IsOrdinaryTuple Λ W₂ →
      (OrdinaryTupleComparable W₁ W₂ ↔
        OriginalInputEquiv (ordinaryTupleDecodeInput Λ W₁) (ordinaryTupleDecodeInput Λ W₂)) := by
    intro Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂
    have hC1 := hClause1 Λ ι₁ W₁ hW₁
    have hC2 := hClause1 Λ ι₂ W₂ hW₂
    constructor
    · intro hComp
      obtain ⟨h₁, ρ₁, E₁, R₀₁, r₁, ε₁, U₁, O₁, φ₁, H₁, Γ₁, aK₁, τ₁, β₁, κ₁,
        _, hNorm₁, hW₁_to_Z₁, hZ₁_to_W₁⟩ :=
        dec_exists_normalized_comparable hT_2_3_ordinary_comparable_equiv
          hT_7_1_ordinary_background_iso_quotient hT_7_2_short_leaf_e2_bridge W₁ hW₁
      obtain ⟨h₂, ρ₂, E₂, R₀₂, r₂, ε₂, U₂, O₂, φ₂, H₂, Γ₂, aK₂, τ₂, β₂, κ₂,
        _, hNorm₂, hW₂_to_Z₂, _⟩ :=
        dec_exists_normalized_comparable hT_2_3_ordinary_comparable_equiv
          hT_7_1_ordinary_background_iso_quotient hT_7_2_short_leaf_e2_bridge W₂ hW₂
      have hZ₁_to_W₂ := hT_2_3_ordinary_comparable_equiv.2.2.2.2.2
        hNorm₁.2.2.2.2.2.1.1.1 hW₁.1.1 hW₂.1.1 hZ₁_to_W₁ hComp
      have hZ₁_to_Z₂ := hT_2_3_ordinary_comparable_equiv.2.2.2.2.2
        hNorm₁.2.2.2.2.2.1.1.1 hW₂.1.1 hNorm₂.2.2.2.2.2.1.1.1 hZ₁_to_W₂ hW₂_to_Z₂
      have hRig := (hT_7_2_quotient_contour_rigidity Λ
        h₁ ρ₁ R₀₁ r₁ ε₁ E₁ U₁ O₁ φ₁ H₁ Γ₁
          (e1TwoChartBundleTrans h₁ E₁ φ₁ Γ₁) aK₁ τ₁ β₁ κ₁
        h₂ ρ₂ R₀₂ r₂ ε₂ E₂ U₂ O₂ φ₂ H₂ Γ₂
          (e1TwoChartBundleTrans h₂ E₂ φ₂ Γ₂) aK₂ τ₂ β₂ κ₂
        hNorm₁.1 hNorm₁.2.1 hNorm₁.2.2.2.1
        hNorm₂.1 hNorm₂.2.1 hNorm₂.2.2.2.1
        hNorm₁.2.2.2.2.1 hNorm₂.2.2.2.2.1
        (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
        hNorm₁.2.2.2.2.2.2.2 hNorm₂.2.2.2.2.2.2.2
        hNorm₁.2.2.2.2.2.1 hNorm₂.2.2.2.2.2.1
        hNorm₁.2.2.2.2.2.2.1 hNorm₂.2.2.2.2.2.2.1).1 hZ₁_to_Z₂
      obtain ⟨ε₀, hε₀_pos, _, hP_eq⟩ := hRig.2.2.2
      have hDec₁ : IsOrdinaryDecodedRecords Λ W₁.U W₁.O W₁.φ W₁.ℓ W₁.lam W₁.aK W₁.τ W₁.β W₁.κ
          (germPlusRecord Λ h₁)
          (negMasslessFreeRecord (e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₁ false true))) :=
        ⟨h₁, ρ₁, E₁, R₀₁, r₁, ε₁, U₁, O₁, φ₁, H₁, Γ₁, aK₁, τ₁, β₁, κ₁, hNorm₁, hW₁_to_Z₁, rfl, rfl⟩
      have hDec₂ : IsOrdinaryDecodedRecords Λ W₂.U W₂.O W₂.φ W₂.ℓ W₂.lam W₂.aK W₂.τ W₂.β W₂.κ
          (germPlusRecord Λ h₂)
          (negMasslessFreeRecord (e1CurvedContour2Chart h₂ E₂ H₂ Γ₂ (β₂ false true))) :=
        ⟨h₂, ρ₂, E₂, R₀₂, r₂, ε₂, U₂, O₂, φ₂, H₂, Γ₂, aK₂, τ₂, β₂, κ₂, hNorm₂, hW₂_to_Z₂, rfl, rfl⟩
      have hPair₁ : (ordinaryFreePlus Λ W₁.U W₁.O W₁.φ W₁.ℓ W₁.lam W₁.aK W₁.τ W₁.β W₁.κ,
          ordinaryFreeMinus Λ W₁.U W₁.O W₁.φ W₁.ℓ W₁.lam W₁.aK W₁.τ W₁.β W₁.κ) =
          (germPlusRecord Λ h₁,
            negMasslessFreeRecord (e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₁ false true))) :=
        hC1.1.unique hC1.2.1 hDec₁
      have hPair₂ : (ordinaryFreePlus Λ W₂.U W₂.O W₂.φ W₂.ℓ W₂.lam W₂.aK W₂.τ W₂.β W₂.κ,
          ordinaryFreeMinus Λ W₂.U W₂.O W₂.φ W₂.ℓ W₂.lam W₂.aK W₂.τ W₂.β W₂.κ) =
          (germPlusRecord Λ h₂,
            negMasslessFreeRecord (e1CurvedContour2Chart h₂ E₂ H₂ Γ₂ (β₂ false true))) :=
        hC2.1.unique hC2.2.1 hDec₂
      refine (hT_7_3_ordinary_registration.1 _ _ hC1.2.2.1 hC2.2.2.1).mpr ⟨?_, ?_⟩
      · exact hC1.2.2.2.1.trans ((congrArg Prod.fst hPair₁).trans
          (hRig.1.trans ((congrArg Prod.fst hPair₂).symm.trans hC2.2.2.2.1.symm)))
      · exact hC1.2.2.2.2.trans ((congrArg Prod.snd hPair₁).trans
          ((dec_negMasslessFreeRecord_congr_germ hε₀_pos hP_eq).trans
            ((congrArg Prod.snd hPair₂).symm.trans hC2.2.2.2.2.symm)))
    · intro hEq
      have hRegCmp := (hT_7_3_ordinary_registration.2.2.1 Λ _ _ hC1.2.2.1 hC2.2.2.1 hEq).1
      have hW₁_reg := (hClause2b Λ ι₁ W₁ hW₁).2
      have hW₂_reg := (hClause2b Λ ι₂ W₂ hW₂).1
      have hG₁_obj := (hClause2a Λ _ hC1.2.2.1).1
      have hG₂_obj := (hClause2a Λ _ hC2.2.2.1).1
      exact hT_2_3_ordinary_comparable_equiv.2.2.2.2.2 hW₁.1.1 hG₂_obj.1.1 hW₂.1.1
        (hT_2_3_ordinary_comparable_equiv.2.2.2.2.2 hW₁.1.1 hG₁_obj.1.1 hG₂_obj.1.1 hW₁_reg hRegCmp)
        hW₂_reg
  refine ⟨hClause1, hClause2a, hClause2b, hClause2c, ?_⟩
  intro P _ hRT
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Clause (3a): `(Γ ∘ ℰ) ∘ (𝒢 ∘ d_rec) ≃ id_{𝔚_Λ}` on ALL independent `W ∈ 𝔚_Λ`
    intro Λ ι W hW
    have hC1 := hClause1 Λ ι W hW
    set aW := ordinaryTupleDecodeInput Λ W
    refine ⟨hRT.2.1 Λ aW hC1.2.2.1, ?_⟩
    intro Wc B hGen
    obtain ⟨_, _, _, gW, hgW_rec, _, hgW_ein, _, _, _, _, _, hgW_plus, hgW_minus, hgW_ex, _, _⟩ := hGen
    have hgpW : germPlusRecord Λ gW = ordinaryFreePlus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ :=
      hgW_plus.trans hC1.2.2.2.1
    have hgmW : germMinusRecord Λ gW = ordinaryFreeMinus Λ W.U W.O W.φ W.ℓ W.lam W.aK W.τ W.β W.κ :=
      hgW_minus.trans hC1.2.2.2.2
    refine ⟨gW, hgW_rec, hgW_ein, hgpW, hgmW, hgW_ex, ?_⟩
    intro δ ρ hIn_gW
    obtain ⟨_, hgWp_ex, hgWm_ex⟩ :=
      dec_germ_records_exact hT_2_4_metric_level hT_3_1_residue_contour_rep_independent Λ gW hgW_ein
    have hEq_aW : OriginalInputEquiv (germInput Λ gW δ ρ) aW :=
      (hT_7_3_ordinary_registration.1 (germInput Λ gW δ ρ) aW hIn_gW hC1.2.2.1).mpr
        ⟨hgWp_ex.trans hgW_plus, hgWm_ex.trans hgW_minus⟩
    have hRegCmp := hT_7_3_ordinary_registration.2.2.1 Λ (germInput Λ gW δ ρ) aW hIn_gW hC1.2.2.1 hEq_aW
    have hG1_obj := (hClause2a Λ _ hIn_gW).1
    have hG2_obj := (hClause2a Λ _ hC1.2.2.1).1
    have hCounit := hClause2b Λ ι W hW
    refine ⟨hEq_aW,
      hT_2_3_ordinary_comparable_equiv.2.2.2.2.2 hG1_obj.1.1 hG2_obj.1.1 hW.1.1 hRegCmp.1 hCounit.1,
      hT_2_3_ordinary_comparable_equiv.2.2.2.2.2 hW.1.1 hG2_obj.1.1 hG1_obj.1.1 hCounit.2 hRegCmp.2⟩
  · -- Clause (3b): `(𝒢 ∘ d_rec) ∘ (Γ ∘ ℰ) ≃ id_{𝔖_Λ}` on ALL independent `S ∈ 𝔖_Λ`
    intro Λ ι hFin S hS
    have hS_RT := hRT.2.2.2.2 Λ ι hFin S hS
    refine ⟨hS_RT.1, ?_⟩
    intro gS hgS_rec
    have hgS_RT := hS_RT.2 gS hgS_rec
    have hgS_ein : IsMarkedEinsteinGerm Λ gS := hgS_RT.1
    obtain ⟨δ₀, ρ₀, hIn₀, _, _⟩ := hgS_RT.2
    refine ⟨hgS_ein, ⟨δ₀, ρ₀, hIn₀⟩, ?_⟩
    intro δ ρ hIn_gS
    set WS := ordinaryRegister Λ (germInput Λ gS δ ρ)
    set aDec := ordinaryTupleDecodeInput Λ WS
    have hC2 := hClause2a Λ (germInput Λ gS δ ρ) hIn_gS
    have haDec : IsOriginalInput aDec := hC2.2.1
    have hEq_dec : OriginalInputEquiv aDec (germInput Λ gS δ ρ) := hC2.2.2.1
    obtain ⟨_, hgSp_ex, hgSm_ex⟩ :=
      dec_germ_records_exact hT_2_4_metric_level hT_3_1_residue_contour_rep_independent Λ gS hgS_ein
    obtain ⟨hDec_p, hDec_m⟩ :=
      (hT_7_3_ordinary_registration.1 aDec (germInput Λ gS δ ρ) haDec hIn_gS).mp hEq_dec
    have hgp_eq : germPlusRecord Λ gS = generationPlus aDec := (hDec_p.trans hgSp_ex).symm
    have hgm_eq : germMinusRecord Λ gS = generationMinus aDec := (hDec_m.trans hgSm_ex).symm
    refine ⟨hC2.1, haDec, hEq_dec, hRT.2.1 Λ aDec haDec, ?_⟩
    intro Wc B hGen
    obtain ⟨_, _, _, g', hg'_rec, _, hg'_ein, _, _, _, _, _, _, _, _, hg'_iso, hg'_cmp⟩ := hGen
    have hiso := hg'_iso gS hgS_ein hgp_eq hgm_eq
    have hcmp := hg'_cmp ι hFin S hS gS hgS_rec hgp_eq hgm_eq
    exact ⟨g', hg'_rec, hg'_ein, hiso.1, hiso.2, hcmp.1, hcmp.2.1, hcmp.2.2.1,
      hcmp.2.2.2.1, hcmp.2.2.2.2.1, hcmp.2.2.2.2.2⟩
  · -- Clause (3c), direction 1: `OrdinaryTupleComparable W₁ W₂ → RayComparableT (𝒢(d_rec W₁)) (𝒢(d_rec W₂))`
    intro Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂ hComp Wc₁ Wc₂ B₁ B₂ hGen₁ hGen₂
    have hC1 := hClause1 Λ ι₁ W₁ hW₁
    have hC2 := hClause1 Λ ι₂ W₂ hW₂
    have hEq := (hClause2c Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂).mp hComp
    obtain ⟨hgp_eq, hgm_eq⟩ :=
      (hT_7_3_ordinary_registration.1 _ _ hC1.2.2.1 hC2.2.2.1).mp hEq
    obtain ⟨_, _, _, g₁, _, _, _, _, _, _, _, _, _, _, _, _, hg₁_cmp⟩ := hGen₁
    obtain ⟨hRay₂, _, _, g₂, hg₂_rec, _, _, _, _, _, _, _, hg₂_plus, hg₂_minus, _, _, _⟩ := hGen₂
    have hcmp := hg₁_cmp K5Chart inferInstance (B₂.ray 0 1) hRay₂ g₂ hg₂_rec
      (hg₂_plus.trans hgp_eq.symm) (hg₂_minus.trans hgm_eq.symm)
    exact ⟨hcmp.2.2.1, hcmp.2.2.2.1⟩
  · -- Clause (3c), direction 2: `RayComparableT S₁ S₂ → OrdinaryTupleComparable (Γ(ℰ S₁)) (Γ(ℰ S₂))`
    intro Λ ι₁ ι₂ hFin₁ hFin₂ S₁ S₂ g₁ g₂ hS₁ hS₂ hg₁_rec hg₂_rec hCompS δ₁ ρ₁ δ₂ ρ₂ hIn₁ hIn₂
    have hg₁_ein : IsMarkedEinsteinGerm Λ g₁ := (hRT.2.2.2.2 Λ ι₁ hFin₁ S₁ hS₁).2 g₁ hg₁_rec |>.1
    have hg₂_ein : IsMarkedEinsteinGerm Λ g₂ := (hRT.2.2.2.2 Λ ι₂ hFin₂ S₂ hS₂).2 g₂ hg₂_rec |>.1
    have h12 := (hT_2_4_ray_record_classification Λ).2.2.1 ι₁ ι₂ hFin₁ hFin₂
      S₁ S₂ g₁ g₂ hS₁ hS₂ hg₁_rec hg₂_rec hCompS
    obtain ⟨_, hg1p, hg1m⟩ :=
      dec_germ_records_exact hT_2_4_metric_level hT_3_1_residue_contour_rep_independent Λ g₁ hg₁_ein
    obtain ⟨_, hg2p, hg2m⟩ :=
      dec_germ_records_exact hT_2_4_metric_level hT_3_1_residue_contour_rep_independent Λ g₂ hg₂_ein
    have hEq : OriginalInputEquiv (germInput Λ g₁ δ₁ ρ₁) (germInput Λ g₂ δ₂ ρ₂) :=
      (hT_7_3_ordinary_registration.1 _ _ hIn₁ hIn₂).mpr
        ⟨hg1p.trans (h12.1.trans hg2p.symm), hg1m.trans (h12.2.trans hg2m.symm)⟩
    exact hT_7_3_ordinary_registration.2.2.1 Λ _ _ hIn₁ hIn₂ hEq

end ProjectiveTwistorEinsteinGerms.Cards
