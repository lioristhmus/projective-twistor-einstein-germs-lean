module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_affine_coeff_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_negative
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A good chart at every point of the sky `Q_x` (from the joint holomorphy of the sky family). -/
theorem S_4_3_affine_coeff_unique_v1.good {ι : Type} (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (W : Set MPt) (x : MPt) (hxW : x ∈ W)
    (hWhol : ∀ a b, IsAtlasHolOn O φ (W ×ˢ Set.univ) (fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2))
    (a b : Bool) (z : ℂ × ℂ) : ∃ j, ∀ᶠ z' in nhds z, AtlasInChart O (Q x a b z') j := by
  obtain ⟨j, hj1, -⟩ := hWhol a b (x, z) ⟨hxW, Set.mem_univ _⟩
  have ht : Filter.Tendsto (fun z' : ℂ × ℂ => (x, z')) (nhds z) (nhds (x, z)) :=
    (continuous_const.prodMk continuous_id).tendsto z
  exact ⟨j, ht.eventually hj1⟩

/-- A point lies in its own chart once it lies in some chart. -/
theorem S_4_3_affine_coeff_unique_v1.own {ι : Type} (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hatlas : IsHoloAtlas 5 U O φ) (p : ι × (Fin 5 → ℂ)) (j : ι) (hp : AtlasInChart O p j) :
    AtlasInChart O p p.1 := by
  have hU : p.2 ∈ U p.1 := (hatlas.2.1 p.1 j).2 hp
  show p.2 ∈ O p.1 p.1
  rw [(hatlas.2.2.1 p.1).1]
  exact hU

/-- The difference `σ = Σ (ζ - ζ')_k E_k` is a multiple `f τ` of the nowhere vanishing
`(1,1)`-twisted section `τ` of the translation line; `f` is chart independent, locally
`σ_r / τ_r`, and of type `(-1,-1)`, hence `0` (`T_p1p1_section_negative`); independence of the
frame at one point gives `ζ = ζ'`. -/
theorem S_4_3_affine_coeff_unique_v1 (hglue : T_4_3_sky_glue)
    (hneg : T_p1p1_section_negative) : T_4_3_affine_coeff_unique := by
  intro Λ ι U O φ α c Q G H I Y T hD
  have hinc : IsSkyIncidence U O φ α c Q := hD.1
  have hatlas : IsHoloAtlas 5 U O φ := hinc.1
  obtain ⟨W, hW, hWhol⟩ := hinc.2.2.1
  filter_upwards [hW, hD.2.2.2.2.2.2.2.2, hinc.2.2.2] with x hxW htx hsky
  intro E hE hli ζ ζ' hζ hζ'
  obtain ⟨τ, hτsec, hτnz, hτT⟩ := htx
  have hch := S_4_3_affine_coeff_unique_v1.good O φ Q W x hxW hWhol
  -- the difference section
  set σv : Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ) :=
    fun a b z i => ∑ k, (ζ k - ζ' k) • E k a b z i with hσv
  have hσT : ∀ a b z i, AtlasInChart O (Q x a b z) i →
      ∃ r : ℂ, σv a b z i = r • T i (atlasCoord φ (Q x a b z) i) := by
    intro a b z i hi
    obtain ⟨t, ht⟩ := hζ a b z i hi
    obtain ⟨t', ht'⟩ := hζ' a b z i hi
    refine ⟨t - t', ?_⟩
    have e : σv a b z i = ∑ k, ζ k • E k a b z i - ∑ k, ζ' k • E k a b z i := by
      simp only [hσv, sub_smul, Finset.sum_sub_distrib]
    rw [e, ht, ht', sub_smul]
    abel
  have hexf : ∀ a b z i, AtlasInChart O (Q x a b z) i → ∃ f : ℂ, σv a b z i = f • τ a b z i := by
    intro a b z i hi
    obtain ⟨r, hr⟩ := hσT a b z i hi
    obtain ⟨u, hu⟩ := hτT a b z i hi
    have hu0 : u ≠ 0 := by
      intro h0
      apply hτnz a b z i hi
      rw [hu, h0, zero_smul]
    refine ⟨r / u, ?_⟩
    rw [hr, hu, smul_smul, div_mul_cancel₀ r hu0]
  have huniq : ∀ a b z i, AtlasInChart O (Q x a b z) i → ∀ f g : ℂ,
      f • τ a b z i = g • τ a b z i → f = g := fun a b z i hi f g h =>
    smul_left_injective ℂ (hτnz a b z i hi) h
  set q : Bool → Bool → ℂ × ℂ → ι → ℂ :=
    fun a b z i => Classical.epsilon (fun f : ℂ => σv a b z i = f • τ a b z i)
  have hq : ∀ a b z i, AtlasInChart O (Q x a b z) i → σv a b z i = q a b z i • τ a b z i :=
    fun a b z i hi => Classical.epsilon_spec (hexf a b z i hi)
  -- chart independence
  have hσG : ∀ a b z i j, AtlasInChart O (Q x a b z) i → AtlasInChart O (Q x a b z) j →
      σv a b z j = (G i j (atlasCoord φ (Q x a b z) i)).mulVec (σv a b z i) := by
    intro a b z i j hi hj
    simp only [hσv, Matrix.mulVec_sum, Matrix.mulVec_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [(hE k).2.1 a b z i j hi hj]
  have hind : ∀ a b z i j, AtlasInChart O (Q x a b z) i → AtlasInChart O (Q x a b z) j →
      q a b z i = q a b z j := by
    intro a b z i j hi hj
    apply huniq a b z j hj
    rw [← hq a b z j hj, hσG a b z i j hi hj, hq a b z i hi, Matrix.mulVec_smul,
      ← hτsec.2.1 a b z i j hi hj]
  -- differentiability in a good chart
  have hdiff : ∀ a b z, ∃ j, (∀ᶠ z' in nhds z, AtlasInChart O (Q x a b z') j) ∧
      DifferentiableAt ℂ (fun z' => q a b z' j) z := by
    intro a b z
    obtain ⟨j, hj⟩ := hch a b z
    refine ⟨j, hj, ?_⟩
    have hjz : AtlasInChart O (Q x a b z) j := hj.self_of_nhds
    have hτd : DifferentiableAt ℂ (fun z' => τ a b z' j) z :=
      (hτsec.1 a b j).differentiableAt hj
    have hσd : DifferentiableAt ℂ (fun z' => σv a b z' j) z := by
      simp only [hσv]
      exact DifferentiableAt.fun_sum fun k _ =>
        ((hE k).1 a b j).differentiableAt hj
          |>.fun_const_smul _
    obtain ⟨r0, hr0⟩ : ∃ r0, τ a b z j r0 ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      exact hτnz a b z j hjz (funext hall)
    have hτr : DifferentiableAt ℂ (fun z' => τ a b z' j r0) z := differentiableAt_pi.1 hτd r0
    have hσr : DifferentiableAt ℂ (fun z' => σv a b z' j r0) z := differentiableAt_pi.1 hσd r0
    have hne : ∀ᶠ z' in nhds z, τ a b z' j r0 ≠ 0 :=
      hτr.continuousAt.eventually_ne hr0
    refine (hσr.fun_mul (hτr.fun_inv hr0)).congr_of_eventuallyEq ?_
    filter_upwards [hj, hne] with z' hz' hne'
    have h := congrFun (hq a b z' j hz') r0
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [h, mul_inv_cancel_right₀ hne']
  obtain ⟨s, hsd, hsq⟩ := hglue ι 5 O (Q x) ℂ q hdiff hind
  -- the twist relations of type (-1, -1)
  have hown : ∀ a b z, AtlasInChart O (Q x a b z) (Q x a b z).1 := fun a b z => by
    obtain ⟨j, hj⟩ := hch a b z
    exact S_4_3_affine_coeff_unique_v1.own U O φ hatlas _ j hj.self_of_nhds
  have hrel1 : ∀ (b : Bool) (p : ℂ × ℂ), p.1 ≠ 0 →
      s false b p = p.1 ^ (-1 : ℤ) * s true b (p.1⁻¹, p.2) := by
    intro b p hp
    have hsame := hsky.1 false b p true b (p.1⁻¹, p.2)
      ⟨Or.inr ⟨Bool.false_ne_true, hp, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    set i := (Q x true b (p.1⁻¹, p.2)).1
    have hi1 : AtlasInChart O (Q x false b p) i := hsame.1
    have hi2 : AtlasInChart O (Q x true b (p.1⁻¹, p.2)) i := hown true b (p.1⁻¹, p.2)
    rw [hsq false b p i hi1, hsq true b (p.1⁻¹, p.2) i hi2, zpow_neg_one]
    have hσeq : σv false b p i = σv true b (p.1⁻¹, p.2) i := by
      simp only [hσv]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hE k).2.2.1 b p i hp hi1 hi2, zpow_zero, one_smul]
    have hτeq : τ false b p i = p.1 • τ true b (p.1⁻¹, p.2) i := by
      rw [hτsec.2.2.1 b p i hp hi1 hi2, zpow_one]
    have key : (q false b p i * p.1) • τ true b (p.1⁻¹, p.2) i =
        q true b (p.1⁻¹, p.2) i • τ true b (p.1⁻¹, p.2) i := by
      rw [← hq true b (p.1⁻¹, p.2) i hi2, ← hσeq, hq false b p i hi1, hτeq, smul_smul]
    have h2 := huniq true b (p.1⁻¹, p.2) i hi2 _ _ key
    rw [← h2, ← mul_assoc, mul_comm p.1⁻¹, mul_assoc, inv_mul_cancel₀ hp, mul_one]
  have hrel2 : ∀ (a : Bool) (p : ℂ × ℂ), p.2 ≠ 0 →
      s a false p = p.2 ^ (-1 : ℤ) * s a true (p.1, p.2⁻¹) := by
    intro a p hp
    have hsame := hsky.1 a false p a true (p.1, p.2⁻¹)
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Bool.false_ne_true, hp, rfl⟩⟩
    set i := (Q x a true (p.1, p.2⁻¹)).1
    have hi1 : AtlasInChart O (Q x a false p) i := hsame.1
    have hi2 : AtlasInChart O (Q x a true (p.1, p.2⁻¹)) i := hown a true (p.1, p.2⁻¹)
    rw [hsq a false p i hi1, hsq a true (p.1, p.2⁻¹) i hi2, zpow_neg_one]
    have hσeq : σv a false p i = σv a true (p.1, p.2⁻¹) i := by
      simp only [hσv]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hE k).2.2.2 a p i hp hi1 hi2, zpow_zero, one_smul]
    have hτeq : τ a false p i = p.2 • τ a true (p.1, p.2⁻¹) i := by
      rw [hτsec.2.2.2 a p i hp hi1 hi2, zpow_one]
    have key : (q a false p i * p.2) • τ a true (p.1, p.2⁻¹) i =
        q a true (p.1, p.2⁻¹) i • τ a true (p.1, p.2⁻¹) i := by
      rw [← hq a true (p.1, p.2⁻¹) i hi2, ← hσeq, hq a false p i hi1, hτeq, smul_smul]
    have h2 := huniq a true (p.1, p.2⁻¹) i hi2 _ _ key
    rw [← h2, ← mul_assoc, mul_comm p.2⁻¹, mul_assoc, inv_mul_cancel₀ hp, mul_one]
  have hs0 := hneg (-1) (-1) s (Or.inl (by norm_num)) hsd hrel1 hrel2
  -- conclude at one point of the sky
  obtain ⟨j, hj⟩ := hch false false (0, 0)
  have hjz : AtlasInChart O (Q x false false (0, 0)) j := hj.self_of_nhds
  have hσ0 : ∑ k, (ζ k - ζ' k) • E k false false (0, 0) j = 0 := by
    have h := hq false false (0, 0) j hjz
    rw [← hsq false false (0, 0) j hjz, hs0, zero_smul] at h
    exact h
  funext k
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (hli false false (0, 0) j hjz) _ hσ0 k)

end ProjectiveTwistorEinsteinGerms.Cards
