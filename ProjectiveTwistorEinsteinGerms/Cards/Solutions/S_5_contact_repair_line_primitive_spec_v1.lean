module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_line_primitive_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_delta_delta
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_cocycle_edges
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_delta0_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_factor1_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_factor2_spec
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_5_contact_repair_line_primitive_spec_v1.contactRepairLinePrimitive_spec.dom_mono {r R : ℝ} {c1 c2 : Prop} (hr : 0 < r)
    (hrR : r ≤ R) : p1p1Domain r c1 c2 ⊆ p1p1Domain R c1 c2 := by
  intro p hp
  have hp' : (‖p.1‖ < r ∧ (c1 → r⁻¹ < ‖p.1‖)) ∧ (‖p.2‖ < r ∧ (c2 → r⁻¹ < ‖p.2‖)) := hp
  have hinv : R⁻¹ ≤ r⁻¹ := inv_anti₀ hr hrR
  show (‖p.1‖ < R ∧ (c1 → R⁻¹ < ‖p.1‖)) ∧ (‖p.2‖ < R ∧ (c2 → R⁻¹ < ‖p.2‖))
  exact ⟨⟨lt_of_lt_of_le hp'.1.1 hrR, fun h => lt_of_le_of_lt hinv (hp'.1.2 h)⟩,
    ⟨lt_of_lt_of_le hp'.2.1 hrR, fun h => lt_of_le_of_lt hinv (hp'.2.2 h)⟩⟩

theorem S_5_contact_repair_line_primitive_spec_v1.contactRepairLinePrimitive_spec.delta0_add (a b : ℤ) (f g : P1P1Chart → ℂ × ℂ → ℂ)
    (σ τ : P1P1Chart) (p : ℂ × ℂ) :
    p1p1CechDelta0 a b (fun ρ q => f ρ q + g ρ q) σ τ p =
      p1p1CechDelta0 a b f σ τ p + p1p1CechDelta0 a b g σ τ p := by
  simp only [p1p1CechDelta0, p1p1Read]
  ring

theorem S_5_contact_repair_line_primitive_spec_v1.contactRepairLinePrimitive_spec.delta1_sub (a b : ℤ)
    (c d : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) (σ τ υ : P1P1Chart) (p : ℂ × ℂ) :
    p1p1CechDelta1 a b (fun σ τ q => c σ τ q - d σ τ q) σ τ υ p =
      p1p1CechDelta1 a b c σ τ υ p - p1p1CechDelta1 a b d σ τ υ p := by
  simp only [p1p1CechDelta1, p1p1Read]
  ring

theorem S_5_contact_repair_line_primitive_spec_v1.contactRepairLinePrimitive_spec.sub_cocycle (hdd : T_p1p1_cech_delta_delta)
    {a b : ℤ} {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {c : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ} (hc : IsP1P1Cocycle1 a b R c)
    (f : P1P1Chart → ℂ × ℂ → ℂ) :
    IsP1P1Cocycle1 a b r (fun σ τ q => c σ τ q - p1p1CechDelta0 a b f σ τ q) := by
  unfold T_p1p1_cech_delta_delta at hdd
  intro σ τ υ p hp
  have hpR : p ∈ p1p1Overlap3 R σ τ υ := contactRepairLinePrimitive_spec.dom_mono hr hrR hp
  have e1 : p1p1CechDelta1 a b c σ τ υ p = 0 := hc σ τ υ p hpR
  have e2 : p1p1CechDelta1 a b (p1p1CechDelta0 a b f) σ τ υ p = 0 := hdd a b r f σ τ υ p hp
  rw [contactRepairLinePrimitive_spec.delta1_sub, e1, e2, sub_zero]

theorem S_5_contact_repair_line_primitive_spec_v1.main
    (hdd : T_p1p1_cech_delta_delta)
    (hce : T_p1p1_cech_cocycle_edges)
    (hd0 : T_p1p1_cech_delta0_family)
    (contactRepairFactor1_spec : T_5_contact_repair_factor1_spec)
    (contactRepairFactor2_spec : T_5_contact_repair_factor2_spec)      :
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Set E) (a b : ℤ) (R R' : ℝ) (c : P1P1Chart → P1P1Chart → E → ℂ × ℂ → ℂ),
    IsOpen P → -1 ≤ a → -1 ≤ b → 1 < R' → R' < R →
    IsP1P1Family1 P R c → (∀ t ∈ P, IsP1P1Cocycle1 a b R (fun σ τ => c σ τ t)) →
      let f := contactRepairLinePrimitive a b R R' c
      IsP1P1Family0 P R' f ∧
        ∀ t ∈ P, ∀ σ τ : P1P1Chart, ∀ p ∈ p1p1Overlap R' σ τ,
          c σ τ t p = p1p1CechDelta0 a b (fun ρ => f ρ t) σ τ p := by
  unfold T_5_contact_repair_factor1_spec at contactRepairFactor1_spec
  unfold T_5_contact_repair_factor2_spec at contactRepairFactor2_spec
  unfold T_p1p1_cech_cocycle_edges at hce
  unfold T_p1p1_cech_delta0_family at hd0
  intro E _ _ _ P a b R R' c hP ha hb hR' hR'R hc hcoc
  let r1 := (R' + R)/2
  let r2 := (R' + r1)/2
  have hr1a : R' < r1 := by dsimp [r1]; linarith
  have hr1b : r1 < R := by dsimp [r1]; linarith
  have hr2a : R' < r2 := by dsimp [r2]; linarith
  have hr2b : r2 < r1 := by dsimp [r2]; linarith
  have hr1 : 1 < r1 := by linarith
  have hr2 : 1 < r2 := by linarith
  have hR'0 : 0 < R' := by linarith
  have hr10 : 0 < r1 := by linarith
  have hr20 : 0 < r2 := by linarith
  -- first factor
  let f1 := contactRepairFactor1 a r1 c
  obtain ⟨hF1, he1⟩ := contactRepairFactor1_spec E P a b R r1 c hP ha hr1 hr1b hc
  have hc1 : IsP1P1Family1 P r1
      (fun σ τ t q => c σ τ t q - p1p1CechDelta0 a b (fun ρ => f1 ρ t) σ τ q) := by
    intro σ τ
    have hsub : P ×ˢ p1p1Overlap r1 σ τ ⊆ P ×ˢ p1p1Overlap R σ τ :=
      Set.prod_mono subset_rfl
        (contactRepairLinePrimitive_spec.dom_mono hr10 (le_of_lt hr1b))
    exact ((hc σ τ).mono hsub).fun_sub (hd0 E P a b r1 f1 hF1 σ τ)
  have hcoc1 : ∀ t ∈ P, IsP1P1Cocycle1 a b r1
      (fun σ τ q => c σ τ t q - p1p1CechDelta0 a b (fun ρ => f1 ρ t) σ τ q) :=
    fun t ht => contactRepairLinePrimitive_spec.sub_cocycle hdd hr10 (le_of_lt hr1b)
      (hcoc t ht) (fun ρ => f1 ρ t)
  have hz1 : ∀ t ∈ P, ∀ p ∈ p1p1Overlap r1 (false, false) (true, false),
      c (false, false) (true, false) t p -
        p1p1CechDelta0 a b (fun ρ => f1 ρ t) (false, false) (true, false) p = 0 :=
    fun t ht p hp => sub_eq_zero.mpr ((he1 t ht).1 p hp)
  have hz2 : ∀ t ∈ P, ∀ p ∈ p1p1Overlap r1 (false, true) (true, true),
      c (false, true) (true, true) t p -
        p1p1CechDelta0 a b (fun ρ => f1 ρ t) (false, true) (true, true) p = 0 :=
    fun t ht p hp => sub_eq_zero.mpr ((he1 t ht).2 p hp)
  -- second factor
  let f2 := contactRepairFactor2 b r2 (fun σ τ t q => c σ τ t q - p1p1CechDelta0 a b (fun ρ => f1 ρ t) σ τ q)
  obtain ⟨hF2, he2⟩ := contactRepairFactor2_spec E P a b r1 r2
    (fun σ τ t q => c σ τ t q - p1p1CechDelta0 a b (fun ρ => f1 ρ t) σ τ q)
    hP hb hr2 hr2b hc1 hcoc1 hz1 hz2
  -- the remainder vanishes
  have hzero : ∀ t ∈ P, ∀ σ τ : P1P1Chart, ∀ p ∈ p1p1Overlap r2 σ τ,
      (c σ τ t p - p1p1CechDelta0 a b (fun ρ => f1 ρ t) σ τ p) -
        p1p1CechDelta0 a b (fun ρ => f2 ρ t) σ τ p = 0 := by
    intro t ht
    obtain ⟨g1, g2, g3, g4⟩ := he2 t ht
    exact hce a b r2 _
      (contactRepairLinePrimitive_spec.sub_cocycle hdd hr20 (le_of_lt hr2b) (hcoc1 t ht)
        (fun ρ => f2 ρ t))
      (fun p hp => sub_eq_zero.mpr (g1 p hp)) (fun p hp => sub_eq_zero.mpr (g2 p hp))
      (fun p hp => sub_eq_zero.mpr (g3 p hp)) (fun p hp => sub_eq_zero.mpr (g4 p hp))
  refine ⟨?_, ?_⟩
  · intro σ
    have hs1 : P ×ˢ p1p1ChartDomain R' ⊆ P ×ˢ p1p1ChartDomain r1 :=
      Set.prod_mono subset_rfl
        (contactRepairLinePrimitive_spec.dom_mono hR'0 (le_of_lt (lt_trans hr2a hr2b)))
    have hs2 : P ×ˢ p1p1ChartDomain R' ⊆ P ×ˢ p1p1ChartDomain r2 :=
      Set.prod_mono subset_rfl (contactRepairLinePrimitive_spec.dom_mono hR'0 (le_of_lt hr2a))
    exact ((hF1 σ).mono hs1).fun_add ((hF2 σ).mono hs2)
  · intro t ht σ τ p hp
    have hp2 : p ∈ p1p1Overlap r2 σ τ :=
      contactRepairLinePrimitive_spec.dom_mono hR'0 (le_of_lt hr2a) hp
    have h0 := hzero t ht σ τ p hp2
    show c σ τ t p = p1p1CechDelta0 a b (fun ρ q => f1 ρ t q + f2 ρ t q) σ τ p
    rw [contactRepairLinePrimitive_spec.delta0_add a b (fun ρ => f1 ρ t) (fun ρ => f2 ρ t)]
    linear_combination h0

theorem S_5_contact_repair_line_primitive_spec_v1 (h1 : T_p1p1_cech_delta_delta) (h2 : T_p1p1_cech_cocycle_edges) (h3 : T_p1p1_cech_delta0_family) (h4 : T_5_contact_repair_factor1_spec) (h5 : T_5_contact_repair_factor2_spec) : T_5_contact_repair_line_primitive_spec :=
  @S_5_contact_repair_line_primitive_spec_v1.main h1 h2 h3 h4 h5

end ProjectiveTwistorEinsteinGerms.Cards
