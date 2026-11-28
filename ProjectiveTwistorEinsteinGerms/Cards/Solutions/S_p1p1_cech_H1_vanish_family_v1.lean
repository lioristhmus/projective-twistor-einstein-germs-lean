module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_split_factor1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_split_factor2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_delta_delta
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_cocycle_edges
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_delta0_family
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_H1_vanish_family
public import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Shrinking the radius shrinks every product domain. -/
theorem S_p1p1_cech_H1_vanish_family_v1.dom_mono {r R : ℝ} {c1 c2 : Prop} (hr : 0 < r)
    (hrR : r ≤ R) : p1p1Domain r c1 c2 ⊆ p1p1Domain R c1 c2 := by
  intro p hp
  have hp' : (‖p.1‖ < r ∧ (c1 → r⁻¹ < ‖p.1‖)) ∧ (‖p.2‖ < r ∧ (c2 → r⁻¹ < ‖p.2‖)) := hp
  have hinv : R⁻¹ ≤ r⁻¹ := inv_anti₀ hr hrR
  show (‖p.1‖ < R ∧ (c1 → R⁻¹ < ‖p.1‖)) ∧ (‖p.2‖ < R ∧ (c2 → R⁻¹ < ‖p.2‖))
  exact ⟨⟨lt_of_lt_of_le hp'.1.1 hrR, fun h => lt_of_le_of_lt hinv (hp'.1.2 h)⟩,
    ⟨lt_of_lt_of_le hp'.2.1 hrR, fun h => lt_of_le_of_lt hinv (hp'.2.2 h)⟩⟩

/-- `δ` is additive on `0`-cochains. -/
theorem S_p1p1_cech_H1_vanish_family_v1.delta0_add (a b : ℤ) (f g : P1P1Chart → ℂ × ℂ → ℂ)
    (σ τ : P1P1Chart) (p : ℂ × ℂ) :
    p1p1CechDelta0 a b (fun ρ q => f ρ q + g ρ q) σ τ p =
      p1p1CechDelta0 a b f σ τ p + p1p1CechDelta0 a b g σ τ p := by
  simp only [p1p1CechDelta0, p1p1Read]
  ring

/-- `δ` is additive on `1`-cochains. -/
theorem S_p1p1_cech_H1_vanish_family_v1.delta1_sub (a b : ℤ)
    (c d : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ) (σ τ υ : P1P1Chart) (p : ℂ × ℂ) :
    p1p1CechDelta1 a b (fun σ τ q => c σ τ q - d σ τ q) σ τ υ p =
      p1p1CechDelta1 a b c σ τ υ p - p1p1CechDelta1 a b d σ τ υ p := by
  simp only [p1p1CechDelta1, p1p1Read]
  ring

/-- Subtracting a coboundary from a cocycle and shrinking the radius gives a cocycle. -/
theorem S_p1p1_cech_H1_vanish_family_v1.sub_cocycle (hdd : T_p1p1_cech_delta_delta)
    {a b : ℤ} {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {c : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ} (hc : IsP1P1Cocycle1 a b R c)
    (f : P1P1Chart → ℂ × ℂ → ℂ) :
    IsP1P1Cocycle1 a b r (fun σ τ q => c σ τ q - p1p1CechDelta0 a b f σ τ q) := by
  unfold T_p1p1_cech_delta_delta at hdd
  intro σ τ υ p hp
  have hpR : p ∈ p1p1Overlap3 R σ τ υ := S_p1p1_cech_H1_vanish_family_v1.dom_mono hr hrR hp
  have e1 : p1p1CechDelta1 a b c σ τ υ p = 0 := hc σ τ υ p hpR
  have e2 : p1p1CechDelta1 a b (p1p1CechDelta0 a b f) σ τ υ p = 0 := hdd a b r f σ τ υ p hp
  rw [S_p1p1_cech_H1_vanish_family_v1.delta1_sub, e1, e2, sub_zero]

theorem S_p1p1_cech_H1_vanish_family_v1 (hf1 : T_p1p1_cech_split_factor1)
    (hf2 : T_p1p1_cech_split_factor2) (hdd : T_p1p1_cech_delta_delta)
    (hce : T_p1p1_cech_cocycle_edges) (hd0 : T_p1p1_cech_delta0_family) :
    T_p1p1_cech_H1_vanish_family := by
  unfold T_p1p1_cech_split_factor1 at hf1
  unfold T_p1p1_cech_split_factor2 at hf2
  unfold T_p1p1_cech_cocycle_edges at hce
  unfold T_p1p1_cech_delta0_family at hd0
  unfold T_p1p1_cech_H1_vanish_family
  intro E _ _ _ P a b R R' c hP ha hb hR' hR'R hc hcoc
  obtain ⟨r1, hr1a, hr1b⟩ : ∃ r1 : ℝ, R' < r1 ∧ r1 < R := ⟨(R' + R) / 2, by linarith, by linarith⟩
  obtain ⟨r2, hr2a, hr2b⟩ : ∃ r2 : ℝ, R' < r2 ∧ r2 < r1 :=
    ⟨(R' + r1) / 2, by linarith, by linarith⟩
  have hr1 : 1 < r1 := by linarith
  have hr2 : 1 < r2 := by linarith
  have hR'0 : 0 < R' := by linarith
  have hr10 : 0 < r1 := by linarith
  have hr20 : 0 < r2 := by linarith
  -- first factor
  obtain ⟨f1, hF1, he1⟩ := hf1 E P a b R r1 c hP ha hr1 hr1b hc
  have hc1 : IsP1P1Family1 P r1
      (fun σ τ t q => c σ τ t q - p1p1CechDelta0 a b (fun ρ => f1 ρ t) σ τ q) := by
    intro σ τ
    have hsub : P ×ˢ p1p1Overlap r1 σ τ ⊆ P ×ˢ p1p1Overlap R σ τ :=
      Set.prod_mono subset_rfl
        (S_p1p1_cech_H1_vanish_family_v1.dom_mono hr10 (le_of_lt hr1b))
    exact ((hc σ τ).mono hsub).fun_sub (hd0 E P a b r1 f1 hF1 σ τ)
  have hcoc1 : ∀ t ∈ P, IsP1P1Cocycle1 a b r1
      (fun σ τ q => c σ τ t q - p1p1CechDelta0 a b (fun ρ => f1 ρ t) σ τ q) :=
    fun t ht => S_p1p1_cech_H1_vanish_family_v1.sub_cocycle hdd hr10 (le_of_lt hr1b)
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
  obtain ⟨f2, hF2, he2⟩ := hf2 E P a b r1 r2
    (fun σ τ t q => c σ τ t q - p1p1CechDelta0 a b (fun ρ => f1 ρ t) σ τ q)
    hP hb hr2 hr2b hc1 hcoc1 hz1 hz2
  -- the remainder vanishes
  have hzero : ∀ t ∈ P, ∀ σ τ : P1P1Chart, ∀ p ∈ p1p1Overlap r2 σ τ,
      (c σ τ t p - p1p1CechDelta0 a b (fun ρ => f1 ρ t) σ τ p) -
        p1p1CechDelta0 a b (fun ρ => f2 ρ t) σ τ p = 0 := by
    intro t ht
    obtain ⟨g1, g2, g3, g4⟩ := he2 t ht
    exact hce a b r2 _
      (S_p1p1_cech_H1_vanish_family_v1.sub_cocycle hdd hr20 (le_of_lt hr2b) (hcoc1 t ht)
        (fun ρ => f2 ρ t))
      (fun p hp => sub_eq_zero.mpr (g1 p hp)) (fun p hp => sub_eq_zero.mpr (g2 p hp))
      (fun p hp => sub_eq_zero.mpr (g3 p hp)) (fun p hp => sub_eq_zero.mpr (g4 p hp))
  refine ⟨fun σ t p => f1 σ t p + f2 σ t p, ?_, ?_⟩
  · intro σ
    have hs1 : P ×ˢ p1p1ChartDomain R' ⊆ P ×ˢ p1p1ChartDomain r1 :=
      Set.prod_mono subset_rfl
        (S_p1p1_cech_H1_vanish_family_v1.dom_mono hR'0 (le_of_lt (lt_trans hr2a hr2b)))
    have hs2 : P ×ˢ p1p1ChartDomain R' ⊆ P ×ˢ p1p1ChartDomain r2 :=
      Set.prod_mono subset_rfl (S_p1p1_cech_H1_vanish_family_v1.dom_mono hR'0 (le_of_lt hr2a))
    exact ((hF1 σ).mono hs1).fun_add ((hF2 σ).mono hs2)
  · intro t ht σ τ p hp
    have hp2 : p ∈ p1p1Overlap r2 σ τ :=
      S_p1p1_cech_H1_vanish_family_v1.dom_mono hR'0 (le_of_lt hr2a) hp
    have h0 := hzero t ht σ τ p hp2
    show c σ τ t p = p1p1CechDelta0 a b (fun ρ q => f1 ρ t q + f2 ρ t q) σ τ p
    rw [S_p1p1_cech_H1_vanish_family_v1.delta0_add a b (fun ρ => f1 ρ t) (fun ρ => f2 ρ t)]
    linear_combination h0

end ProjectiveTwistorEinsteinGerms.Cards
