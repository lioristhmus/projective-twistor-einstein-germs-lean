module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_contact_repair_factor2_spec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_laurent_split_identity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_laurent_split_holo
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

theorem S_5_contact_repair_factor2_spec_v1.contactRepairFactor2_spec.pow_id {b : ℤ} (hb : -1 ≤ b) {z : ℂ} (hz : z ≠ 0) :
    z ^ b * z⁻¹ ^ (b + 1).toNat = z⁻¹ := by
  have hn : (((b + 1).toNat : ℕ) : ℤ) = b + 1 := Int.toNat_of_nonneg (by omega)
  rw [← zpow_natCast, hn, inv_zpow', ← zpow_add₀ hz, show b + -(b + 1) = -1 by ring,
    zpow_neg_one]

theorem S_5_contact_repair_factor2_spec_v1.contactRepairFactor2_spec.north_nat (r : ℝ) (hr : 0 < r) (F G : ℂ → ℂ) (k ζ : ℂ)
    (h : ∀ w : ℂ, ‖w‖ = r → F w = k * G w) :
    p1LaurentNorth r F ζ = k * p1LaurentNorth r G ζ := by
  have hI : circleIntegral (fun w : ℂ => (w - ζ)⁻¹ * F w) 0 r =
      circleIntegral (fun w : ℂ => k * ((w - ζ)⁻¹ * G w)) 0 r := by
    apply circleIntegral.integral_congr (le_of_lt hr)
    intro w hw
    have hw' : ‖w‖ = r := by simpa using hw
    show (w - ζ)⁻¹ * F w = k * ((w - ζ)⁻¹ * G w)
    rw [h w hw']
    ring
  unfold p1LaurentNorth
  rw [hI, circleIntegral.integral_const_mul]
  ring

theorem S_5_contact_repair_factor2_spec_v1.contactRepairFactor2_spec.south_nat (r : ℝ) (hr : 0 < r) (F G : ℂ → ℂ) (k ξ : ℂ)
    (h : ∀ w : ℂ, ‖w‖ = r⁻¹ → F w = k * G w) :
    p1LaurentSouth r F ξ = k * p1LaurentSouth r G ξ := by
  have hI : circleIntegral (fun w : ℂ => (1 - w * ξ)⁻¹ * F w) 0 r⁻¹ =
      circleIntegral (fun w : ℂ => k * ((1 - w * ξ)⁻¹ * G w)) 0 r⁻¹ := by
    apply circleIntegral.integral_congr (le_of_lt (inv_pos.mpr hr))
    intro w hw
    have hw' : ‖w‖ = r⁻¹ := by simpa using hw
    show (1 - w * ξ)⁻¹ * F w = k * ((1 - w * ξ)⁻¹ * G w)
    rw [h w hw']
    ring
  unfold p1LaurentSouth
  rw [hI, circleIntegral.integral_const_mul]
  ring

theorem S_5_contact_repair_factor2_spec_v1.contactRepairFactor2_spec.edge_holo {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (P : Set E) (R : ℝ) (c : P1P1Chart → P1P1Chart → E → ℂ × ℂ → ℂ)
    (hc : IsP1P1Family1 P R c) (s : Bool) :
    DifferentiableOn ℂ (fun q : (E × ℂ) × ℂ => c (s, false) (s, true) q.1.1 (q.1.2, q.2))
      ((P ×ˢ Metric.ball (0 : ℂ) R) ×ˢ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}) := by
  have hm : Set.MapsTo (fun q : (E × ℂ) × ℂ => (q.1.1, (q.1.2, q.2)))
      ((P ×ˢ Metric.ball (0 : ℂ) R) ×ˢ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R})
      (P ×ˢ p1p1Overlap R (s, false) (s, true)) := by
    intro q hq
    have hw : R⁻¹ < ‖q.2‖ ∧ ‖q.2‖ < R := hq.2
    have hx : ‖q.1.2‖ < R := by simpa using hq.1.2
    refine ⟨hq.1.1, ?_⟩
    show (‖q.1.2‖ < R ∧ (s ≠ s → R⁻¹ < ‖q.1.2‖)) ∧ (‖q.2‖ < R ∧ (false ≠ true → R⁻¹ < ‖q.2‖))
    exact ⟨⟨hx, fun h => absurd rfl h⟩, ⟨hw.2, fun _ => hw.1⟩⟩
  have hd : DifferentiableOn ℂ (fun q : (E × ℂ) × ℂ => (q.1.1, (q.1.2, q.2)))
      ((P ×ˢ Metric.ball (0 : ℂ) R) ×ˢ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}) := by
    fun_prop
  exact (hc (s, false) (s, true)).comp hd hm

theorem S_5_contact_repair_factor2_spec_v1.main
    (hid : T_p1p1_cech_laurent_split_identity)
    (hho : T_p1p1_cech_laurent_split_holo)     :
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Set E) (a b : ℤ) (R r : ℝ) (c : P1P1Chart → P1P1Chart → E → ℂ × ℂ → ℂ),
    IsOpen P → -1 ≤ b → 1 < r → r < R → IsP1P1Family1 P R c →
    (∀ t ∈ P, IsP1P1Cocycle1 a b R (fun σ τ => c σ τ t)) →
    (∀ t ∈ P, ∀ p ∈ p1p1Overlap R (false, false) (true, false),
      c (false, false) (true, false) t p = 0) →
    (∀ t ∈ P, ∀ p ∈ p1p1Overlap R (false, true) (true, true),
      c (false, true) (true, true) t p = 0) →
      let f := contactRepairFactor2 b r c
      IsP1P1Family0 P r f ∧
        ∀ t ∈ P,
          (∀ p ∈ p1p1Overlap r (false, false) (true, false),
            c (false, false) (true, false) t p =
              p1p1CechDelta0 a b (fun ρ => f ρ t) (false, false) (true, false) p) ∧
          (∀ p ∈ p1p1Overlap r (false, false) (false, true),
            c (false, false) (false, true) t p =
              p1p1CechDelta0 a b (fun ρ => f ρ t) (false, false) (false, true) p) ∧
          (∀ p ∈ p1p1Overlap r (false, true) (true, true),
            c (false, true) (true, true) t p =
              p1p1CechDelta0 a b (fun ρ => f ρ t) (false, true) (true, true) p) ∧
          (∀ p ∈ p1p1Overlap r (true, false) (true, true),
            c (true, false) (true, true) t p =
              p1p1CechDelta0 a b (fun ρ => f ρ t) (true, false) (true, true) p) := by
  unfold T_p1p1_cech_laurent_split_identity at hid
  unfold T_p1p1_cech_laurent_split_holo at hho
  intro E _ _ _ P a b R r c hP hb hr hrR hc hcoc h0a h0b
  dsimp only
  have hr0 : 0 < r := lt_trans one_pos hr
  have hR0 : 0 < R := lt_trans hr0 hrR
  have hRr : R⁻¹ < r⁻¹ := (inv_lt_inv₀ hR0 hr0).mpr hrR
  have hr1 : r⁻¹ < r := lt_trans (inv_lt_one_of_one_lt₀ hr) hr
  have hP' : IsOpen (P ×ˢ Metric.ball (0 : ℂ) R) := hP.prod Metric.isOpen_ball
  have hspl := fun s : Bool => hho (E × ℂ) (P ×ˢ Metric.ball (0 : ℂ) R)
    (fun q w => c (s, false) (s, true) q.1 (q.2, w)) r R hP' hr hrR
    (contactRepairFactor2_spec.edge_holo P R c hc s)
  -- the cocycle relation `c (N,N) (N,S) (x, w) = x^a c (S,N) (S,S) (x⁻¹, w)`
  have rel : ∀ t ∈ P, ∀ x w : ℂ, R⁻¹ < ‖x‖ → ‖x‖ < R → R⁻¹ < ‖w‖ → ‖w‖ < R →
      c (false, false) (false, true) t (x, w) =
        x ^ a * c (true, false) (true, true) t (x⁻¹, w) := by
    intro t ht x w hx1 hx2 hw1 hw2
    have hwpos : 0 < ‖w‖ := lt_trans (inv_pos.mpr hR0) hw1
    have m1 : (x, w) ∈ p1p1Overlap3 R (false, false) (true, false) (true, true) := by
      show (‖x‖ < R ∧ ((false ≠ true ∨ false ≠ true) → R⁻¹ < ‖x‖)) ∧
        (‖w‖ < R ∧ ((false ≠ false ∨ false ≠ true) → R⁻¹ < ‖w‖))
      exact ⟨⟨hx2, fun _ => hx1⟩, ⟨hw2, fun _ => hw1⟩⟩
    have m2 : (x, w) ∈ p1p1Overlap3 R (false, false) (false, true) (true, true) := by
      show (‖x‖ < R ∧ ((false ≠ false ∨ false ≠ true) → R⁻¹ < ‖x‖)) ∧
        (‖w‖ < R ∧ ((false ≠ true ∨ false ≠ true) → R⁻¹ < ‖w‖))
      exact ⟨⟨hx2, fun _ => hx1⟩, ⟨hw2, fun _ => hw1⟩⟩
    have m3 : (x, w) ∈ p1p1Overlap R (false, false) (true, false) := by
      show (‖x‖ < R ∧ (false ≠ true → R⁻¹ < ‖x‖)) ∧ (‖w‖ < R ∧ (false ≠ false → R⁻¹ < ‖w‖))
      exact ⟨⟨hx2, fun _ => hx1⟩, ⟨hw2, fun _ => hw1⟩⟩
    have m4 : (x, w⁻¹) ∈ p1p1Overlap R (false, true) (true, true) := by
      show (‖x‖ < R ∧ (false ≠ true → R⁻¹ < ‖x‖)) ∧
        (‖w⁻¹‖ < R ∧ (true ≠ true → R⁻¹ < ‖w⁻¹‖))
      refine ⟨⟨hx2, fun _ => hx1⟩, ⟨?_, fun h => absurd rfl h⟩⟩
      rw [norm_inv]
      exact (inv_lt_comm₀ hwpos hR0).mpr hw1
    have c1 : p1p1Read a b (false, false) (true, false) (c (true, false) (true, true) t) (x, w) -
        c (false, false) (true, true) t (x, w) + c (false, false) (true, false) t (x, w) = 0 :=
      hcoc t ht (false, false) (true, false) (true, true) (x, w) m1
    have c2 : p1p1Read a b (false, false) (false, true) (c (false, true) (true, true) t) (x, w) -
        c (false, false) (true, true) t (x, w) + c (false, false) (false, true) t (x, w) = 0 :=
      hcoc t ht (false, false) (false, true) (true, true) (x, w) m2
    have z1 : c (false, false) (true, false) t (x, w) = 0 := h0a t ht (x, w) m3
    have z2 : c (false, true) (true, true) t (x, w⁻¹) = 0 := h0b t ht (x, w⁻¹) m4
    have r1 : p1p1Read a b (false, false) (true, false) (c (true, false) (true, true) t) (x, w) =
        x ^ a * c (true, false) (true, true) t (x⁻¹, w) := by
      show (x ^ a * 1) * c (true, false) (true, true) t (x⁻¹, w) = _
      ring
    have r2 : p1p1Read a b (false, false) (false, true) (c (false, true) (true, true) t) (x, w) =
        0 := by
      show (1 * w ^ b) * c (false, true) (true, true) t (x, w⁻¹) = 0
      rw [z2, mul_zero]
    rw [r1, z1] at c1
    rw [r2] at c2
    linear_combination c2 - c1
  -- the second-factor edges `(s, N) → (s, S)`
  have key : ∀ s : Bool, ∀ t ∈ P, ∀ p ∈ p1p1Overlap r (s, false) (s, true),
      c (s, false) (s, true) t p =
        p1p1CechDelta0 a b (fun ρ => (fun (σ : P1P1Chart) (t : E) (p : ℂ × ℂ) =>
          if σ.2 then p.2 ^ (b + 1).toNat *
              p1LaurentSouth r (fun w => c (σ.1, false) (σ.1, true) t (p.1, w)) p.2
          else p1LaurentNorth r (fun w => c (σ.1, false) (σ.1, true) t (p.1, w)) p.2) ρ t)
          (s, false) (s, true) p := by
    intro s t ht p hp
    have hp' : (‖p.1‖ < r ∧ (s ≠ s → r⁻¹ < ‖p.1‖)) ∧
        (‖p.2‖ < r ∧ (false ≠ true → r⁻¹ < ‖p.2‖)) := hp
    have h1 : r⁻¹ < ‖p.2‖ := hp'.2.2 (by decide)
    have hz : p.2 ≠ 0 := by
      intro h
      rw [h, norm_zero] at h1
      linarith [inv_pos.mpr hr0]
    have hslice : DifferentiableOn ℂ (fun w => c (s, false) (s, true) t (p.1, w))
        {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R} := by
      have hm : Set.MapsTo (fun w : ℂ => ((t, p.1), w)) {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}
          ((P ×ˢ Metric.ball (0 : ℂ) R) ×ˢ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}) := by
        intro w hw
        refine ⟨⟨ht, ?_⟩, hw⟩
        rw [mem_ball_zero_iff]
        exact lt_trans hp'.1.1 hrR
      exact (contactRepairFactor2_spec.edge_holo P R c hc s).comp
        ((differentiableOn_const (t, p.1)).prodMk differentiableOn_id) hm
    have hidp := hid (fun w => c (s, false) (s, true) t (p.1, w)) r R hr hrR hslice p.2 h1
      hp'.2.1
    have e1 : p1FactorMult a s s p.1 = 1 := by simp [p1FactorMult]
    have e2 : p1FactorCoord s s p.1 = p.1 := by simp [p1FactorCoord]
    show c (s, false) (s, true) t p =
      (p1FactorMult a s s p.1 * p1FactorMult b false true p.2) *
        (p1FactorCoord false true p.2 ^ (b + 1).toNat *
          p1LaurentSouth r (fun w => c (s, false) (s, true) t (p1FactorCoord s s p.1, w))
            (p1FactorCoord false true p.2)) -
      p1LaurentNorth r (fun w => c (s, false) (s, true) t (p.1, w)) p.2
    rw [e1, e2]
    show c (s, false) (s, true) t p =
      (1 * p.2 ^ b) * (p.2⁻¹ ^ (b + 1).toNat *
          p1LaurentSouth r (fun w => c (s, false) (s, true) t (p.1, w)) p.2⁻¹) -
      p1LaurentNorth r (fun w => c (s, false) (s, true) t (p.1, w)) p.2
    rw [one_mul, ← mul_assoc, contactRepairFactor2_spec.pow_id hb hz]
    exact hidp
  refine ⟨?_,
    fun t ht => ⟨?_, key false t ht, ?_, key true t ht⟩⟩
  · -- holomorphy
    intro σ
    obtain ⟨s, σ2⟩ := σ
    have hm : Set.MapsTo (fun q : E × (ℂ × ℂ) => ((q.1, q.2.1), q.2.2)) (P ×ˢ p1p1ChartDomain r)
        ((P ×ˢ Metric.ball (0 : ℂ) R) ×ˢ Metric.ball (0 : ℂ) r) := by
      intro q hq
      have hq2 : (‖q.2.1‖ < r ∧ (False → r⁻¹ < ‖q.2.1‖)) ∧
          (‖q.2.2‖ < r ∧ (False → r⁻¹ < ‖q.2.2‖)) := hq.2
      refine ⟨⟨hq.1, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff]
        exact lt_trans hq2.1.1 hrR
      · rw [mem_ball_zero_iff]
        exact hq2.2.1
    have hψ : DifferentiableOn ℂ (fun q : E × (ℂ × ℂ) => ((q.1, q.2.1), q.2.2))
        (P ×ˢ p1p1ChartDomain r) := by
      fun_prop
    cases σ2
    · show DifferentiableOn ℂ (fun q : E × (ℂ × ℂ) =>
          p1LaurentNorth r (fun w => c (s, false) (s, true) q.1 (q.2.1, w)) q.2.2)
          (P ×ˢ p1p1ChartDomain r)
      have h := (hspl s).1.comp hψ hm
      exact h
    · show DifferentiableOn ℂ (fun q : E × (ℂ × ℂ) => q.2.2 ^ (b + 1).toNat *
          p1LaurentSouth r (fun w => c (s, false) (s, true) q.1 (q.2.1, w)) q.2.2)
          (P ×ˢ p1p1ChartDomain r)
      have hpow : DifferentiableOn ℂ (fun q : E × (ℂ × ℂ) => q.2.2 ^ (b + 1).toNat)
          (P ×ˢ p1p1ChartDomain r) := by
        fun_prop
      have h := (hspl s).2.comp hψ hm
      have h' := hpow.fun_mul h
      exact h'
  · -- the edge `(N,N) → (S,N)`
    intro p hp
    have hp' : (‖p.1‖ < r ∧ (false ≠ true → r⁻¹ < ‖p.1‖)) ∧
        (‖p.2‖ < r ∧ (false ≠ false → r⁻¹ < ‖p.2‖)) := hp
    have hx1 : R⁻¹ < ‖p.1‖ := lt_trans hRr (hp'.1.2 (by decide))
    have hx2 : ‖p.1‖ < R := lt_trans hp'.1.1 hrR
    have hmR : p ∈ p1p1Overlap R (false, false) (true, false) := by
      show (‖p.1‖ < R ∧ (false ≠ true → R⁻¹ < ‖p.1‖)) ∧
        (‖p.2‖ < R ∧ (false ≠ false → R⁻¹ < ‖p.2‖))
      exact ⟨⟨hx2, fun _ => hx1⟩, ⟨lt_trans hp'.2.1 hrR, fun h => absurd rfl h⟩⟩
    rw [h0a t ht p hmR]
    show (0 : ℂ) = (p.1 ^ a * 1) *
        p1LaurentNorth r (fun w => c (true, false) (true, true) t (p.1⁻¹, w)) p.2 -
      p1LaurentNorth r (fun w => c (false, false) (false, true) t (p.1, w)) p.2
    rw [contactRepairFactor2_spec.north_nat r hr0
      (fun w => c (false, false) (false, true) t (p.1, w))
      (fun w => c (true, false) (true, true) t (p.1⁻¹, w)) (p.1 ^ a) p.2
      (fun w hw => rel t ht p.1 w hx1 hx2 (by rw [hw]; exact lt_trans hRr hr1)
        (by rw [hw]; exact hrR))]
    ring
  · -- the edge `(N,S) → (S,S)`
    intro p hp
    have hp' : (‖p.1‖ < r ∧ (false ≠ true → r⁻¹ < ‖p.1‖)) ∧
        (‖p.2‖ < r ∧ (true ≠ true → r⁻¹ < ‖p.2‖)) := hp
    have hx1 : R⁻¹ < ‖p.1‖ := lt_trans hRr (hp'.1.2 (by decide))
    have hx2 : ‖p.1‖ < R := lt_trans hp'.1.1 hrR
    have hmR : p ∈ p1p1Overlap R (false, true) (true, true) := by
      show (‖p.1‖ < R ∧ (false ≠ true → R⁻¹ < ‖p.1‖)) ∧
        (‖p.2‖ < R ∧ (true ≠ true → R⁻¹ < ‖p.2‖))
      exact ⟨⟨hx2, fun _ => hx1⟩, ⟨lt_trans hp'.2.1 hrR, fun h => absurd rfl h⟩⟩
    rw [h0b t ht p hmR]
    show (0 : ℂ) = (p.1 ^ a * 1) * (p.2 ^ (b + 1).toNat *
        p1LaurentSouth r (fun w => c (true, false) (true, true) t (p.1⁻¹, w)) p.2) -
      p.2 ^ (b + 1).toNat *
        p1LaurentSouth r (fun w => c (false, false) (false, true) t (p.1, w)) p.2
    rw [contactRepairFactor2_spec.south_nat r hr0
      (fun w => c (false, false) (false, true) t (p.1, w))
      (fun w => c (true, false) (true, true) t (p.1⁻¹, w)) (p.1 ^ a) p.2
      (fun w hw => rel t ht p.1 w hx1 hx2 (by rw [hw]; exact hRr)
        (by rw [hw]; exact lt_trans hr1 hrR))]
    ring

theorem S_5_contact_repair_factor2_spec_v1 (h1 : T_p1p1_cech_laurent_split_identity) (h2 : T_p1p1_cech_laurent_split_holo) : T_5_contact_repair_factor2_spec :=
  @S_5_contact_repair_factor2_spec_v1.main h1 h2

end ProjectiveTwistorEinsteinGerms.Cards
