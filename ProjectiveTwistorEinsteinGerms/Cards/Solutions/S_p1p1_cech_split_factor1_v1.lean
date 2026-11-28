module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_laurent_split_identity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_laurent_split_holo
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_split_factor1
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- `z^a · (z⁻¹)^(a+1) = z⁻¹` for `a ≥ -1`, `z ≠ 0`. -/
theorem S_p1p1_cech_split_factor1_v1.pow_id {a : ℤ} (ha : -1 ≤ a) {z : ℂ} (hz : z ≠ 0) :
    z ^ a * z⁻¹ ^ (a + 1).toNat = z⁻¹ := by
  have hn : (((a + 1).toNat : ℕ) : ℤ) = a + 1 := Int.toNat_of_nonneg (by omega)
  rw [← zpow_natCast, hn, inv_zpow', ← zpow_add₀ hz, show a + -(a + 1) = -1 by ring,
    zpow_neg_one]

/-- The first-factor edge cochain `c (N, s) (S, s)`, written with parameter `(t, y)` and
variable `x`, is jointly holomorphic on `(P × {|y| < R}) × {R⁻¹ < |x| < R}`. -/
theorem S_p1p1_cech_split_factor1_v1.edge_holo {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (P : Set E) (R : ℝ) (c : P1P1Chart → P1P1Chart → E → ℂ × ℂ → ℂ)
    (hc : IsP1P1Family1 P R c) (s : Bool) :
    DifferentiableOn ℂ (fun q : (E × ℂ) × ℂ => c (false, s) (true, s) q.1.1 (q.2, q.1.2))
      ((P ×ˢ Metric.ball (0 : ℂ) R) ×ˢ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}) := by
  have hm : Set.MapsTo (fun q : (E × ℂ) × ℂ => (q.1.1, (q.2, q.1.2)))
      ((P ×ˢ Metric.ball (0 : ℂ) R) ×ˢ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R})
      (P ×ˢ p1p1Overlap R (false, s) (true, s)) := by
    intro q hq
    have hw : R⁻¹ < ‖q.2‖ ∧ ‖q.2‖ < R := hq.2
    have hy : ‖q.1.2‖ < R := by simpa using hq.1.2
    refine ⟨hq.1.1, ?_⟩
    show (‖q.2‖ < R ∧ (false ≠ true → R⁻¹ < ‖q.2‖)) ∧ (‖q.1.2‖ < R ∧ (s ≠ s → R⁻¹ < ‖q.1.2‖))
    exact ⟨⟨hw.2, fun _ => hw.1⟩, ⟨hy, fun h => absurd rfl h⟩⟩
  have hd : DifferentiableOn ℂ (fun q : (E × ℂ) × ℂ => (q.1.1, (q.2, q.1.2)))
      ((P ×ˢ Metric.ball (0 : ℂ) R) ×ˢ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}) := by
    fun_prop
  exact (hc (false, s) (true, s)).comp hd hm

theorem S_p1p1_cech_split_factor1_v1 (hid : T_p1p1_cech_laurent_split_identity)
    (hho : T_p1p1_cech_laurent_split_holo) : T_p1p1_cech_split_factor1 := by
  unfold T_p1p1_cech_laurent_split_identity at hid
  unfold T_p1p1_cech_laurent_split_holo at hho
  unfold T_p1p1_cech_split_factor1
  intro E _ _ _ P a b R r c hP ha hr hrR hc
  have hr0 : 0 < r := lt_trans one_pos hr
  have hP' : IsOpen (P ×ˢ Metric.ball (0 : ℂ) R) := hP.prod Metric.isOpen_ball
  have hspl := fun s : Bool => hho (E × ℂ) (P ×ˢ Metric.ball (0 : ℂ) R)
    (fun q w => c (false, s) (true, s) q.1 (w, q.2)) r R hP' hr hrR
    (S_p1p1_cech_split_factor1_v1.edge_holo P R c hc s)
  -- the edge identity for the two first-factor edges `(N, s) → (S, s)`
  have key : ∀ s : Bool, ∀ t ∈ P, ∀ p ∈ p1p1Overlap r (false, s) (true, s),
      c (false, s) (true, s) t p =
        p1p1CechDelta0 a b (fun ρ => (fun (σ : P1P1Chart) (t : E) (p : ℂ × ℂ) =>
          if σ.1 then p.1 ^ (a + 1).toNat *
              p1LaurentSouth r (fun w => c (false, σ.2) (true, σ.2) t (w, p.2)) p.1
          else p1LaurentNorth r (fun w => c (false, σ.2) (true, σ.2) t (w, p.2)) p.1) ρ t)
          (false, s) (true, s) p := by
    intro s t ht p hp
    have hp' : (‖p.1‖ < r ∧ (false ≠ true → r⁻¹ < ‖p.1‖)) ∧
        (‖p.2‖ < r ∧ (s ≠ s → r⁻¹ < ‖p.2‖)) := hp
    have h1 : r⁻¹ < ‖p.1‖ := hp'.1.2 (by decide)
    have hz : p.1 ≠ 0 := by
      intro h
      rw [h, norm_zero] at h1
      linarith [inv_pos.mpr hr0]
    have hslice : DifferentiableOn ℂ (fun w => c (false, s) (true, s) t (w, p.2))
        {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R} := by
      have hm : Set.MapsTo (fun w : ℂ => ((t, p.2), w)) {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}
          ((P ×ˢ Metric.ball (0 : ℂ) R) ×ˢ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}) := by
        intro w hw
        refine ⟨⟨ht, ?_⟩, hw⟩
        rw [mem_ball_zero_iff]
        exact lt_trans hp'.2.1 hrR
      exact (S_p1p1_cech_split_factor1_v1.edge_holo P R c hc s).comp
        ((differentiableOn_const (t, p.2)).prodMk differentiableOn_id) hm
    have hidp := hid (fun w => c (false, s) (true, s) t (w, p.2)) r R hr hrR hslice p.1 h1 hp'.1.1
    have e1 : p1FactorMult b s s p.2 = 1 := by simp [p1FactorMult]
    have e2 : p1FactorCoord s s p.2 = p.2 := by simp [p1FactorCoord]
    show c (false, s) (true, s) t p =
      (p1FactorMult a false true p.1 * p1FactorMult b s s p.2) *
        (p1FactorCoord false true p.1 ^ (a + 1).toNat *
          p1LaurentSouth r (fun w => c (false, s) (true, s) t (w, p1FactorCoord s s p.2))
            (p1FactorCoord false true p.1)) -
      p1LaurentNorth r (fun w => c (false, s) (true, s) t (w, p.2)) p.1
    rw [e1, e2]
    show c (false, s) (true, s) t p =
      (p.1 ^ a * 1) * (p.1⁻¹ ^ (a + 1).toNat *
          p1LaurentSouth r (fun w => c (false, s) (true, s) t (w, p.2)) p.1⁻¹) -
      p1LaurentNorth r (fun w => c (false, s) (true, s) t (w, p.2)) p.1
    rw [mul_one, ← mul_assoc, S_p1p1_cech_split_factor1_v1.pow_id ha hz]
    exact hidp
  refine ⟨fun σ t p => if σ.1 then p.1 ^ (a + 1).toNat *
      p1LaurentSouth r (fun w => c (false, σ.2) (true, σ.2) t (w, p.2)) p.1
    else p1LaurentNorth r (fun w => c (false, σ.2) (true, σ.2) t (w, p.2)) p.1, ?_,
    fun t ht => ⟨key false t ht, key true t ht⟩⟩
  intro σ
  obtain ⟨σ1, s⟩ := σ
  have hm : Set.MapsTo (fun q : E × (ℂ × ℂ) => ((q.1, q.2.2), q.2.1)) (P ×ˢ p1p1ChartDomain r)
      ((P ×ˢ Metric.ball (0 : ℂ) R) ×ˢ Metric.ball (0 : ℂ) r) := by
    intro q hq
    have hq2 : (‖q.2.1‖ < r ∧ (False → r⁻¹ < ‖q.2.1‖)) ∧
        (‖q.2.2‖ < r ∧ (False → r⁻¹ < ‖q.2.2‖)) := hq.2
    refine ⟨⟨hq.1, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff]
      exact lt_trans hq2.2.1 hrR
    · rw [mem_ball_zero_iff]
      exact hq2.1.1
  have hψ : DifferentiableOn ℂ (fun q : E × (ℂ × ℂ) => ((q.1, q.2.2), q.2.1))
      (P ×ˢ p1p1ChartDomain r) := by
    fun_prop
  cases σ1
  · show DifferentiableOn ℂ (fun q : E × (ℂ × ℂ) =>
        p1LaurentNorth r (fun w => c (false, s) (true, s) q.1 (w, q.2.2)) q.2.1)
        (P ×ˢ p1p1ChartDomain r)
    have h := (hspl s).1.comp hψ hm
    exact h
  · show DifferentiableOn ℂ (fun q : E × (ℂ × ℂ) => q.2.1 ^ (a + 1).toNat *
        p1LaurentSouth r (fun w => c (false, s) (true, s) q.1 (w, q.2.2)) q.2.1)
        (P ×ˢ p1p1ChartDomain r)
    have hpow : DifferentiableOn ℂ (fun q : E × (ℂ × ℂ) => q.2.1 ^ (a + 1).toNat)
        (P ×ˢ p1p1ChartDomain r) := by
      fun_prop
    have h := (hspl s).2.comp hψ hm
    have h' := hpow.fun_mul h
    exact h'

end ProjectiveTwistorEinsteinGerms.Cards
