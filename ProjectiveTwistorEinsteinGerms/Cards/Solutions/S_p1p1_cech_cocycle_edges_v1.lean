module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_cech_cocycle_edges

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Shrinking the cut conditions enlarges the product domain. -/
theorem S_p1p1_cech_cocycle_edges_v1.mono {R : ℝ} {c1 c2 c1' c2' : Prop} {p : ℂ × ℂ}
    (h1 : c1' → c1) (h2 : c2' → c2) (hp : p ∈ p1p1Domain R c1 c2) :
    p ∈ p1p1Domain R c1' c2' := by
  have hp' : (‖p.1‖ < R ∧ (c1 → R⁻¹ < ‖p.1‖)) ∧ (‖p.2‖ < R ∧ (c2 → R⁻¹ < ‖p.2‖)) := hp
  show (‖p.1‖ < R ∧ (c1' → R⁻¹ < ‖p.1‖)) ∧ (‖p.2‖ < R ∧ (c2' → R⁻¹ < ‖p.2‖))
  exact ⟨⟨hp'.1.1, fun h => hp'.1.2 (h1 h)⟩, ⟨hp'.2.1, fun h => hp'.2.2 (h2 h)⟩⟩

/-- One factor: the coordinate change keeps the point in the disc, and in the annulus when
required. -/
theorem S_p1p1_cech_cocycle_edges_v1.fcoord {R : ℝ} {s t : Bool} {z : ℂ} {cut : Prop}
    (h1 : ‖z‖ < R) (h2 : s ≠ t → R⁻¹ < ‖z‖) (h3 : cut → s = t → R⁻¹ < ‖z‖) :
    ‖p1FactorCoord s t z‖ < R ∧ (cut → R⁻¹ < ‖p1FactorCoord s t z‖) := by
  by_cases hst : s = t
  · have e : p1FactorCoord s t z = z := by simp [p1FactorCoord, hst]
    rw [e]
    exact ⟨h1, fun hc => h3 hc hst⟩
  · have e : p1FactorCoord s t z = z⁻¹ := by simp [p1FactorCoord, hst]
    have hz := h2 hst
    have hR : 0 < R := lt_of_le_of_lt (norm_nonneg z) h1
    have hzpos : 0 < ‖z‖ := lt_trans (inv_pos.mpr hR) hz
    rw [e, norm_inv]
    exact ⟨(inv_lt_comm₀ hzpos hR).mpr hz, fun _ => (inv_lt_inv₀ hR hzpos).mpr h1⟩

/-- The `τ`-coordinates of a point of `U_σ ∩ U_τ ∩ U_υ` lie in `U_τ ∩ U_υ`. -/
theorem S_p1p1_cech_cocycle_edges_v1.coord_mem3 {R : ℝ} {σ τ υ : P1P1Chart} {p : ℂ × ℂ}
    (hp : p ∈ p1p1Overlap3 R σ τ υ) : p1p1Coord σ τ p ∈ p1p1Overlap R τ υ := by
  have hp' : (‖p.1‖ < R ∧ ((σ.1 ≠ τ.1 ∨ σ.1 ≠ υ.1) → R⁻¹ < ‖p.1‖)) ∧
      (‖p.2‖ < R ∧ ((σ.2 ≠ τ.2 ∨ σ.2 ≠ υ.2) → R⁻¹ < ‖p.2‖)) := hp
  show (‖p1FactorCoord σ.1 τ.1 p.1‖ < R ∧ (τ.1 ≠ υ.1 → R⁻¹ < ‖p1FactorCoord σ.1 τ.1 p.1‖)) ∧
    (‖p1FactorCoord σ.2 τ.2 p.2‖ < R ∧ (τ.2 ≠ υ.2 → R⁻¹ < ‖p1FactorCoord σ.2 τ.2 p.2‖))
  exact ⟨S_p1p1_cech_cocycle_edges_v1.fcoord hp'.1.1 (fun h => hp'.1.2 (Or.inl h))
      (fun h e => hp'.1.2 (Or.inr (by rw [e]; exact h))),
    S_p1p1_cech_cocycle_edges_v1.fcoord hp'.2.1 (fun h => hp'.2.2 (Or.inl h))
      (fun h e => hp'.2.2 (Or.inr (by rw [e]; exact h)))⟩

/-- A cocycle vanishes on the diagonal. -/
theorem S_p1p1_cech_cocycle_edges_v1.diag {a b : ℤ} {R : ℝ}
    {c : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ} (hcoc : IsP1P1Cocycle1 a b R c) (σ : P1P1Chart) :
    ∀ p ∈ p1p1Overlap R σ σ, c σ σ p = 0 := by
  intro p hp
  have hp3 : p ∈ p1p1Overlap3 R σ σ σ :=
    S_p1p1_cech_cocycle_edges_v1.mono (fun h => h.elim id id) (fun h => h.elim id id) hp
  have h' : p1p1Read a b σ σ (c σ σ) p - c σ σ p + c σ σ p = 0 := hcoc σ σ σ p hp3
  have hr : p1p1Read a b σ σ (c σ σ) p = c σ σ p := by
    simp [p1p1Read, p1p1Mult, p1FactorMult, p1p1Coord, p1FactorCoord]
  rw [hr] at h'
  linear_combination h'

/-- A cocycle is antisymmetric. -/
theorem S_p1p1_cech_cocycle_edges_v1.anti {a b : ℤ} {R : ℝ}
    {c : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ} (hcoc : IsP1P1Cocycle1 a b R c) (σ τ : P1P1Chart)
    (hdiag : ∀ q ∈ p1p1Overlap R σ σ, c σ σ q = 0)
    (hτσ : ∀ q ∈ p1p1Overlap R τ σ, c τ σ q = 0) :
    ∀ p ∈ p1p1Overlap R σ τ, c σ τ p = 0 := by
  intro p hp
  have hp3 : p ∈ p1p1Overlap3 R σ τ σ :=
    S_p1p1_cech_cocycle_edges_v1.mono (fun h => h.elim id (fun h' => absurd rfl h'))
      (fun h => h.elim id (fun h' => absurd rfl h')) hp
  have h' : p1p1Read a b σ τ (c τ σ) p - c σ σ p + c σ τ p = 0 := hcoc σ τ σ p hp3
  have hr : p1p1Read a b σ τ (c τ σ) p = 0 := by
    show p1p1Mult a b σ τ p * c τ σ (p1p1Coord σ τ p) = 0
    rw [hτσ _ (S_p1p1_cech_cocycle_edges_v1.coord_mem3 hp3), mul_zero]
  have h0 : c σ σ p = 0 :=
    hdiag p (S_p1p1_cech_cocycle_edges_v1.mono (fun h => absurd rfl h) (fun h => absurd rfl h) hp)
  rw [hr, h0] at h'
  linear_combination h'

/-- Two vanishing components force the third one on a triple overlap covering the pair. -/
theorem S_p1p1_cech_cocycle_edges_v1.two {a b : ℤ} {R : ℝ}
    {c : P1P1Chart → P1P1Chart → ℂ × ℂ → ℂ} (hcoc : IsP1P1Cocycle1 a b R c)
    (σ τ υ : P1P1Chart)
    (hc1 : (σ.1 ≠ τ.1 ∨ σ.1 ≠ υ.1) → σ.1 ≠ υ.1) (hc2 : (σ.2 ≠ τ.2 ∨ σ.2 ≠ υ.2) → σ.2 ≠ υ.2)
    (hτυ : ∀ q ∈ p1p1Overlap R τ υ, c τ υ q = 0) (hστ : ∀ q ∈ p1p1Overlap R σ τ, c σ τ q = 0) :
    ∀ p ∈ p1p1Overlap R σ υ, c σ υ p = 0 := by
  intro p hp
  have hp3 : p ∈ p1p1Overlap3 R σ τ υ := S_p1p1_cech_cocycle_edges_v1.mono hc1 hc2 hp
  have h' : p1p1Read a b σ τ (c τ υ) p - c σ υ p + c σ τ p = 0 := hcoc σ τ υ p hp3
  have hr : p1p1Read a b σ τ (c τ υ) p = 0 := by
    show p1p1Mult a b σ τ p * c τ υ (p1p1Coord σ τ p) = 0
    rw [hτυ _ (S_p1p1_cech_cocycle_edges_v1.coord_mem3 hp3), mul_zero]
  have h0 : c σ τ p = 0 :=
    hστ p (S_p1p1_cech_cocycle_edges_v1.mono (fun h => Or.inl h) (fun h => Or.inl h) hp3)
  rw [hr, h0] at h'
  linear_combination -h'

theorem S_p1p1_cech_cocycle_edges_v1 : T_p1p1_cech_cocycle_edges := by
  intro a b R c hcoc e1 e2 e3 e4
  have dg := S_p1p1_cech_cocycle_edges_v1.diag hcoc
  have r1 := S_p1p1_cech_cocycle_edges_v1.anti hcoc (true, false) (false, false) (dg _) e1
  have r2 := S_p1p1_cech_cocycle_edges_v1.anti hcoc (false, true) (false, false) (dg _) e2
  have r3 := S_p1p1_cech_cocycle_edges_v1.anti hcoc (true, true) (false, true) (dg _) e3
  have r4 := S_p1p1_cech_cocycle_edges_v1.anti hcoc (true, true) (true, false) (dg _) e4
  have d1 := S_p1p1_cech_cocycle_edges_v1.two hcoc (false, false) (false, true) (true, true)
    (by decide) (by decide) e3 e2
  have d2 := S_p1p1_cech_cocycle_edges_v1.anti hcoc (true, true) (false, false) (dg _) d1
  have d3 := S_p1p1_cech_cocycle_edges_v1.two hcoc (true, false) (false, false) (false, true)
    (by decide) (by decide) e2 r1
  have d4 := S_p1p1_cech_cocycle_edges_v1.anti hcoc (false, true) (true, false) (dg _) d3
  intro σ τ p hp
  rcases σ with ⟨_ | _, _ | _⟩ <;> rcases τ with ⟨_ | _, _ | _⟩
  · exact dg _ p hp
  · exact e2 p hp
  · exact e1 p hp
  · exact d1 p hp
  · exact r2 p hp
  · exact dg _ p hp
  · exact d4 p hp
  · exact e3 p hp
  · exact r1 p hp
  · exact d3 p hp
  · exact dg _ p hp
  · exact e4 p hp
  · exact d2 p hp
  · exact r3 p hp
  · exact r4 p hp
  · exact dg _ p hp

end ProjectiveTwistorEinsteinGerms.Cards
