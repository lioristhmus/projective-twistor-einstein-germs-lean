module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_canonical_tractor_affine_line_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_const_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_transport_null

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

theorem S_6_1_canonical_tractor_affine_line_v1_v1
    (hConst : T_4_2_tractor_const_data)
    (hNull : T_4_2_tractor_transport_null) :
    T_6_1_canonical_tractor_affine_line_v1 := by
  intro Λ g F γ P ρ₀ R K T hD hP
  obtain ⟨hII, hXX, -, -, hIX, -, -⟩ := hConst.2.2.2.2.2 Λ (false, false) (0, 0)
  have hXI : trForm trX (trI Λ) = 1 := by
    have hSym : trForm trX (trI Λ) = trForm (trI Λ) trX := by
      unfold trForm
      have h0 : trMu trX = 0 := hConst.1 0 1 0 |>.2.2
      have h1 : trMu (trI Λ) = 0 := hConst.1 1 (-Λ / 6) 0 |>.2.2
      rw [h0, h1]
      simp only [metricPair, Matrix.mulVec_zero, dotProduct_zero, add_zero]
      ring
    rw [hSym, hIX]
  refine ⟨hII, hIX, hXX, by rw [hII, hXX, hIX, hXI]; ring, ?_⟩
  intro u hu hnull
  obtain ⟨-, -, -, -, hball, -, hflow, -, hStay, -⟩ := hD
  obtain ⟨hPI, hPθ, hPX⟩ :=
    hNull Λ g γ P ρ₀ R K T hball hflow hP hStay u.1 u.2.1 hu.1 hu.2.1 hnull u.2.2 hu.2.2
  refine ⟨hPI, hPθ, ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hPX, hPθ, sub_add_cancel]

end ProjectiveTwistorEinsteinGerms.Cards
