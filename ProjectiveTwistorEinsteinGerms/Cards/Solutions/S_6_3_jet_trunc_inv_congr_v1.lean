module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_inv_congr
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter

open scoped Topology

/-- The inverse density: inverses in `A_N` are unique. -/
private theorem jetTrunc_inv_congr (inv : T_6_jet_trunc_inv) (N : ℕ) {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (f0 : f 0 ≠ 0) (g0 : g 0 ≠ 0)
    (h : jetTrunc N f = jetTrunc N g) :
    jetTrunc N (fun ε => (f ε)⁻¹) = jetTrunc N (fun ε => (g ε)⁻¹) := by
  have uf := inv N f hf f0
  have ug := inv N g hg g0
  rw [h] at uf
  calc jetTrunc N (fun ε => (f ε)⁻¹)
      = jetTrunc N (fun ε => (f ε)⁻¹) * (jetTrunc N g * jetTrunc N (fun ε => (g ε)⁻¹)) := by
        rw [mul_comm (jetTrunc N g), ug, mul_one]
    _ = jetTrunc N (fun ε => (g ε)⁻¹) := by
        rw [← mul_assoc, uf, one_mul]

/-- The card `T_6_3_jet_trunc_inv_congr`. -/
theorem S_6_3_jet_trunc_inv_congr_v1
    (h1 : T_6_jet_trunc_inv) :
    T_6_3_jet_trunc_inv_congr := by
  unfold T_6_3_jet_trunc_inv_congr
  intro N f g hf hg f0 g0 h
  exact @jetTrunc_inv_congr h1 N f g hf hg f0 g0 h

end ProjectiveTwistorEinsteinGerms.Cards
