module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fibre_glue_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_nonzero_descent_v5
import Mathlib.Analysis.Analytic.Constructions

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set Filter
open scoped Topology

/-- Pull back local constancy along each angle map. Apply cone descent
to the constant parameter family and rescale once. The ratio uses only
the prescribed symbol, so every representative works with these weights
on the same two windows as its original germ comparison. -/
theorem S_h_3_fibre_glue_v5_v1
    (desc : T_h_3_nonzero_descent_v5) : T_h_3_fibre_glue_v5 := by
  intro ι α Y x Z o label A q Q J U c solves hopen hcover hcont hgerm htriple r hr
  have hloc i j (z : F1QuadricPt) (hz : z ∈ U i ∩ U j) :
      ∀ᶠ y in 𝓝[U i ∩ U j] z, c i j y = c i j z := by
    have ht : Tendsto (q i) (𝓝[U i ∩ U j] z) (𝓝 (q i z)) :=
      (hcont i z hz.1).mono inter_subset_left
    exact ht.eventually (hgerm i j z hz).2.1
  obtain ⟨a, _, ha⟩ := desc (univ : Set ℂ) Z o (fun _ => c)
    isOpen_univ hopen hcover
    (fun _ _ i j => ⟨fun z hz => (hgerm i j z hz).1, hloc i j, htriple i j⟩)
    (fun _ _ _ _ => analyticOnNhd_const)
  obtain ⟨hao, hne, he, huniq⟩ := ha 0 (mem_univ _)
  let b := fun i => r * a 0 i
  have hb : solves b := by
    intro i j z hz
    change r * a 0 i * c i j z = r * a 0 j
    rw [mul_assoc, he i j z hz]
  refine ⟨b, ?_, fun i => mul_ne_zero hr (hne i), hb, ?_, ?_⟩
  · exact (congrArg (r * ·) hao).trans (mul_one r)
  · intro f hf i
    change f i = f o / r * (r * a 0 i)
    rw [← mul_assoc, div_mul_cancel₀ _ hr]
    exact huniq f hf i
  · intro i j z hz Q' hQ' u w T S hT hu hS hw
    obtain ⟨X,W,hX,hx,hXT,hW,hw',hWS,hij,hji,han,hcmp,hlin⟩ :=
      hQ'.2.2.2.2 T S hT hu hS hw
    refine ⟨X,W,hX,hx,hXT,hW,hw',hWS,hij,hji,han,?_⟩
    intro d v hv k p hp
    rw [hlin d (b j) v hv k p hp]
    change b i * ((A i).read (Y.tauMod x (label i) (label j) ((A j).back v))) k p.1 p.2 =
      b j * Q' v k p.1 p.2
    rw [hcmp d v hv k p hp]
    change b i * (c i j z * Q' v k p.1 p.2) = b j * Q' v k p.1 p.2
    rw [← mul_assoc, hb i j z hz]

end ProjectiveTwistorEinsteinGerms.Cards
end
