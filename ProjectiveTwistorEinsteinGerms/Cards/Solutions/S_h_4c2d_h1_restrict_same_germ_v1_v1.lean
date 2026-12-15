module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_h1_restrict_same_germ_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Topology

theorem S_h_4c2d_h1_restrict_same_germ_v1_v1 : T_h_4c2d_h1_restrict_same_germ_v1 := by
  intro k ι Z _ I O U V hU hUV
  try dsimp only
  intro cap e hcap he hex tag old hold
  let A := fun i => ↥(h4c2dActualGermChartV1 O V i)
  let B := fun i => ↥(h4c2dActualGermChartV1 O U i)
  have hsub (i : ι) : h4c2dActualGermChartV1 O U i ⊆ h4c2dActualGermChartV1 O V i :=
    fun _ hx => ⟨hUV hx.1, hx.2⟩
  let j (i : ι) : B i → A i := Set.inclusion (hsub i)
  have hj (i : ι) : IsOpenEmbedding (j i) := by
    apply Topology.IsOpenEmbedding.inclusion (hsub i)
    have hu : IsOpen ((fun x : A i => x.val.1) ⁻¹' U) :=
      hU.preimage (continuous_fst.comp continuous_subtype_val)
    convert hu using 1
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.property.2⟩⟩
  let cap' (i : ι) : Set (B i) := j i ⁻¹' cap i
  have hc (i : ι) : IsOpen (cap' i) := (hcap i).preimage (hj i).continuous
  have hm (i : ι) : MapsTo (j i) (cap' i) (cap i) := fun _ hx => hx
  let liftCap (i : ι) : ↥(cap' i) → ↥(cap i) :=
    Set.MapsTo.restrict (j i) (cap' i) (cap i) (hm i)
  let e' (i : ι) : ↥(cap' i) → Z := e i ∘ liftCap i
  refine ⟨cap', e', hc, fun i => (he i).comp ((hj i).restrict (hm i) (hc i)), ?_, ?_, ?_⟩
  · intro i x
    exact ⟨liftCap i x, rfl, rfl⟩
  · intro i l x y
    exact hex i l (liftCap i x) (liftCap l y)
  · intro a
    let y := old a
    let x₀ : B (tag a) := ⟨y.val.val, hold a, y.val.property.2⟩
    have hx : x₀ ∈ cap' (tag a) := by
      change j (tag a) x₀ ∈ cap (tag a)
      have hy : j (tag a) x₀ = y.val := Subtype.ext rfl
      rw [hy]
      exact y.property
    refine ⟨⟨x₀, hx⟩, rfl, ?_⟩
    change e (tag a) (liftCap (tag a) ⟨x₀, hx⟩) = e (tag a) y
    exact congrArg (e (tag a)) (Subtype.ext (Subtype.ext rfl))

end ProjectiveTwistorEinsteinGerms.Cards

end
