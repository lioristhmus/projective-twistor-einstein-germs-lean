module
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_weights
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_transitions
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_cotangent_coordinates
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

theorem S_4_2_sky_normal_weights_v1 (transform : T_4_2_sky_normal_transitions)
    (coords : T_4_2_sky_cotangent_coordinates) : T_4_2_sky_normal_weights := by
  intro ι U O φ α c S x atlas contact sky hol
  obtain ⟨μ,secμ,nzμ⟩ := sky.2.2.2.1
  refine ⟨μ,secμ,nzμ,?_⟩
  dsimp only
  constructor
  · intro b z A B hz hA hB v hv
    let q := fun y => atlasCoord φ (S x false b y) A
    let q' := fun y => atlasCoord φ (S x true b y) B
    let z' := (z.1⁻¹,z.2)
    let p := q z
    let w := fderiv ℂ (φ A B) p v
    let C := c A B p
    let l := (((fderiv ℂ (α A) p - ContinuousLinearMap.flip (fderiv ℂ (α A) p)) v).toLinearMap).comp
      (fderiv ℂ q z).toLinearMap
    let l' := (((fderiv ℂ (α B) (q' z') - ContinuousLinearMap.flip (fderiv ℂ (α B) (q' z'))) w).toLinearMap).comp
      (fderiv ℂ q' z').toLinearMap
    have hs : P1P1Same false b z true b z' := ⟨Or.inr ⟨by decide,hz,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
    have same := sky.1 _ _ _ _ _ _ hs
    have hB₀ : AtlasInChart O (S x false b z) B :=
      (atlas.2.2.2.2.2.2.1 _ _ _ _ same.1 (by rw [same.2]; exact hB)).1
    have mB := nzμ _ _ _ _ hB₀
    have m := secμ.2.1 _ _ _ _ _ hA hB₀
    change μ false b z B = C * μ false b z A at m
    have nC : C ≠ 0 := fun h => mB (by rw [m,h,zero_mul])
    have ar := secμ.2.2.1 b z B hz hB₀ hB
    have ar' : μ false b z B = z.1⁻¹ * μ true b z' B := by simpa using ar
    have tr := (transform _ _ _ _ _ _ _ _ atlas contact sky hol _ _ _ _ _ _ _ _ hs hA hB).2.2.2.2 v hv
    have rel (t : ℂ × ℂ) : (C • l) t = l' (fderiv ℂ (fun y : ℂ × ℂ => (y.1⁻¹,y.2)) z t) := by
      change C * formDeriv (α A) p v (fderiv ℂ q z t) = formDeriv (α B) (q' z') w _
      simpa [p,q,q',w,C,z'] using (tr t).symm
    have out := (coords z (μ false b z B) (μ true b z' B) (C • l) l' mB (nzμ _ _ _ _ hB)).1 hz ar' rel
    have cancel (t : ℂ × ℂ) : (C • l) t / μ false b z B = l t / μ false b z A := by
      change C * l t / _ = _
      rw [m, mul_div_mul_left _ _ nC]
    rw [cancel,cancel] at out
    exact out
  · intro a z A B hz hA hB v hv
    let q := fun y => atlasCoord φ (S x a false y) A
    let q' := fun y => atlasCoord φ (S x a true y) B
    let z' := (z.1,z.2⁻¹)
    let p := q z
    let w := fderiv ℂ (φ A B) p v
    let C := c A B p
    let l := (((fderiv ℂ (α A) p - ContinuousLinearMap.flip (fderiv ℂ (α A) p)) v).toLinearMap).comp
      (fderiv ℂ q z).toLinearMap
    let l' := (((fderiv ℂ (α B) (q' z') - ContinuousLinearMap.flip (fderiv ℂ (α B) (q' z'))) w).toLinearMap).comp
      (fderiv ℂ q' z').toLinearMap
    have hs : P1P1Same a false z a true z' := ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,hz,rfl⟩⟩
    have same := sky.1 _ _ _ _ _ _ hs
    have hB₀ : AtlasInChart O (S x a false z) B :=
      (atlas.2.2.2.2.2.2.1 _ _ _ _ same.1 (by rw [same.2]; exact hB)).1
    have mB := nzμ _ _ _ _ hB₀
    have m := secμ.2.1 _ _ _ _ _ hA hB₀
    change μ a false z B = C * μ a false z A at m
    have nC : C ≠ 0 := fun h => mB (by rw [m,h,zero_mul])
    have ar := secμ.2.2.2 a z B hz hB₀ hB
    have ar' : μ a false z B = z.2⁻¹ * μ a true z' B := by simpa using ar
    have tr := (transform _ _ _ _ _ _ _ _ atlas contact sky hol _ _ _ _ _ _ _ _ hs hA hB).2.2.2.2 v hv
    have rel (t : ℂ × ℂ) : (C • l) t = l' (fderiv ℂ (fun y : ℂ × ℂ => (y.1,y.2⁻¹)) z t) := by
      change C * formDeriv (α A) p v (fderiv ℂ q z t) = formDeriv (α B) (q' z') w _
      simpa [p,q,q',w,C,z'] using (tr t).symm
    have out := (coords z (μ a false z B) (μ a true z' B) (C • l) l' mB (nzμ _ _ _ _ hB)).2 hz ar' rel
    have cancel (t : ℂ × ℂ) : (C • l) t / μ a false z B = l t / μ a false z A := by
      change C * l t / _ = _
      rw [m, mul_div_mul_left _ _ nC]
    rw [cancel,cancel] at out
    exact out
end ProjectiveTwistorEinsteinGerms.Cards
