module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_transitions
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_contact_levi_transition
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology
/-- Two representatives of the same point have the same coordinates in a chart containing the
second. -/
private theorem normal_same_coord {ι : Type} (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hatlas : IsHoloAtlas 5 U O φ) (p p' : ι × (Fin 5 → ℂ)) (i : ι)
    (hs : AtlasSame O φ p p') (hi : AtlasInChart O p' i) :
    atlasCoord φ p i = atlasCoord φ p' i := by
  have h := hatlas.2.2.2.2.2.2.1 p.1 p'.1 i p.2 hs.1 (by rw [hs.2]; exact hi)
  rw [hs.2] at h
  exact h.2.symm

/-- Change of chart for a point in two charts. -/
private theorem normal_chart_change {ι : Type} (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hatlas : IsHoloAtlas 5 U O φ) (r : ι) (y : Fin 5 → ℂ) (i j : ι)
    (hyi : y ∈ O r i) (hyj : y ∈ O r j) :
    φ r j y = φ i j (φ r i y) ∧ φ r i y ∈ O i j := by
  have hu : φ r i y ∈ O i r := hatlas.2.2.2.2.1 r i hyi
  have hback : φ i r (φ r i y) = y := hatlas.2.2.2.2.2.1 r i y hyi
  have h := hatlas.2.2.2.2.2.2.1 i r j (φ r i y) hu (by rw [hback]; exact hyj)
  rw [hback] at h
  exact ⟨h.2, h.1⟩

private theorem normal_direction_change (a b : Bool) (z z' : ℂ) (h : P1Same a z b z') :
    (if a = b then z else z⁻¹) = z' ∧
    (∀ᶠ y in 𝓝 z, P1Same a y b (if a = b then y else y⁻¹)) ∧
    DifferentiableAt ℂ (fun y : ℂ => if a = b then y else y⁻¹) z := by
  rcases h with ⟨eq,rfl⟩ | ⟨ne,nz,rfl⟩
  · subst b
    cases a <;> exact ⟨rfl,Eventually.of_forall (fun _ => Or.inl ⟨rfl,rfl⟩),differentiableAt_id⟩
  · refine ⟨by simp [ne],?_,?_⟩
    · filter_upwards [eventually_ne_nhds nz] with y hy
      exact Or.inr ⟨ne,hy,by simp [ne]⟩
    · simp only [ite_eq_right ne]
      exact (hasDerivAt_inv nz).differentiableAt

theorem S_4_2_sky_normal_transitions_v1 (levi : T_4_2_contact_levi_transition) :
    T_4_2_sky_normal_transitions := by
  intro ι U O φ α c S x atlas contact sky hol a b a' b' z z' A B equiv inA inB
  let h (y : ℂ × ℂ) := (if a = a' then y.1 else y.1⁻¹, if b = b' then y.2 else y.2⁻¹)
  let q (y : ℂ × ℂ) := atlasCoord φ (S x a b y) A
  let q' (y : ℂ × ℂ) := atlasCoord φ (S x a' b' y) B
  obtain ⟨h1,n1,d1⟩ := normal_direction_change a a' _ _ equiv.1
  obtain ⟨h2,n2,d2⟩ := normal_direction_change b b' _ _ equiv.2
  have hz : h z = z' := Prod.ext h1 h2
  have dh : DifferentiableAt ℂ h z := (d1.comp z differentiableAt_fst).prodMk (d2.comp z differentiableAt_snd)
  have hb := hol a' b' z' B inB
  rw [← hz] at hb
  have ha := hol a b z A inA
  have near : ∀ᶠ y in 𝓝 z, q y ∈ O A B ∧ φ A B (q y) = q' (h y) := by
    filter_upwards [ha.1,dh.continuousAt.tendsto.eventually hb.1,
      continuousAt_fst.tendsto.eventually n1,continuousAt_snd.tendsto.eventually n2] with y u v r s
    let p := S x a b y
    let p' := S x a' b' (h y)
    have eq : AtlasSame O φ p p' := sky.1 _ _ _ _ _ _ ⟨r,s⟩
    have inc := atlas.2.2.2.2.2.2.1 p.1 p'.1 B p.2 eq.1 (by rw [eq.2]; exact v)
    obtain ⟨chg,mem⟩ := normal_chart_change U O φ atlas p.1 p.2 A B u inc.1
    exact ⟨mem,chg.symm.trans (normal_same_coord U O φ atlas p p' B eq v)⟩
  obtain ⟨mem,center⟩ := near.self_of_nhds
  have df := (atlas.2.2.2.1 A B).differentiableAt ((atlas.2.1 A B).1.mem_nhds mem)
  have eq : (φ A B ∘ q) =ᶠ[𝓝 z] (q' ∘ h) := near.mono fun _ e => e.2
  have D := eq.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z df ha.2,fderiv_comp z hb.2 dh] at D
  have dt (t : ℂ × ℂ) : fderiv ℂ q' z' (fderiv ℂ h z t) = fderiv ℂ (φ A B) (q z) (fderiv ℂ q z t) := by
    rw [← hz]
    exact (congrArg (fun m : (ℂ × ℂ) →L[ℂ] (Fin 5 → ℂ) => m t) D).symm
  rw [hz] at center
  refine ⟨hz,mem,center,dt,?_⟩
  intro v hv t
  change formDeriv (α B) (q' z') _ (fderiv ℂ q' z' (fderiv ℂ h z t)) = _
  rw [dt,← center]
  exact levi _ _ _ _ _ _ atlas contact A B _ mem v _ hv (sky.2.2.1 a b z A inA t)

end ProjectiveTwistorEinsteinGerms.Cards
