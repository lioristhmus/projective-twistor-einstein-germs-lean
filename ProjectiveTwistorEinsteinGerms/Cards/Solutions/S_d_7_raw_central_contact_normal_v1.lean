module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_7_raw_central_contact_normal
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_contact_normal_fiber
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_contact_levi_transition
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_holo_map_smooth_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_levi_chain
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

private theorem rawSeedHolomorphicAtInChart (rechart : T_4_2_ray_atlas_chart)
    {ι : Type} (seed : RawCentralContactSeed ι) (a b : Bool) (z : ℂ × ℂ) (i : ι)
    (hi : AtlasInChart seed.O (seed.sky a b z) i) :
    IsAtlasHolAt seed.O seed.phi (seed.sky a b) z i := by
  obtain ⟨j, hj⟩ := seed.holomorphic a b z (Set.mem_univ z)
  exact (rechart _ ι 5 seed.U seed.O seed.phi (seed.sky a b) z i j seed.atlas hj hi).1

/-- The contact normal sequence on one chart of the supplied central sky.
The inverse Levi identification is the injection from the angular dual in
the contact frame. Its image is the kernel of the contact projection. -/
private theorem rawSeedContactNormalAt (rechart : T_4_2_ray_atlas_chart)
    (smooth : T_4_2_holo_map_smooth_germ) (chain : T_4_2_sky_levi_chain)
    (fiber : T_4_2_contact_normal_fiber)
    {ι : Type} (seed : RawCentralContactSeed ι) (a b : Bool) (z : ℂ × ℂ) (A : ι)
    (vis : AtlasInChart seed.O (seed.sky a b z) A) :
    let q := fun y => atlasCoord seed.phi (seed.sky a b y) A
    let d := (fderiv ℂ q z).toLinearMap
    let N := (Fin 5 → ℂ) ⧸ skyTangentRange seed.phi seed.sky a b z A
    (∀ v, DifferentiableAt ℂ (fun y => seed.alpha A (q y) v) z) ∧
    (∀ v t, DifferentiableAt ℂ (fun y => formDeriv (seed.alpha A) (q y) v
      (fderiv ℂ q y t)) z) ∧
    ∃ out : N →ₗ[ℂ] ℂ, Function.Surjective out ∧
      (∀ v, out ((LinearMap.range d).mkQ v) = seed.alpha A (q z) v) ∧
      ∃ identify : out.ker ≃ₗ[ℂ] Module.Dual ℂ (ℂ × ℂ),
        (∀ v (h : out ((LinearMap.range d).mkQ v) = 0) t,
          identify ⟨_, h⟩ t = formDeriv (seed.alpha A) (q z) v (d t)) ∧
        let incl := out.ker.subtype.comp identify.symm.toLinearMap
        Function.Injective incl ∧ LinearMap.range incl = out.ker := by
  let q (y : ℂ × ℂ) := atlasCoord seed.phi (seed.sky a b y) A
  have hol y hy := rawSeedHolomorphicAtInChart rechart seed a b y A hy
  have near := (hol z vis).1
  have qa := smooth _ _ q z (near.mono fun y hy => (hol y hy).2) 2
  have hU : q z ∈ seed.U A := (seed.atlas.2.1 A (seed.sky a b z).1).2
    (seed.atlas.2.2.2.2.1 (seed.sky a b z).1 A vis)
  have nh : ∀ᶠ y in 𝓝 (q z), y ∈ seed.U A := (seed.atlas.1 A).mem_nhds hU
  have ha := smooth _ _ (seed.alpha A) (q z)
    (nh.mono fun y hy => (seed.contact.2.1 A).differentiableAt ((seed.atlas.1 A).mem_nhds hy)) 2
  have dq := qa.differentiableAt (by norm_num)
  have da := ha.differentiableAt (by norm_num)
  have zero (t : ℂ × ℂ) :
      (fun y => seed.alpha A (q y) (fderiv ℂ q y t)) =ᶠ[𝓝 z] fun _ => (0 : ℂ) :=
    near.mono fun y hy => seed.legendrian a b y A hy t
  have iso (t u : ℂ × ℂ) :
      formDeriv (seed.alpha A) (q z) (fderiv ℂ q z t) (fderiv ℂ q z u) = 0 := by
    rw [chain _ _ _ _ qa da t u, (zero t).fderiv_eq, (zero u).fderiv_eq]
    simp
  obtain ⟨out, hSur, hOut, identify, hId⟩ :=
    fiber (seed.alpha A) (q z) (fderiv ℂ q z).toLinearMap
      (seed.embedded.2 a b z A vis) (seed.contact.2.2.1 A _ hU)
      (seed.contact.2.2.2.1 A _ hU) (seed.legendrian a b z A vis) iso
  refine ⟨fun v => (da.comp z dq).clm_apply (differentiableAt_const v), ?_,
    out, hSur, hOut, identify, hId, ?_⟩
  · intro v t
    have D := ((ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).comp z dq
    have L := ((qa.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const t)
    exact ((D.clm_apply (differentiableAt_const v)).clm_apply L).sub
      ((D.clm_apply L).clm_apply (differentiableAt_const v))
  · constructor
    · intro t u h
      exact identify.symm.injective (Subtype.ext h)
    · ext v
      change (∃ t, (identify.symm t).val = v) ↔ v ∈ out.ker
      constructor
      · rintro ⟨t, rfl⟩
        exact (identify.symm t).property
      · intro hv
        exact ⟨identify ⟨v, hv⟩, by simp⟩

private theorem p1ChangeAt (a b : Bool) (z z' : ℂ) (h : P1Same a z b z') :
    (if a = b then z else z⁻¹) = z' ∧
    (∀ᶠ y in 𝓝 z, P1Same a y b (if a = b then y else y⁻¹)) ∧
    DifferentiableAt ℂ (fun y : ℂ => if a = b then y else y⁻¹) z := by
  rcases h with ⟨h, rfl⟩ | ⟨h, nz, rfl⟩
  · subst b
    cases a <;> exact ⟨rfl, Eventually.of_forall (fun _ => Or.inl ⟨rfl, rfl⟩), differentiableAt_id⟩
  · refine ⟨by simp [h], ?_, ?_⟩
    · filter_upwards [eventually_ne_nhds nz] with y hy
      exact Or.inr ⟨h, hy, by simp [h]⟩
    · simp only [ite_eq_right h]
      exact (hasDerivAt_inv nz).differentiableAt

/-- The actual ambient derivative induces the quotient transition. The
contact projection and the Levi covector transform with the same contact
multiplier, and the latter uses the derivative of the angular change. -/
private theorem rawSeedContactNormalTransition (rechart : T_4_2_ray_atlas_chart)
    (levi : T_4_2_contact_levi_transition) {ι : Type} (seed : RawCentralContactSeed ι)
    (a b a' b' : Bool) (z z' : ℂ × ℂ) (A B : ι)
    (same : P1P1Same a b z a' b' z')
    (inA : AtlasInChart seed.O (seed.sky a b z) A)
    (inB : AtlasInChart seed.O (seed.sky a' b' z') B) :
    let h := fun y : ℂ × ℂ => (if a = a' then y.1 else y.1⁻¹, if b = b' then y.2 else y.2⁻¹)
    let q := fun y => atlasCoord seed.phi (seed.sky a b y) A
    let q' := fun y => atlasCoord seed.phi (seed.sky a' b' y) B
    let d := fderiv ℂ (seed.phi A B) (q z)
    let T₁ := skyTangentRange seed.phi seed.sky a b z A
    let T₂ := skyTangentRange seed.phi seed.sky a' b' z' B
    h z = z' ∧ q z ∈ seed.O A B ∧ seed.phi A B (q z) = q' z' ∧
      (∀ t, fderiv ℂ q' z' (fderiv ℂ h z t) = d (fderiv ℂ q z t)) ∧
      (∃ normal : ((Fin 5 → ℂ) ⧸ T₁) →ₗ[ℂ] ((Fin 5 → ℂ) ⧸ T₂),
        ∀ v, normal (T₁.mkQ v) = T₂.mkQ (d v)) ∧
      (∀ v, seed.alpha B (q' z') (d v) = seed.c A B (q z) * seed.alpha A (q z) v) ∧
      ∀ v, seed.alpha A (q z) v = 0 → ∀ t,
        formDeriv (seed.alpha B) (q' z') (d v) (fderiv ℂ q' z' (fderiv ℂ h z t)) =
          seed.c A B (q z) * formDeriv (seed.alpha A) (q z) v (fderiv ℂ q z t) := by
  let h (y : ℂ × ℂ) := (if a = a' then y.1 else y.1⁻¹, if b = b' then y.2 else y.2⁻¹)
  let q (y : ℂ × ℂ) := atlasCoord seed.phi (seed.sky a b y) A
  let q' (y : ℂ × ℂ) := atlasCoord seed.phi (seed.sky a' b' y) B
  obtain ⟨h₁, n₁, d₁⟩ := p1ChangeAt a a' _ _ same.1
  obtain ⟨h₂, n₂, d₂⟩ := p1ChangeAt b b' _ _ same.2
  have hz : h z = z' := Prod.ext h₁ h₂
  have dh : DifferentiableAt ℂ h z :=
    (d₁.comp z differentiableAt_fst).prodMk (d₂.comp z differentiableAt_snd)
  have ha := rawSeedHolomorphicAtInChart rechart seed a b z A inA
  have hb := rawSeedHolomorphicAtInChart rechart seed a' b' z' B inB
  rw [← hz] at hb
  have near : ∀ᶠ y in 𝓝 z, q y ∈ seed.O A B ∧ seed.phi A B (q y) = q' (h y) := by
    filter_upwards [ha.1, dh.continuousAt.tendsto.eventually hb.1,
      continuousAt_fst.tendsto.eventually n₁, continuousAt_snd.tendsto.eventually n₂]
      with y vis yvis same₁ same₂
    let p := seed.sky a b y
    let p' := seed.sky a' b' (h y)
    have hs : AtlasSame seed.O seed.phi p p' := seed.compatible _ _ _ _ _ _ ⟨same₁, same₂⟩
    have hmaps := seed.atlas.2.2.2.2.1 p.1 A vis
    have hback : seed.phi A p.1 (q y) = p.2 := seed.atlas.2.2.2.2.2.1 p.1 A p.2 vis
    have hc₁ := seed.atlas.2.2.2.2.2.2.1 A p.1 p'.1 (q y) hmaps
      (by rw [hback]; exact hs.1)
    rw [hback, hs.2] at hc₁
    have hc₂ := seed.atlas.2.2.2.2.2.2.1 A p'.1 B (q y) hc₁.1
      (by rw [← hc₁.2]; exact yvis)
    refine ⟨hc₂.1, hc₂.2.symm.trans ?_⟩
    rw [← hc₁.2]
    rfl
  obtain ⟨mem, center⟩ := near.self_of_nhds
  have df := (seed.atlas.2.2.2.1 A B).differentiableAt ((seed.atlas.2.1 A B).1.mem_nhds mem)
  have eq : (seed.phi A B ∘ q) =ᶠ[𝓝 z] (q' ∘ h) := near.mono fun _ e => e.2
  have D := eq.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp z df ha.2, fderiv_comp z hb.2 dh] at D
  have dt (t : ℂ × ℂ) : fderiv ℂ q' z' (fderiv ℂ h z t) =
      fderiv ℂ (seed.phi A B) (q z) (fderiv ℂ q z t) := by
    rw [← hz]
    exact (congrArg (fun m : (ℂ × ℂ) →L[ℂ] (Fin 5 → ℂ) => m t) D).symm
  rw [hz] at center
  refine ⟨hz, mem, center, dt, ?_, ?_, ?_⟩
  · let T₁ := skyTangentRange seed.phi seed.sky a b z A
    let T₂ := skyTangentRange seed.phi seed.sky a' b' z' B
    let d := (fderiv ℂ (seed.phi A B) (q z)).toLinearMap
    have preserves : T₁ ≤ T₂.comap d := by
      rintro _ ⟨t, rfl⟩
      exact ⟨fderiv ℂ h z t, dt t⟩
    exact ⟨T₁.mapQ T₂ d preserves, fun v => T₁.mapQ_apply T₂ d v⟩
  · intro v
    change seed.alpha B (q' z') (fderiv ℂ (seed.phi A B) (q z) v) =
      seed.c A B (q z) * seed.alpha A (q z) v
    rw [← center]
    exact seed.contact.2.2.2.2 A B _ mem v
  · intro v hv t
    change formDeriv (seed.alpha B) (q' z') _
      (fderiv ℂ q' z' (fderiv ℂ h z t)) = _
    rw [dt, ← center]
    exact levi _ _ _ _ _ _ seed.atlas seed.contact A B _ mem v _ hv (seed.legendrian a b z A inA t)

theorem S_d_7_raw_central_contact_normal_v1 (rechart : T_4_2_ray_atlas_chart)
    (smooth : T_4_2_holo_map_smooth_germ) (chain : T_4_2_sky_levi_chain)
    (fiber : T_4_2_contact_normal_fiber) (levi : T_4_2_contact_levi_transition) :
    T_d_7_raw_central_contact_normal := by
  intro ι seed
  constructor
  · intro a b z A vis
    exact rawSeedContactNormalAt rechart smooth chain fiber seed a b z A vis
  · intro a b a' b' z z' A B same inA inB
    exact rawSeedContactNormalTransition rechart levi seed a b a' b' z z' A B same inA inB

end ProjectiveTwistorEinsteinGerms.Cards
