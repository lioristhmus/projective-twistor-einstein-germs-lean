module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_contact_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_normal_transitions
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_atlas_sky_normal
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Congr
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

theorem S_4_2_sky_normal_contact_section_v1 (transitions : T_4_2_sky_normal_transitions)
    (normal : T_4_2_atlas_sky_normal) : T_4_2_sky_normal_contact_section := by
  classical
  intro ι U O φ α c S x atlas contact sky hol s sect
  let K := skyTangentRange φ (S x)
  let q (a b : Bool) (A : ι) (z : ℂ × ℂ) := atlasCoord φ (S x a b z) A
  choose V hV using fun a b z A => (K a b z A).mkQ_surjective (s a b z A)
  let l (a b : Bool) (z : ℂ × ℂ) (A : ι) := α A (q a b A z) (V a b z A)
  have eval a b z A (hA : AtlasInChart O (S x a b z) A) v (hv : (K a b z A).mkQ v = s a b z A) :
      l a b z A = α A (q a b A z) v := by
    obtain ⟨_,out,_,eq,_⟩ := normal _ _ _ _ _ _ S x atlas contact sky hol a b z A hA
    exact ((eq _).symm.trans (congrArg out ((hV a b z A).trans hv.symm))).trans (eq v)
  have self a b (z : ℂ × ℂ) : P1P1Same a b z a b z := ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  have domain a b z A (hA : AtlasInChart O (S x a b z) A) : q a b A z ∈ U A :=
    (atlas.2.1 A (S x a b z).1).2 (atlas.2.2.2.2.1 _ A hA)
  have trans a b z a' b' z' A B (hs : P1P1Same a b z a' b' z')
      (hA : AtlasInChart O (S x a b z) A) (hB : AtlasInChart O (S x a' b' z') B) :
      l a' b' z' B = c A B (q a b A z) * l a b z A := by
    obtain ⟨_,mem,center,_,_⟩ := transitions _ _ _ _ _ _ S x atlas contact sky hol _ _ _ _ _ _ _ _ hs hA hB
    let v := V a b z A
    have h := sect.2 _ _ _ _ _ _ A B hs hA hB v (hV _ _ _ _)
    rw [eval _ _ _ _ hB _ h]
    change α B (q a' b' B z') _ = _
    change φ A B (q a b A z) = q a' b' B z' at center
    rw [← center]
    exact contact.2.2.2.2 A B _ mem v
  refine ⟨l,⟨?_,?_,?_,?_⟩,eval⟩
  · intro a b A z hA
    obtain ⟨W,near⟩ := sect.1 a b z A hA
    have locally : (fun y => l a b y A) =ᶠ[𝓝 z] fun y => α A (q a b A y) (W y) :=
      near.mono fun y h => eval _ _ _ _ h.2.1 _ h.2.2
    have d := ((contact.2.1 A).differentiableAt ((atlas.1 A).mem_nhds (domain _ _ _ _ hA))).comp z
      (hol a b z A hA).2
    exact ((d.clm_apply near.self_of_nhds.1).congr_of_eventuallyEq locally).differentiableWithinAt
  · intro a b z A B hA hB
    exact trans a b z a b z A B (self a b z) hA hB
  · intro b z A hz hA hB
    have h := trans false b z true b (z.1⁻¹,z.2) A A ⟨Or.inr ⟨by decide,hz,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩ hA hB
    rw [contact.1.2.1 A _ (domain _ _ _ _ hA),one_mul] at h
    simpa using h.symm
  · intro a z A hz hA hB
    have h := trans a false z a true (z.1,z.2⁻¹) A A ⟨Or.inl ⟨rfl,rfl⟩,Or.inr ⟨by decide,hz,rfl⟩⟩ hA hB
    rw [contact.1.2.1 A _ (domain _ _ _ _ hA),one_mul] at h
    simpa using h.symm
end ProjectiveTwistorEinsteinGerms.Cards
