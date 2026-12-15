module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_compact_biholomorphic_patches
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_plaque_image_domains
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Set
open scoped Topology

theorem S_4_3_compact_biholomorphic_patches_v1 (himage : T_4_3_plaque_image_domains) :
    T_4_3_compact_biholomorphic_patches := by
  intro ι κ A _ U O φ U' O' φ' i j K D f k hK hpair
  classical
  let C := fun a b => {u : (Fin 5 → ℂ) × (Fin 5 → ℂ) |
    AtlasSame O φ (i a,u.1) (i b,u.2) ↔ AtlasSame O' φ' (j a,f a u.1) (j b,f b u.2)}
  have pieces (a b : A) : ∃ L R : Set (Fin 5 → ℂ), IsOpen L ∧ IsOpen R ∧
      K a ⊆ L ∧ K b ⊆ R ∧ L ×ˢ R ⊆ C a b := by
    have hi : K a ×ˢ K b ⊆ interior (C a b) := by
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      exact mem_interior_iff_mem_nhds.mpr (hpair a b x hx y hy)
    obtain ⟨L,R,lo,ro,kl,kr,sub⟩ := generalized_tube_lemma (hK a).1 (hK b).1 isOpen_interior hi
    exact ⟨L,R,lo,ro,kl,kr,sub.trans interior_subset⟩
  choose L R hL hR hKL hKR hLR using pieces
  let W := fun a => D a ∩ (⋂ b, L a b) ∩ (⋂ b, R b a)
  have op (a : A) : IsOpen (W a) := ((hK a).2.1.inter (isOpen_iInter_of_finite (hL a))).inter
      (isOpen_iInter_of_finite fun b => hR b a)
  have sub (a : A) : W a ⊆ D a := fun _ hx => hx.1.1
  have maps (a : A) := himage (W a) (f a) (k a) (op a)
    (fun y hy => ((hK a).2.2.2.2.2 y (sub a hy)).2)
  refine ⟨W,fun a => f a '' W a,?_,?_,?_,?_,?_⟩
  · intro a
    refine ⟨?_,sub a,rfl⟩
    intro x hx
    exact ⟨⟨(hK a).2.2.1 hx,mem_iInter.mpr fun b => hKL a b hx⟩,mem_iInter.mpr fun b => hKR b a hx⟩
  · intro a
    refine ⟨op a,(sub a).trans (hK a).2.2.2.1,(hK a).2.2.2.2.1.mono (sub a),(maps a).1,?_,(maps a).2.1⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ((hK a).2.2.2.2.2 x (sub a hx)).1
  · intro a x hx
    exact ⟨⟨x,hx,rfl⟩,((hK a).2.2.2.2.2 x (sub a hx)).2.1⟩
  · exact fun a => (maps a).2.2
  · intro a b x y hx hy
    have hxy : (x,y) ∈ L a b ×ˢ R a b := ⟨mem_iInter.mp hx.1.2 b,mem_iInter.mp hy.2 a⟩
    exact hLR a b hxy

end ProjectiveTwistorEinsteinGerms.Cards
