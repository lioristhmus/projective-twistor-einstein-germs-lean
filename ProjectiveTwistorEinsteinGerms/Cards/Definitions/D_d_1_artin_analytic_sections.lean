module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_analytic_atlas_germs
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards.D1AnalyticAtlas

open Filter
open scoped Topology TensorProduct

variable {X E ι : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  (H : D1AnalyticAtlas X E ι)

/-- Total representatives of analytic functions on an open subset of the ambient. -/
def representativeSubring (U : Set X) : Subring (X → ℂ) where
  carrier := {f | ∀ x ∈ U, H.IsAnalyticAt f x}
  zero_mem' := by intro x hx i hi; exact analyticAt_const
  one_mem' := by intro x hx i hi; exact analyticAt_const
  add_mem' := by
    intro f g hf hg x hx i hi
    exact (hf x hx i hi).add (hg x hx i hi)
  mul_mem' := by
    intro f g hf hg x hx i hi
    exact (hf x hx i hi).mul (hg x hx i hi)
  neg_mem' := by
    intro f hf x hx i hi
    exact (hf x hx i hi).neg

abbrev Representatives (U : Set X) := ↥(H.representativeSubring U)

instance instRepresentativesAlgebra (U : Set X) : Algebra ℂ (H.Representatives U) :=
  (show ℂ →+* H.Representatives U from
    { toFun c := ⟨fun _ => c, fun _ _ _ _ => analyticAt_const⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl }).toAlgebra

def representativeGerm {U : Set X} (x : U) : H.Representatives U →ₐ[ℂ] H.Stalk x.1 where
  toFun f := H.germ f.val (f.property x x.property)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def representativeRestrict {U V : Set X} (h : V ⊆ U) :
    H.Representatives U →ₐ[ℂ] H.Representatives V where
  toFun f := ⟨f.val, fun x hx => f.property x (h hx)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

variable (A : Type) [CommRing A] [Algebra ℂ A]

abbrev ArtinStalk (x : X) := A ⊗[ℂ] H.Stalk x
abbrev ArtinRepresentatives (U : Set X) := A ⊗[ℂ] H.Representatives U

def artinRepresentativeGerm {U : Set X} (x : U) :
    H.ArtinRepresentatives A U →ₐ[A] H.ArtinStalk A x.1 :=
  Algebra.TensorProduct.map (AlgHom.id A A) (H.representativeGerm x)

def artinRepresentativeRestrict {U V : Set X} (h : V ⊆ U) :
    H.ArtinRepresentatives A U →ₐ[A] H.ArtinRepresentatives A V :=
  Algebra.TensorProduct.map (AlgHom.id A A) (H.representativeRestrict h)

@[simp] theorem artinRepresentativeGerm_restrict {U V : Set X} (h : V ⊆ U) (x : V)
    (f : H.ArtinRepresentatives A U) :
    H.artinRepresentativeGerm A x (H.artinRepresentativeRestrict A h f) =
      H.artinRepresentativeGerm A (⟨x.1, h x.2⟩ : U) f := by
  refine f.inductionOn (fun a b => ?_) (fun s t hs ht => ?_)
  · simp only [artinRepresentativeGerm, artinRepresentativeRestrict,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl
  · simp only [map_add, hs, ht]

/-- A family of stalk elements is a section when it is locally given by finite Artin
linear combinations of actual analytic functions. -/
def HasArtinRepresentative {U : Set X} (s : ∀ x : U, H.ArtinStalk A x.1) (x : U) : Prop :=
  ∃ (V : Set X) (_ : IsOpen V) (hVU : V ⊆ U) (_ : x.1 ∈ V)
    (v : H.ArtinRepresentatives A V),
    ∀ y : V, s ⟨y, hVU y.property⟩ = H.artinRepresentativeGerm A y v

def artinSectionSubring {U : Set X} (hU : IsOpen U) :
    Subring (∀ x : U, H.ArtinStalk A x.1) where
  carrier := {s | ∀ x, H.HasArtinRepresentative A s x}
  zero_mem' := fun x => ⟨U, hU, fun _ h => h, x.property, 0, fun y => (map_zero _).symm⟩
  one_mem' := fun x => ⟨U, hU, fun _ h => h, x.property, 1, fun y => (map_one _).symm⟩
  add_mem' := by
    intro s t hs ht x
    obtain ⟨V, hV, hVU, hxV, v, hv⟩ := hs x
    obtain ⟨W, hW, hWU, hxW, w, hw⟩ := ht x
    refine ⟨V ∩ W, hV.inter hW, fun _ h => hVU h.1, ⟨hxV, hxW⟩,
      H.artinRepresentativeRestrict A Set.inter_subset_left v +
        H.artinRepresentativeRestrict A Set.inter_subset_right w, fun y => ?_⟩
    change s ⟨y, hVU y.property.1⟩ + t ⟨y, hVU y.property.1⟩ = _
    rw [map_add, artinRepresentativeGerm_restrict, artinRepresentativeGerm_restrict, ← hv, ← hw]
  mul_mem' := by
    intro s t hs ht x
    obtain ⟨V, hV, hVU, hxV, v, hv⟩ := hs x
    obtain ⟨W, hW, hWU, hxW, w, hw⟩ := ht x
    refine ⟨V ∩ W, hV.inter hW, fun _ h => hVU h.1, ⟨hxV, hxW⟩,
      H.artinRepresentativeRestrict A Set.inter_subset_left v *
        H.artinRepresentativeRestrict A Set.inter_subset_right w, fun y => ?_⟩
    change s ⟨y, hVU y.property.1⟩ * t ⟨y, hVU y.property.1⟩ = _
    rw [map_mul, artinRepresentativeGerm_restrict, artinRepresentativeGerm_restrict, ← hv, ← hw]
  neg_mem' := by
    intro s hs x
    obtain ⟨V, hV, hVU, hxV, v, hv⟩ := hs x
    refine ⟨V, hV, hVU, hxV, -v, fun y => ?_⟩
    change -s ⟨y, hVU y.property⟩ = _
    rw [map_neg, hv]

abbrev ArtinSections {U : Set X} (hU : IsOpen U) := ↥(H.artinSectionSubring A hU)

/-- Recover the germ at a point from an analytic section. -/
def artinSectionGerm {U : Set X} (hU : IsOpen U) (x : U) :
    H.ArtinSections A hU →+* H.ArtinStalk A x.1 where
  toFun s := s.val x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def artinSectionOfRepresentative {U : Set X} (hU : IsOpen U) (v : H.ArtinRepresentatives A U) :
    H.ArtinSections A hU :=
  ⟨fun x => H.artinRepresentativeGerm A x v, fun x =>
    ⟨U, hU, fun _ h => h, x.property, v, fun _ => rfl⟩⟩

def artinSectionRestrict {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) :
    H.ArtinSections A hU →+* H.ArtinSections A hV where
  toFun s := ⟨fun x => s.val ⟨x, hVU x.property⟩, by
    intro x
    obtain ⟨W, hW, hWU, hxW, w, hw⟩ := s.property ⟨x, hVU x.property⟩
    refine ⟨W ∩ V, hW.inter hV, Set.inter_subset_right, ⟨hxW, x.property⟩,
      H.artinRepresentativeRestrict A Set.inter_subset_left w, ?_⟩
    intro y
    rw [artinRepresentativeGerm_restrict]
    exact hw ⟨y, y.property.1⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem artinSectionRestrict_id {U : Set X} (hU : IsOpen U) (s : H.ArtinSections A hU) :
    H.artinSectionRestrict A hU hU (fun _ h => h) s = s := rfl

theorem artinSectionRestrict_comp {U V W : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hW : IsOpen W) (hVU : V ⊆ U) (hWV : W ⊆ V) (s : H.ArtinSections A hU) :
    H.artinSectionRestrict A hV hW hWV (H.artinSectionRestrict A hU hV hVU s) =
      H.artinSectionRestrict A hU hW (hWV.trans hVU) s := rfl

@[simp] theorem artinSectionGerm_restrict {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hVU : V ⊆ U) (s : H.ArtinSections A hU) (x : V) :
    H.artinSectionGerm A hV x (H.artinSectionRestrict A hU hV hVU s) =
      H.artinSectionGerm A hU ⟨x, hVU x.property⟩ s := rfl

end ProjectiveTwistorEinsteinGerms.Cards.D1AnalyticAtlas
