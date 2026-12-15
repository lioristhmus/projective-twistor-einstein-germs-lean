module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_1_artin_analytic_sections
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards.D1AnalyticAtlas

open Filter
open scoped Topology

variable {X E ι : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  (H : D1AnalyticAtlas X E ι) (A : Type) [CommRing A] [Algebra ℂ A]

/-- The ambient ideal defined by all the local chart requirements at a point. -/
def artinGluedStalk {κ : Type} {V : κ → Set X}
    (I : ∀ i, ∀ x : V i, Ideal (H.ArtinStalk A x.1)) (x : X) :
    Ideal (H.ArtinStalk A x) :=
  ⨅ i, ⨅ hx : x ∈ V i, I i ⟨x, hx⟩

theorem artinGluedStalk_eq {κ : Type} {V : κ → Set X}
    (I : ∀ i, ∀ x : V i, Ideal (H.ArtinStalk A x.1))
    (hI : ∀ i j (x : X) (hi : x ∈ V i) (hj : x ∈ V j), I i ⟨x, hi⟩ = I j ⟨x, hj⟩)
    (j : κ) {x : X} (hj : x ∈ V j) :
    H.artinGluedStalk A I x = I j ⟨x, hj⟩ := by
  change (⨅ i, ⨅ hx : x ∈ V i, I i ⟨x, hx⟩) = I j ⟨x, hj⟩
  exact le_antisymm (iInf_le_of_le j (iInf_le _ hj))
    (le_iInf fun i => le_iInf fun hi => le_of_eq ((hI i j x hi hj).symm))

/-- Sections of the ideal are the analytic sections whose germ obeys the ideal
condition on each point of the open set. -/
def artinIdealSections {U : Set X} (hU : IsOpen U)
    (I : ∀ x, Ideal (H.ArtinStalk A x)) : Ideal (H.ArtinSections A hU) :=
  ⨅ x : U, (I x.1).comap (H.artinSectionGerm A hU x)

theorem artinIdealSections_mem {U : Set X} (hU : IsOpen U)
    (I : ∀ x, Ideal (H.ArtinStalk A x)) (s : H.ArtinSections A hU) :
    s ∈ H.artinIdealSections A hU I ↔ ∀ x : U, s.val x ∈ I x.1 := by
  simp only [artinIdealSections, Ideal.mem_iInf, Ideal.mem_comap]
  all_goals rfl

theorem artinIdealSections_restrict {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    (I : ∀ x, Ideal (H.ArtinStalk A x)) (s : H.ArtinSections A hU) :
    s ∈ H.artinIdealSections A hU I →
      H.artinSectionRestrict A hU hV hVU s ∈ H.artinIdealSections A hV I := by
  intro hs
  exact (H.artinIdealSections_mem A hV I _).2 fun x =>
    (H.artinIdealSections_mem A hU I s).1 hs ⟨x, hVU x.property⟩

/-- Local finite generation by actual analytic sections on ambient neighborhoods. -/
def ArtinLocallySpanned (I : ∀ x, Ideal (H.ArtinStalk A x)) : Prop :=
  ∀ x : X, ∃ (U : Set X) (hU : IsOpen U) (_ : x ∈ U)
    (κ : Type) (_ : Fintype κ) (g : κ → H.ArtinSections A hU),
    ∀ y : U, I y.1 = Ideal.span (Set.range fun k => (g k).val y)

variable (I : ∀ x, Ideal (H.ArtinStalk A x))

abbrev ArtinQuotientStalk (x : X) := H.ArtinStalk A x ⧸ I x

/-- Sections of the quotient sheaf are quotient-germ families locally lifted to
ordinary Artin-analytic sections. -/
def HasArtinQuotientLift {U : Set X} (f : ∀ x : U, H.ArtinQuotientStalk A I x.1) (x : U) : Prop :=
  ∃ (V : Set X) (hV : IsOpen V) (hVU : V ⊆ U) (_ : x.1 ∈ V)
    (s : H.ArtinSections A hV),
    ∀ y : V, f ⟨y, hVU y.property⟩ = Ideal.Quotient.mk (I y.1) (s.val y)

def artinQuotientSectionSubring {U : Set X} (hU : IsOpen U) :
    Subring (∀ x : U, H.ArtinQuotientStalk A I x.1) where
  carrier := {f | ∀ x, H.HasArtinQuotientLift A I f x}
  zero_mem' := fun x => ⟨U, hU, fun _ h => h, x.property, 0, fun _ => (map_zero _).symm⟩
  one_mem' := fun x => ⟨U, hU, fun _ h => h, x.property, 1, fun _ => (map_one _).symm⟩
  add_mem' := by
    intro f g hf hg x
    obtain ⟨V, hV, hVU, hxV, s, hs⟩ := hf x
    obtain ⟨W, hW, hWU, hxW, t, ht⟩ := hg x
    let h := hV.inter hW
    refine ⟨V ∩ W, h, fun _ hy => hVU hy.1, ⟨hxV, hxW⟩,
      H.artinSectionRestrict A hV h Set.inter_subset_left s +
        H.artinSectionRestrict A hW h Set.inter_subset_right t, fun y => ?_⟩
    change f ⟨y, hVU y.property.1⟩ + g ⟨y, hWU y.property.2⟩ =
      Ideal.Quotient.mk _ (s.val ⟨y, y.property.1⟩ + t.val ⟨y, y.property.2⟩)
    rw [hs ⟨y, y.property.1⟩, ht ⟨y, y.property.2⟩, map_add]
  mul_mem' := by
    intro f g hf hg x
    obtain ⟨V, hV, hVU, hxV, s, hs⟩ := hf x
    obtain ⟨W, hW, hWU, hxW, t, ht⟩ := hg x
    let h := hV.inter hW
    refine ⟨V ∩ W, h, fun _ hy => hVU hy.1, ⟨hxV, hxW⟩,
      H.artinSectionRestrict A hV h Set.inter_subset_left s *
        H.artinSectionRestrict A hW h Set.inter_subset_right t, fun y => ?_⟩
    change f ⟨y, hVU y.property.1⟩ * g ⟨y, hWU y.property.2⟩ =
      Ideal.Quotient.mk _ (s.val ⟨y, y.property.1⟩ * t.val ⟨y, y.property.2⟩)
    rw [hs ⟨y, y.property.1⟩, ht ⟨y, y.property.2⟩, map_mul]
  neg_mem' := by
    intro f hf x
    obtain ⟨V, hV, hVU, hxV, s, hs⟩ := hf x
    refine ⟨V, hV, hVU, hxV, -s, fun y => ?_⟩
    change -f ⟨y, hVU y.property⟩ = Ideal.Quotient.mk _ (-s.val y)
    rw [hs, map_neg]

abbrev ArtinQuotientSections {U : Set X} (hU : IsOpen U) :=
  ↥(H.artinQuotientSectionSubring A I hU)

def artinQuotientRestrict {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) :
    H.ArtinQuotientSections A I hU →+* H.ArtinQuotientSections A I hV where
  toFun f := ⟨fun x => f.val ⟨x, hVU x.property⟩, by
    intro x
    obtain ⟨W, hW, hWU, hxW, w, hw⟩ := f.property ⟨x, hVU x.property⟩
    refine ⟨W ∩ V, hW.inter hV, Set.inter_subset_right, ⟨hxW, x.property⟩,
      H.artinSectionRestrict A hW (hW.inter hV) Set.inter_subset_left w, ?_⟩
    intro y
    exact hw ⟨y, y.property.1⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem artinQuotientRestrict_id {U : Set X} (hU : IsOpen U) (s : H.ArtinQuotientSections A I hU) :
    H.artinQuotientRestrict A I hU hU (fun _ h => h) s = s := rfl

theorem artinQuotientRestrict_comp {U V W : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hW : IsOpen W) (hVU : V ⊆ U) (hWV : W ⊆ V) (s : H.ArtinQuotientSections A I hU) :
    H.artinQuotientRestrict A I hV hW hWV (H.artinQuotientRestrict A I hU hV hVU s) =
      H.artinQuotientRestrict A I hU hW (hWV.trans hVU) s := rfl

def artinQuotientMap {U : Set X} (hU : IsOpen U) :
    H.ArtinSections A hU →+* H.ArtinQuotientSections A I hU where
  toFun s := ⟨fun x => Ideal.Quotient.mk (I x.1) (s.val x), fun x =>
    ⟨U, hU, fun _ h => h, x.property, s, fun _ => rfl⟩⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_mul' s t := by
    apply Subtype.ext
    funext x
    change Ideal.Quotient.mk (I x.1) (s.val x * t.val x) =
      Ideal.Quotient.mk (I x.1) (s.val x) * Ideal.Quotient.mk (I x.1) (t.val x)
    exact map_mul _ _ _

theorem artinQuotientMap_ker {U : Set X} (hU : IsOpen U) :
    RingHom.ker (H.artinQuotientMap A I hU) = H.artinIdealSections A hU I := by
  ext s
  rw [artinIdealSections_mem]
  change H.artinQuotientMap A I hU s = 0 ↔ _
  constructor
  · intro h x
    have hx := congrArg (fun f : H.ArtinQuotientSections A I hU => f.val x) h
    change Ideal.Quotient.mk (I x.1) (s.val x) = 0 at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mp hx
  · intro h
    apply Subtype.ext
    funext x
    change Ideal.Quotient.mk (I x.1) (s.val x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h x)

end ProjectiveTwistorEinsteinGerms.Cards.D1AnalyticAtlas
