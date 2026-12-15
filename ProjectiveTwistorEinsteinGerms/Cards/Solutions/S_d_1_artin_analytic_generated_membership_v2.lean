module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_artin_analytic_generated_membership
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_artin_analytic_local_equality
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_artin_analytic_local_representative

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

variable {X E ι A : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CommRing A] [Algebra ℂ A] (H : D1AnalyticAtlas X E ι)

private def d1_locallyIn {U : Set X} (x : U) (I : ∀ y : U, Ideal (H.ArtinStalk A y.1))
    (a : H.ArtinStalk A x.1) : Prop :=
  ∃ (V : Set X) (hV : IsOpen V) (hVU : V ⊆ U) (hxV : x.1 ∈ V)
    (s : H.ArtinSections A hV), s.val ⟨x.1, hxV⟩ = a ∧
      ∀ y : V, s.val y ∈ I ⟨y, hVU y.property⟩

private theorem d1_locallyIn_add {U : Set X} (x : U) (I : ∀ y : U, Ideal (H.ArtinStalk A y.1))
    {a b : H.ArtinStalk A x.1} (ha : d1_locallyIn H x I a) (hb : d1_locallyIn H x I b) :
    d1_locallyIn H x I (a + b) := by
  obtain ⟨V, hV, hVU, hxV, s, hs, hsI⟩ := ha
  obtain ⟨W, hW, hWU, hxW, t, ht, htI⟩ := hb
  let hVW := hV.inter hW
  let s' := H.artinSectionRestrict A hV hVW Set.inter_subset_left s
  let t' := H.artinSectionRestrict A hW hVW Set.inter_subset_right t
  refine ⟨V ∩ W, hVW, Set.inter_subset_left.trans hVU, ⟨hxV, hxW⟩, s' + t', ?_, ?_⟩
  · change s.val ⟨x.1, hxV⟩ + t.val ⟨x.1, hxW⟩ = _
    rw [hs, ht]
  · intro y
    exact (I ⟨y, hVU y.property.1⟩).add_mem
      (hsI ⟨y, y.property.1⟩) (htI ⟨y, y.property.2⟩)

private theorem d1_locallyIn_mul (hlocal : T_d_1_artin_analytic_local_representative)
    {U : Set X} (x : U) (I : ∀ y : U, Ideal (H.ArtinStalk A y.1))
    (a : H.ArtinStalk A x.1) {b : H.ArtinStalk A x.1} (hb : d1_locallyIn H x I b) :
    d1_locallyIn H x I (a * b) := by
  obtain ⟨V, hV, hxV, s, hs⟩ := hlocal H x.1 a
  obtain ⟨W, hW, hWU, hxW, t, ht, htI⟩ := hb
  let hVW := hV.inter hW
  let s' := H.artinSectionRestrict A hV hVW Set.inter_subset_left s
  let t' := H.artinSectionRestrict A hW hVW Set.inter_subset_right t
  refine ⟨V ∩ W, hVW, Set.inter_subset_right.trans hWU, ⟨hxV, hxW⟩, s' * t', ?_, ?_⟩
  · change s.val ⟨x.1, hxV⟩ * t.val ⟨x.1, hxW⟩ = _
    exact congrArg₂ (· * ·) hs ht
  · intro y
    exact (I ⟨y, hWU y.property.2⟩).mul_mem_left
      (s.val ⟨y, y.property.1⟩) (htI ⟨y, y.property.2⟩)

private def d1_locallyIn_ideal (hlocal : T_d_1_artin_analytic_local_representative)
    {U : Set X} (hU : IsOpen U) (x : U) (I : ∀ y : U, Ideal (H.ArtinStalk A y.1)) :
    Ideal (H.ArtinStalk A x.1) where
  carrier := {a | d1_locallyIn H x I a}
  zero_mem' := ⟨U, hU, fun _ hy => hy, x.property, 0, rfl, fun y => (I y).zero_mem⟩
  add_mem' := d1_locallyIn_add H x I
  smul_mem' a _ hb := d1_locallyIn_mul H hlocal x I a hb

set_option maxHeartbeats 50000 in
theorem S_d_1_artin_analytic_generated_membership_v2
    (hlocal : T_d_1_artin_analytic_local_representative)
    (hequality : T_d_1_artin_analytic_local_equality) :
    T_d_1_artin_analytic_generated_membership := by
  intro X E ι κ A _ _ _ _ _ _ H U hU x s t ht
  let I (y : U) : Ideal (H.ArtinStalk A y.1) := Ideal.span (Set.range fun i => (s i).val y)
  let J := d1_locallyIn_ideal H hlocal hU x I
  have hJ : I x ≤ J := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change d1_locallyIn H x I ((s i).val x)
    exact ⟨U, hU, fun _ hy => hy, x.property, s i, rfl, fun y => Ideal.mem_span_range_self⟩
  have htx : d1_locallyIn H x I (t.val x) := hJ ht
  obtain ⟨V, hV, hVU, hxV, a, ha, haI⟩ := htx
  let tV := H.artinSectionRestrict A hU hV hVU t
  have hae : H.artinSectionGerm A hV ⟨x.1, hxV⟩ tV =
      H.artinSectionGerm A hV ⟨x.1, hxV⟩ a := ha.symm
  obtain ⟨W, hW, hWV, hxW, hWa⟩ := hequality H V hV ⟨x.1, hxV⟩ tV a hae
  refine ⟨W, hW, hWV.trans hVU, hxW, fun y => ?_⟩
  have hys := congrArg (H.artinSectionGerm A hW y) hWa
  change t.val ⟨y, hVU (hWV y.property)⟩ = a.val ⟨y, hWV y.property⟩ at hys
  change t.val ⟨y, hVU (hWV y.property)⟩ ∈ I ⟨y, hVU (hWV y.property)⟩
  rw [hys]
  exact haI ⟨y, hWV y.property⟩

end ProjectiveTwistorEinsteinGerms.Cards
