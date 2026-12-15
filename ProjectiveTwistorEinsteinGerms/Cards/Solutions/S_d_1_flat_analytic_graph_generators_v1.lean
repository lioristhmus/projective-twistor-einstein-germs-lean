module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_flat_analytic_graph_generators
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_flat_module_coefficient_kernel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_nilpotent_coefficient_absorption
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_artin_chart_augmentation_kernel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_analytic_graph_normal_ideal

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped TensorProduct

theorem S_d_1_flat_analytic_graph_generators_v1
    (hflatkernel : T_d_1_flat_module_coefficient_kernel)
    (habsorb : T_d_1_nilpotent_coefficient_absorption)
    (haugkernel : T_d_1_artin_chart_augmentation_kernel)
    (hdivision : T_d_1_analytic_graph_normal_ideal) : T_d_1_flat_analytic_graph_generators := by
  classical
  intro E ι A _ _ _ _ _ _ q g hg residue hnil I hflat hcentral
  let P := D1AnalyticGerm (q, g q)
  let R := D1ArtinAnalyticChart A (q, g q)
  let aug : R →ₐ[ℂ] P := d1_chart_augmentation residue
  let normal := d1_analyticGraph_normal g hg
  let m := RingHom.ker residue.toRingHom
  have haugsurj : Function.Surjective aug.toRingHom := by
    intro p
    refine ⟨(1 : A) ⊗ₜ[ℂ] p, ?_⟩
    change residue 1 • p = p
    rw [map_one, one_smul]
  change I.map aug.toRingHom = RingHom.ker (d1_analyticGraph_restrict g hg).toRingHom at hcentral
  have hlift (i : ι) : ∃ w, w ∈ I ∧ aug w = normal i := by
    apply (Ideal.mem_map_iff_of_surjective aug.toRingHom haugsurj).mp
    rw [hcentral]
    exact d1_analyticGraph_restrict_normal g hg i
  choose w₀ hw₀I hw₀Aug using hlift
  refine ⟨⟨w₀, hw₀I, hw₀Aug⟩, ?_⟩
  intro w hwI hwAug
  let K : Ideal R := Ideal.span (Set.range w)
  have hKI : K ≤ I := Ideal.span_le.mpr (Set.range_subset_iff.mpr hwI)
  have hmap : K.map aug.toRingHom = I.map aug.toRingHom := by
    have hcomp : aug.toRingHom ∘ w = normal := funext hwAug
    rw [hcentral, (hdivision q g hg).1]
    change (Ideal.span (Set.range w)).map aug.toRingHom = Ideal.span (Set.range normal)
    rw [Ideal.map_span, ← Set.range_comp, hcomp]
  let f : R →ₐ[A] R ⧸ I := Ideal.Quotient.mkₐ A I
  have hker : LinearMap.ker f.toLinearMap = I.restrictScalars A := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have hintersection : I.restrictScalars A ⊓ m • (⊤ : Submodule A R) = m • I.restrictScalars A := by
    simpa only [hker] using hflatkernel f.toLinearMap (Ideal.Quotient.mkₐ_surjective A I) hflat m
  refine le_antisymm ?_ hKI
  change I.restrictScalars A ≤ K.restrictScalars A
  apply habsorb m hnil
  intro x hx
  have hxI : x ∈ I := hx
  have hxmap : aug x ∈ K.map aug.toRingHom := hmap.symm ▸ Ideal.mem_map_of_mem aug.toRingHom hxI
  obtain ⟨y, hy, heq⟩ := (Ideal.mem_map_iff_of_surjective aug.toRingHom haugsurj).mp hxmap
  have hxyI : x - y ∈ I := I.sub_mem hxI (hKI hy)
  have hxyAug : aug (x - y) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr heq.symm
  have hxyM : x - y ∈ m • (⊤ : Submodule A R) := by
    rw [Ideal.smul_top_eq_map, ← haugkernel residue]
    exact hxyAug
  have hxy : x - y ∈ m • I.restrictScalars A := by
    rw [← hintersection]
    exact ⟨hxyI, hxyM⟩
  refine Submodule.mem_sup.mpr ⟨y, hy, x - y, hxy, ?_⟩
  rw [add_comm, sub_add_cancel]

end ProjectiveTwistorEinsteinGerms.Cards
