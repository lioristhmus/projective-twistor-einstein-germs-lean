module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_flat_analytic_graph_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_flat_analytic_graph_generators
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_flat_module_coefficient_kernel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_nilpotent_coefficient_absorption
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_artin_chart_augmentation_kernel

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped TensorProduct

theorem S_d_1_flat_analytic_graph_quotient_v1
    (hgenerators : T_d_1_flat_analytic_graph_generators)
    (hflatkernel : T_d_1_flat_module_coefficient_kernel)
    (habsorb : T_d_1_nilpotent_coefficient_absorption)
    (haugker : T_d_1_artin_chart_augmentation_kernel) : T_d_1_flat_analytic_graph_quotient := by
  intro E ι A _ _ _ _ _ _ q g hg residue hnil I hflat hcentral
  let P := D1AnalyticGerm (q, g q)
  let B := D1AnalyticGerm q
  let R := D1ArtinAnalyticChart A (q, g q)
  let S := D1ArtinAnalyticChart A q
  let augR : R →ₐ[ℂ] P := d1_chart_augmentation residue
  let augS : S →ₐ[ℂ] B := d1_chart_augmentation residue
  let r₀ := d1_analyticGraph_restrict g hg
  let s := d1_artinGraph_parameters A q (g q)
  let m := RingHom.ker residue.toRingHom
  let π : R →ₐ[A] R ⧸ I := Ideal.Quotient.mkₐ A I
  let p : S →ₐ[A] R ⧸ I := π.comp s
  change I.map augR.toRingHom = RingHom.ker r₀.toRingHom at hcentral
  have haugRsurj : Function.Surjective augR.toRingHom := by
    intro b
    refine ⟨(1 : A) ⊗ₜ[ℂ] b, ?_⟩
    change residue 1 • b = b
    rw [map_one, one_smul]
  have hπ (x : R) : π x = 0 ↔ x ∈ I := Ideal.Quotient.eq_zero_iff_mem
  have hIcentral (x : R) (hx : x ∈ I) : r₀ (augR x) = 0 := by
    have h := Ideal.mem_map_of_mem augR.toRingHom hx
    rw [hcentral] at h
    exact h
  have haug_s (b : S) : augR (s b) = d1_analyticGraph_parameters q (g q) (augS b) := by
    refine b.inductionOn (fun a t => ?_) (fun x y hx hy => ?_)
    · change augR (d1_artinGraph_parameters A q (g q) (a ⊗ₜ[ℂ] t)) = _
      rw [d1_artinGraph_parameters_tmul]
      change residue a • d1_analyticGraph_parameters q (g q) t =
        d1_analyticGraph_parameters q (g q) (residue a • t)
      rw [map_smul]
    · simp only [map_add, hx, hy]
  have hcentral_s (b : S) : r₀ (augR (s b)) = augS b := by
    rw [haug_s]
    exact d1_analyticGraph_split g hg (augS b)
  have htop : (⊤ : Submodule A (R ⧸ I)) ≤ LinearMap.range p.toLinearMap ⊔ m • ⊤ := by
    intro x _
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mkₐ_surjective A I x
    let b : S := (1 : A) ⊗ₜ[ℂ] r₀ (augR r)
    have hb : augS b = r₀ (augR r) := by
      change residue 1 • r₀ (augR r) = r₀ (augR r)
      rw [map_one, one_smul]
    have hdiff : augR (r - s b) ∈ I.map augR.toRingHom := by
      rw [hcentral]
      change r₀ (augR (r - s b)) = 0
      rw [map_sub, map_sub, hcentral_s, hb, sub_self]
    obtain ⟨y, hyI, hy⟩ := (Ideal.mem_map_iff_of_surjective augR.toRingHom haugRsurj).mp hdiff
    have hrest : r - s b - y ∈ m • (⊤ : Submodule A R) := by
      rw [Ideal.smul_top_eq_map, ← haugker residue]
      change augR (r - s b - y) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr hy.symm
    have hπrest : π (r - s b - y) ∈ m • (⊤ : Submodule A (R ⧸ I)) :=
      (Submodule.smul_top_le_comap_smul_top m π.toLinearMap) hrest
    refine Submodule.mem_sup.mpr ⟨p b, ⟨b, rfl⟩, π (r - s b - y), hπrest, ?_⟩
    change π (s b) + π (r - s b - y) = π r
    rw [map_sub, map_sub, (hπ y).mpr hyI, sub_zero, add_comm, sub_add_cancel]
  have hpsurj : Function.Surjective p :=
    LinearMap.range_eq_top.mp (top_le_iff.mp (habsorb m hnil _ _ htop))
  have hker_le : LinearMap.ker p.toLinearMap ≤ m • (⊤ : Submodule A S) := by
    intro b hb
    have hsb : s b ∈ I := (hπ _).mp hb
    rw [Ideal.smul_top_eq_map, ← haugker residue]
    change augS b = 0
    exact (hcentral_s b).symm.trans (hIcentral _ hsb)
  have hker : LinearMap.ker p.toLinearMap = m • LinearMap.ker p.toLinearMap := by
    calc
      LinearMap.ker p.toLinearMap = LinearMap.ker p.toLinearMap ⊓ m • (⊤ : Submodule A S) :=
        (inf_eq_left.mpr hker_le).symm
      _ = m • LinearMap.ker p.toLinearMap := hflatkernel p.toLinearMap hpsurj hflat m
  have hpinj : Function.Injective p := LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr <|
    habsorb m hnil (LinearMap.ker p.toLinearMap) ⊥ (hker.le.trans le_sup_right))
  let e : S ≃ₐ[A] R ⧸ I := AlgEquiv.ofBijective p ⟨hpinj, hpsurj⟩
  let F : R →ₐ[A] S := e.symm.toAlgHom.comp π
  have hF (x : R) : e (F x) = π x := e.apply_symm_apply (π x)
  have hF_s (b : S) : F (s b) = b := e.symm_apply_apply b
  have hFdiff (x : R) : x - s (F x) ∈ I := by
    apply (hπ _).mp
    rw [map_sub]
    change π x - e (F x) = 0
    rw [hF, sub_self]
  have hFcentral (x : R) : augS (F x) = r₀ (augR x) := by
    have h := hIcentral _ (hFdiff x)
    rw [map_sub, map_sub, hcentral_s] at h
    exact (sub_eq_zero.mp h).symm
  have hFker : RingHom.ker F.toRingHom = I := by
    ext x
    change F x = 0 ↔ x ∈ I
    rw [← hπ x, ← hF x]
    constructor
    · intro h
      rw [h, map_zero]
    · intro h
      exact e.injective (h.trans (map_zero e).symm)
  have hFcentral_germ (a : P) : augS (F (1 ⊗ₜ[ℂ] a)) = r₀ a := by
    rw [hFcentral]
    change r₀ (residue 1 • a) = r₀ a
    rw [map_one, one_smul]
  refine ⟨e, fun _ => rfl, F, hF, hF_s, hFcentral_germ, hFker, ?_⟩
  let normal := d1_artinGraph_normal A g hg
  refine (hgenerators q g hg residue hnil I hflat hcentral).2
    (fun i => normal i - s (F (normal i))) (fun i => hFdiff (normal i)) ?_
  intro i
  have hn : augR (normal i) = d1_analyticGraph_normal g hg i := by
    change residue 1 • d1_analyticGraph_normal g hg i = d1_analyticGraph_normal g hg i
    rw [map_one, one_smul]
  have hFn : augS (F (normal i)) = 0 :=
    (hFcentral_germ _).trans (d1_analyticGraph_restrict_normal g hg i)
  change augR (normal i - s (F (normal i))) = d1_analyticGraph_normal g hg i
  rw [map_sub, hn, haug_s, hFn, map_zero, sub_zero]

end ProjectiveTwistorEinsteinGerms.Cards
