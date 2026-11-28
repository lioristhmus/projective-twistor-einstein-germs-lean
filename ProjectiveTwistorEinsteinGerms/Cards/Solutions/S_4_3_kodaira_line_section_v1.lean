module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_line_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_chart
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.Constructions.SumProd

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Two representatives of the same point have the same coordinates in a chart containing the
second. -/
theorem S_4_3_kodaira_line_section_v1.same_coord {ι : Type} (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hatlas : IsHoloAtlas 5 U O φ) (p p' : ι × (Fin 5 → ℂ)) (i : ι)
    (hs : AtlasSame O φ p p') (hi : AtlasInChart O p' i) :
    atlasCoord φ p i = atlasCoord φ p' i := by
  have h := hatlas.2.2.2.2.2.2.1 p.1 p'.1 i p.2 hs.1 (by rw [hs.2]; exact hi)
  rw [hs.2] at h
  exact h.2.symm

/-- Change of chart for a point in two charts. -/
theorem S_4_3_kodaira_line_section_v1.chart_change {ι : Type} (U : ι → Set (Fin 5 → ℂ))
    (O : ι → ι → Set (Fin 5 → ℂ)) (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (hatlas : IsHoloAtlas 5 U O φ) (r : ι) (y : Fin 5 → ℂ) (i j : ι)
    (hyi : y ∈ O r i) (hyj : y ∈ O r j) :
    φ r j y = φ i j (φ r i y) ∧ φ r i y ∈ O i j := by
  have hu : φ r i y ∈ O i r := hatlas.2.2.2.2.1 r i hyi
  have hback : φ i r (φ r i y) = y := hatlas.2.2.2.2.2.1 r i y hyi
  have h := hatlas.2.2.2.2.2.2.1 i r j (φ r i y) hu (by rw [hback]; exact hyj)
  rw [hback] at h
  exact ⟨h.2, h.1⟩

/-- `∂_v` of the chart coordinates of the sky family, as the joint derivative on `(v, 0)`. -/
theorem S_4_3_kodaira_line_section_v1.dx (q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ)) (x : MPt)
    (z : ℂ × ℂ) (v : MPt) (hq : DifferentiableAt ℂ q (x, z)) :
    fderiv ℂ (fun x' => q (x', z)) x v = fderiv ℂ q (x, z) (v, 0) := by
  have h : HasFDerivAt (fun x' => q (x', z))
      ((fderiv ℂ q (x, z)).comp (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ))) x :=
    hq.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x z)
  rw [h.fderiv]
  rfl

/-- The Kodaira function in a chart that contains a neighborhood, with `C²` coordinates, is
differentiable in `z`. -/
theorem S_4_3_kodaira_line_section_v1.kod_diff (q : MPt × (ℂ × ℂ) → (Fin 5 → ℂ))
    (αj : (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (x : MPt) (z : ℂ × ℂ) (v : MPt)
    (hC : ContDiffAt ℂ 2 q (x, z)) (hα : DifferentiableAt ℂ αj (q (x, z))) :
    DifferentiableAt ℂ (fun z' => αj (q (x, z')) (fderiv ℂ (fun x' => q (x', z')) x v)) z := by
  have hpair : Filter.Tendsto (fun z' : ℂ × ℂ => (x, z')) (nhds z) (nhds (x, z)) :=
    (continuous_const.prodMk continuous_id).tendsto z
  have hpd : DifferentiableAt ℂ (fun z' : ℂ × ℂ => (x, z')) z :=
    (differentiableAt_const x).prodMk differentiableAt_id
  have hqd : ∀ᶠ z' in nhds z, DifferentiableAt ℂ q (x, z') :=
    hpair.eventually ((hC.eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp))
  have hDq : DifferentiableAt ℂ (fderiv ℂ q) (x, z) :=
    (hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : DifferentiableAt ℂ (fun z' => q (x, z')) z := by
    have h := (hC.differentiableAt (by simp)).comp z hpd
    exact h
  have h2 : DifferentiableAt ℂ (fun z' => fderiv ℂ q (x, z')) z := by
    have h := hDq.comp z hpd
    exact h
  have h3 : DifferentiableAt ℂ (fun z' => αj (q (x, z'))) z := by
    have h := hα.comp z h1
    exact h
  have hg : DifferentiableAt ℂ (fun z' => αj (q (x, z')) (fderiv ℂ q (x, z') (v, 0))) z :=
    h3.clm_apply (h2.clm_apply (differentiableAt_const _))
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hqd] with z' hz'
  rw [S_4_3_kodaira_line_section_v1.dx q x z' v hz']

/-- Differentiability from `kod_diff` in each chart (`T_4_3_sky_coord_chart`); the transition
by the chain rule and the contact law; the gluing of the product charts because nearby
representatives of the same point have equal chart coordinates. -/
theorem S_4_3_kodaira_line_section_v1 (hcc : T_4_3_sky_coord_chart) :
    T_4_3_kodaira_line_section := by
  intro ι U O φ α c Q hinc
  have hatlas : IsHoloAtlas 5 U O φ := hinc.1
  have hcont : IsHoloContact U O φ α c := hinc.2.1
  filter_upwards [hcc ι U O φ α c Q hinc, hinc.2.2.2.eventually_nhds] with x hx hskyn
  intro v
  -- coordinates near `x` with `z` fixed
  have hxz : ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q x a b z) i →
      (∀ᶠ x' in nhds x, AtlasInChart O (Q x' a b z) i) ∧
      DifferentiableAt ℂ (fun x' => atlasCoord φ (Q x' a b z) i) x := by
    intro a b z i hi
    obtain ⟨hev, hC⟩ := hx a b z i hi
    have hpair : Filter.Tendsto (fun x' : MPt => (x', z)) (nhds x) (nhds (x, z)) :=
      (continuous_id.prodMk continuous_const).tendsto x
    refine ⟨hpair.eventually hev, ?_⟩
    have hpd : DifferentiableAt ℂ (fun x' : MPt => (x', z)) x :=
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) x z).differentiableAt
    have h := (hC.differentiableAt (by simp)).comp x hpd
    exact h
  have hU : ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q x a b z) i →
      atlasCoord φ (Q x a b z) i ∈ U i := fun a b z i hi =>
    (hatlas.2.1 i (Q x a b z).1).2 (hatlas.2.2.2.2.1 (Q x a b z).1 i hi)
  -- gluing of two representatives
  have hglue : ∀ (a b : Bool) (z : ℂ × ℂ) (a' b' : Bool) (z' : ℂ × ℂ) (i : ι),
      P1P1Same a b z a' b' z' → AtlasInChart O (Q x a b z) i →
      AtlasInChart O (Q x a' b' z') i →
      skyKod φ α Q x v a b z i = skyKod φ α Q x v a' b' z' i := by
    intro a b z a' b' z' i hsame hi hi'
    obtain ⟨hev', -⟩ := hxz a' b' z' i hi'
    have heq : (fun x' => atlasCoord φ (Q x' a b z) i) =ᶠ[nhds x]
        fun x' => atlasCoord φ (Q x' a' b' z') i := by
      filter_upwards [hskyn, hev'] with x' hs h'
      exact S_4_3_kodaira_line_section_v1.same_coord U O φ hatlas _ _ i
        (hs.1 a b z a' b' z' hsame) h'
    have hval : atlasCoord φ (Q x a b z) i = atlasCoord φ (Q x a' b' z') i := heq.self_of_nhds
    unfold skyKod
    rw [heq.fderiv_eq, hval]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b j z hz
    obtain ⟨-, hC⟩ := hx a b z j hz
    have hα : DifferentiableAt ℂ (α j) (atlasCoord φ (Q x a b z) j) :=
      (hcont.2.1 j).differentiableAt ((hatlas.1 j).mem_nhds (hU a b z j hz))
    exact (S_4_3_kodaira_line_section_v1.kod_diff
      (fun p : MPt × (ℂ × ℂ) => atlasCoord φ (Q p.1 a b p.2) j) (α j) x z v hC hα)
      |>.differentiableWithinAt
  · intro a b z i j hi hj
    obtain ⟨hevi, hdi⟩ := hxz a b z i hi
    obtain ⟨hevj, -⟩ := hxz a b z j hj
    have hcc0 := S_4_3_kodaira_line_section_v1.chart_change U O φ hatlas (Q x a b z).1
      (Q x a b z).2 i j hi hj
    have hφd : DifferentiableAt ℂ (φ i j) (atlasCoord φ (Q x a b z) i) :=
      (hatlas.2.2.2.1 i j).differentiableAt ((hatlas.2.1 i j).1.mem_nhds hcc0.2)
    have heq : (fun x' => atlasCoord φ (Q x' a b z) j) =ᶠ[nhds x]
        fun x' => φ i j (atlasCoord φ (Q x' a b z) i) := by
      filter_upwards [hevi, hevj] with x' h1 h2
      exact (S_4_3_kodaira_line_section_v1.chart_change U O φ hatlas _ _ i j h1 h2).1
    have hcomp : HasFDerivAt (fun x' => φ i j (atlasCoord φ (Q x' a b z) i))
        ((fderiv ℂ (φ i j) (atlasCoord φ (Q x a b z) i)).comp
          (fderiv ℂ (fun x' => atlasCoord φ (Q x' a b z) i) x)) x :=
      hφd.hasFDerivAt.comp x hdi.hasFDerivAt
    have hval : atlasCoord φ (Q x a b z) j = φ i j (atlasCoord φ (Q x a b z) i) := hcc0.1
    show skyKod φ α Q x v a b z j = c i j (atlasCoord φ (Q x a b z) i) * skyKod φ α Q x v a b z i
    unfold skyKod
    rw [heq.fderiv_eq, hcomp.fderiv, hval]
    exact hcont.2.2.2.2 i j _ hcc0.2 _
  · intro b z i hz hi1 hi2
    rw [zpow_zero, one_mul]
    exact hglue false b z true b (z.1⁻¹, z.2) i
      ⟨Or.inr ⟨Bool.false_ne_true, hz, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩ hi1 hi2
  · intro a z i hz hi1 hi2
    rw [zpow_zero, one_mul]
    exact hglue a false z a true (z.1, z.2⁻¹) i
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Bool.false_ne_true, hz, rfl⟩⟩ hi1 hi2

end ProjectiveTwistorEinsteinGerms.Cards
