module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_qfiber_span
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_smooth
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_O11_jet_span
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_coeff
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- At every point `p` of the north chart of `Q_x`, a nonzero `q`-fiber direction `(v, w)`
exists (`6 > 5`), with `v ≠ 0` (the sky is embedded); its Kodaira function vanishes to first
order at `p` (`T_4_3_kodaira_jet`), so `Φ v ≠ 0` satisfies the jet equations at `p`
(`T_4_3_kodaira_coeff`). These span `ℂ⁴` (`T_p1p1_O11_jet_span`), and `Φ` is an isomorphism. -/
theorem S_4_3_qfiber_span_v1 (h₁ : T_4_3_sky_coord_smooth) (h₃ : T_4_3_kodaira_jet)
    (h₄ : T_p1p1_O11_jet_span) (h₆ : T_4_3_kodaira_coeff) : T_4_3_qfiber_span := by
  intro ι U O φ α c Q hinc
  have hatlas : IsHoloAtlas 5 U O φ := hinc.1
  have hcont : IsHoloContact U O φ α c := hinc.2.1
  filter_upwards [h₁ ι U O φ α c Q hinc, h₆ ι U O φ α c Q hinc, hinc.2.2.2,
    hinc.2.2.2.eventually_nhds] with x hsm hco hsky hskyn
  obtain ⟨Φ, hΦi, hΦ⟩ := hco
  set Sx : Set MPt := {v : MPt | ∃ (a b : Bool) (z : ℂ × ℂ) (i : ι) (w : ℂ × ℂ),
    (∀ᶠ p in nhds (x, z), AtlasInChart O (Q p.1 a b p.2) i) ∧
    DifferentiableAt ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) i) (x, z) ∧
    fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) i) (x, z) (v, w) = 0}
  have hpt : ∀ p : ℂ × ℂ, ∃ v ∈ Sx, v ≠ 0 ∧
      Φ v 0 + Φ v 1 * p.1 + Φ v 2 * p.2 + Φ v 3 * (p.1 * p.2) = 0 ∧
        Φ v 1 + Φ v 3 * p.2 = 0 ∧ Φ v 2 + Φ v 3 * p.1 = 0 := by
    intro p
    obtain ⟨j, hjev, hjC2⟩ := hsm false false p
    have hin : AtlasInChart O (Q x false false p) j := hjev.self_of_nhds
    have hqd : DifferentiableAt ℂ
        (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 false false y.2) j) (x, p) :=
      hjC2.differentiableAt (by simp)
    have dz : ∀ (y : MPt) (z w : ℂ × ℂ), DifferentiableAt ℂ
        (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 false false y.2) j) (y, z) →
        fderiv ℂ (fun z' => atlasCoord φ (Q y false false z') j) z w =
          fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 false false y.2) j) (y, z)
            (0, w) := by
      intro y z w hq
      have h : HasFDerivAt (fun z' => atlasCoord φ (Q y false false z') j)
          ((fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 false false y.2) j)
            (y, z)).comp (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ))) z :=
        hq.hasFDerivAt.comp z (hasFDerivAt_prodMk_right y z)
      rw [h.fderiv]
      rfl
    -- a nonzero kernel vector
    have hdim : Module.finrank ℂ (Fin 5 → ℂ) < Module.finrank ℂ (MPt × (ℂ × ℂ)) := by
      simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card]
    obtain ⟨vw, hvw, hne⟩ := Submodule.ne_bot_iff _ |>.1
      (LinearMap.ker_ne_bot_of_finrank_lt (f := (fderiv ℂ
        (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 false false y.2) j) (x, p)).toLinearMap)
        hdim)
    obtain ⟨v, w⟩ := vw
    have hker : fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 false false y.2) j)
        (x, p) (v, w) = 0 := LinearMap.mem_ker.1 hvw
    have hv : v ≠ 0 := by
      intro hv0
      apply hne
      have hw : w = 0 := by
        apply hsky.2.1.2 false false p j hin
        rw [dz x p w hqd, map_zero]
        rw [hv0] at hker
        exact hker
      rw [hv0, hw, Prod.mk_zero_zero]
    -- the Kodaira function vanishes to first order
    have hcU : atlasCoord φ (Q x false false p) j ∈ U j :=
      (hatlas.2.1 j (Q x false false p).1).2
        (hatlas.2.2.2.2.1 (Q x false false p).1 j hin)
    have hαd : DifferentiableAt ℂ (α j) (atlasCoord φ (Q x false false p) j) :=
      (hcont.2.1 j).differentiableAt ((hatlas.1 j).mem_nhds hcU)
    have hleg : ∀ᶠ p' in nhds (x, p), ∀ w' : ℂ × ℂ,
        α j (atlasCoord φ (Q p'.1 false false p'.2) j)
          (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 false false y.2) j) p'
            (0, w')) = 0 := by
      have hfst := (continuousAt_fst (p := (x, p)) :
        Filter.Tendsto Prod.fst (nhds (x, p)) (nhds x)).eventually hskyn
      filter_upwards [hjev, hfst, hjC2.eventually (by simp)] with p' hp1 hp2 hp3
      obtain ⟨y', z''⟩ := p'
      intro w'
      have hd : DifferentiableAt ℂ
          (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 false false y.2) j) (y', z'') :=
        hp3.differentiableAt (by simp)
      rw [← dz y' z'' w' hd]
      exact hp2.2.2.1 false false z'' j hp1 w'
    obtain ⟨hk0, hk1⟩ := h₃ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 false false y.2) j)
      (α j) x p v w hjC2 hαd hleg hker
    have hjz : ∀ᶠ z' in nhds p, AtlasInChart O (Q x false false z') j :=
      ((continuous_const.prodMk continuous_id).tendsto p :
        Filter.Tendsto (fun z' : ℂ × ℂ => (x, z')) (nhds p) (nhds (x, p))).eventually hjev
    obtain ⟨e0, e1, e2⟩ := hΦ v p j hjz hk0 hk1
    refine ⟨v, ⟨false, false, p, j, w, hjev, hqd, hker⟩, hv, e0, e1, e2⟩
  have hspan := h₄ (Φ '' Sx) fun p => by
    obtain ⟨v, hvS, hv, e0, e1, e2⟩ := hpt p
    refine ⟨Φ v, ⟨v, hvS, rfl⟩, fun h0 => hv (hΦi (by rw [h0, map_zero])), e0, e1, e2⟩
  refine Submodule.eq_top_iff'.2 fun y => ?_
  have hmap : Submodule.map Φ (Submodule.span ℂ Sx) = ⊤ := by
    rw [Submodule.map_span, hspan]
  have hy : Φ y ∈ Submodule.map Φ (Submodule.span ℂ Sx) := by
    rw [hmap]
    trivial
  obtain ⟨y', hy', hyy⟩ := hy
  rw [← hΦi hyy]
  exact hy'

end ProjectiveTwistorEinsteinGerms.Cards
