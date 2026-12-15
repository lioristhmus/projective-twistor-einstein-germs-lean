module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fiber_velocity_inverse
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_velocity_coordinates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_jet
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter

theorem S_4_3_fiber_velocity_inverse_v1 (hc : T_4_3_sky_velocity_coordinates)
    (h₃ : T_4_3_kodaira_jet) : T_4_3_fiber_velocity_inverse := by
  intro ι U O φ α c Q hinc
  have hatlas : IsHoloAtlas 5 U O φ := hinc.1
  have hcont : IsHoloContact U O φ α c := hinc.2.1
  filter_upwards [hc ι U O φ α c Q hinc,hinc.2.2.2.eventually_nhds] with x hco hskyn
  intro a b
  obtain ⟨Φ,hΦi,hΦ⟩ := hco a b
  refine ⟨Φ,hΦi,?_⟩
  intro p j
  dsimp only
  intro hjev hjC2 v w hv hker
  have hin := hjev.self_of_nhds
  have dz : ∀ (y : MPt) (z w : ℂ × ℂ), DifferentiableAt ℂ
      (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j) (y, z) →
      fderiv ℂ (fun z' => atlasCoord φ (Q y a b z') j) z w =
        fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j) (y, z)
          (0, w) := by
    intro y z w hq
    have h : HasFDerivAt (fun z' => atlasCoord φ (Q y a b z') j)
        ((fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j)
          (y, z)).comp (ContinuousLinearMap.inr ℂ MPt (ℂ × ℂ))) z :=
      hq.hasFDerivAt.comp z (hasFDerivAt_prodMk_right y z)
    rw [h.fderiv]
    rfl
  have hcU : atlasCoord φ (Q x a b p) j ∈ U j :=
    (hatlas.2.1 j (Q x a b p).1).2
      (hatlas.2.2.2.2.1 (Q x a b p).1 j hin)
  have hαd : DifferentiableAt ℂ (α j) (atlasCoord φ (Q x a b p) j) :=
    (hcont.2.1 j).differentiableAt ((hatlas.1 j).mem_nhds hcU)
  have hleg : ∀ᶠ p' in nhds (x, p), ∀ w' : ℂ × ℂ,
      α j (atlasCoord φ (Q p'.1 a b p'.2) j)
        (fderiv ℂ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j) p'
          (0, w')) = 0 := by
    have hfst := (continuousAt_fst (p := (x, p)) :
      Filter.Tendsto Prod.fst (nhds (x, p)) (nhds x)).eventually hskyn
    filter_upwards [hjev, hfst, hjC2.eventually (by simp)] with p' hp1 hp2 hp3
    obtain ⟨y', z''⟩ := p'
    intro w'
    have hd : DifferentiableAt ℂ
        (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j) (y', z'') :=
      hp3.differentiableAt (by simp)
    rw [← dz y' z'' w' hd]
    exact hp2.2.2.1 a b z'' j hp1 w'
  obtain ⟨hk0, hk1⟩ := h₃ (fun y : MPt × (ℂ × ℂ) => atlasCoord φ (Q y.1 a b y.2) j)
    (α j) x p v w hjC2 hαd hleg hker
  have hjz : ∀ᶠ z' in nhds p, AtlasInChart O (Q x a b z') j :=
    ((continuous_const.prodMk continuous_id).tendsto p :
      Filter.Tendsto (fun z' : ℂ × ℂ => (x, z')) (nhds p) (nhds (x, p))).eventually hjev
  exact hΦ v p j hv hjz hk0 hk1

end ProjectiveTwistorEinsteinGerms.Cards
