module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_b_ray_object_exists
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_canonical
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_incidence_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_bundle_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_normal_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_twist_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_rulings

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- The canonical ray geometry of `T_4_2_ray_canonical` (`ι = Bool × Bool`, `e = refl`) is an
object of `𝔖_Λ` recovering `g`: incidence and bundle data from the cores of the blocks SK and
TB; the reconstruction frame `skyFrame` with `A = trConnCLM`, `ιI = I`, `ξ = X`,
`Hm = trFormMatAt ∘ g` from `T_4_2_ray_frame_core` on the ball of radius `R/5` (at `x = 0` it gives
the trivialization of the central sky); regular normality and `rayMetric = g` from
`T_4_2_tractor_normal_core`; the twisted translation section from `T_4_2_ray_twist_section`; the
rulings from `T_4_2_ray_rulings`. -/
theorem S_4_2_b_ray_object_exists_v1 (hC : T_4_2_ray_canonical)
    (hI : T_4_2_sky_incidence_core) (hTB : T_4_2_tractor_bundle_core)
    (hN : T_4_2_tractor_normal_core) (hFr : T_4_2_ray_frame_core)
    (hTw : T_4_2_ray_twist_section) (hRu : T_4_2_ray_rulings) :
    T_4_2_b_ray_object_exists := by
  unfold T_4_2_b_ray_object_exists
  intro Λ g hE
  obtain ⟨F, γ, P, ρ₀, R, K, T, hD, hP, hcan⟩ := hC Λ g hE
  have hR : 0 < R := hD.1
  have h3R : 3 * R ≤ T := hD.2.1
  obtain ⟨hφ, hcr⟩ := hcan (Bool × Bool) (Equiv.refl _)
  have hWmem : {x : MPt | ‖x‖ < R / 5} ∈ 𝓝 (0 : MPt) :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds
      (by show ‖(0 : MPt)‖ < R / 5; rw [norm_zero]; linarith)
  have h0 : ‖(0 : MPt)‖ < R / 5 := by rw [norm_zero]; linarith
  have hg0 : g 0 = metric := hE.2.2.1
  have hFrx := hFr Λ g F γ P ρ₀ R K T R T (Bool × Bool) (Equiv.refl _)
    (hitTransition F γ T R (Equiv.refl _)) hD hP hR le_rfl h3R le_rfl hφ
  have hTwx := hTw Λ g F γ P ρ₀ R K T R T (Bool × Bool) (Equiv.refl _)
    (hitTransition F γ T R (Equiv.refl _)) hD hP hR le_rfl h3R le_rfl hφ
  obtain ⟨hB, hQF, hIs, hAff, -, hconst, -⟩ := hTB Λ g F γ P ρ₀ R K T R T (Bool × Bool)
    (Equiv.refl _) (hitTransition F γ T R (Equiv.refl _)) hD hP hR le_rfl h3R le_rfl hφ
  have hRux := hRu g F γ ρ₀ R K T R T (Bool × Bool) (Equiv.refl _)
    (hitTransition F γ T R (Equiv.refl _)) hD hR le_rfl h3R le_rfl hφ hg0
  have hNx := hN Λ g hE
  refine ⟨Bool × Bool, inferInstance, _, ?_, ?_, hcr⟩
  · dsimp only [IsRayObjectT]
    refine ⟨⟨hI g F γ ρ₀ R K T R T _ (Equiv.refl _) _ hD hR le_rfl h3R le_rfl hφ, hB, hQF, hIs,
      hAff, fun i y _ => (hconst i y).1, fun i y _ => (hconst i y).2,
      ⟨fun k => skyFrame F γ P T R (Equiv.refl _) (hitTransition F γ T R (Equiv.refl _)) 0 k,
        fun k => (hFrx 0 h0).1 k, fun a b z i hi => ((hFrx 0 h0).2.2.2 a b z i hi).1⟩, ?_⟩,
      ⟨skyFrame F γ P T R (Equiv.refl _) (hitTransition F γ T R (Equiv.refl _)), trConnCLM Λ g,
        fun _ => trI Λ, fun _ => trX, fun y => trFormMatAt (g y), ?_, ?_⟩, hRux.1, hRux.2⟩
    · filter_upwards [hWmem] with x hx
      obtain ⟨hsec, hnz, hmul⟩ := hTwx x hx
      exact ⟨_, hsec, hnz, hmul⟩
    · filter_upwards [hWmem, hNx] with x hx hnx
      exact ⟨hFrx x hx, hnx.1⟩
    · exact hNx.self_of_nhds.2.trans hg0
  · dsimp only [RayRecoversT]
    refine ⟨skyFrame F γ P T R (Equiv.refl _) (hitTransition F γ T R (Equiv.refl _)),
      trConnCLM Λ g, fun _ => trI Λ, fun _ => trX, fun y => trFormMatAt (g y), ?_, ?_⟩
    · filter_upwards [hWmem] with x hx
      exact hFrx x hx
    · filter_upwards [hNx] with x hx
      exact hx.2.symm

end ProjectiveTwistorEinsteinGerms.Cards
