module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_family_short_contact_bundle_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_family_short_hausdorff_quotient_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_1_family_short_holomorphic_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_family_graph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_maximal_projected_leaf
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_hit_footprint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_frame_pointwise
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_twist_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hilbert_contact_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_tractor_bundle_core
import Mathlib.Tactic.Linarith

/-!
# Proof of `T_6_1_family_short_contact_bundle_atlas_v1` (Card 14, Block E-5)
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Topology Filter WithLp
open scoped BigOperators

theorem S_6_1_family_short_contact_bundle_atlas_v1_v1
    (haus : T_6_1_family_short_hausdorff_quotient_v1)
    (holoAtlas : T_6_1_family_short_holomorphic_atlas_v1)
    (familyGraph : T_4_2_short_family_graph)
    (maxLeaf : T_4_2_family_maximal_projected_leaf)
    (foot : T_4_2_short_hit_footprint)
    (basic : T_4_2_sky_basic)
    (sectionsExist : T_4_2_ray_frame_section)
    (frameAt : T_4_2_ray_frame_pointwise)
    (twist : T_4_2_ray_twist_section)
    (contact : T_4_2_hilbert_contact_core)
    (bundle : T_4_2_tractor_bundle_core) :
    T_6_1_family_short_contact_bundle_atlas_v1 := by
  classical
  intro ρ₀ R K T hR hRT hRρ
  let d := T / 32
  let C := 4 * ρ₀ / d ^ 2
  let δ := min (min d R) ((1 / 72) / (C + 1))
  obtain ⟨hδ, hδR, hC, hmargin, hGraph⟩ := familyGraph ρ₀ R K T hR hRT hRρ
  obtain ⟨rLeaf, hrLeaf, hLeaf⟩ := maxLeaf ρ₀ R K T hR hRT hRρ
  have hδT : δ ≤ T / 32 := (min_le_left _ _).trans (min_le_left _ _)
  let rQuot := min (δ / 11) rLeaf
  have hrQuot : 0 < rQuot := lt_min (by linarith) hrLeaf
  have hrQuot5 : rQuot ≤ δ / 5 := (min_le_left _ _).trans (by linarith)
  have hrQuotT : rQuot ≤ T / 32 := (min_le_left _ _).trans (by linarith)
  refine ⟨δ, C, rQuot, hδ, hδR, hC, hmargin, hrQuot, hrQuot5, hrQuotT, ?_, ?_⟩
  · intro g F γ hf c w hw
    obtain ⟨θ, h0, hd, hi, hG, hsub⟩ := hGraph g F γ hf c w hw
    exact ⟨θ, h0, hd, hi, hG, fun r hr => ⟨(hsub r hr).1, (hsub r hr).2.1⟩⟩
  · intro Λ g F γ P₀ hf hP₀ r hr hrr
    have hr11 : r ≤ δ / 11 := hrr.trans (min_le_left _ _)
    have hr5 : r ≤ δ / 5 := hrr.trans hrQuot5
    have hrLeaf' : r ≤ rLeaf := hrr.trans (min_le_right _ _)
    have hrR5 : r ≤ R / 5 := by linarith
    obtain ⟨hClosed, hOpenQ, hT2, hSkyEmb⟩ := haus ρ₀ R K T hR hRT hRρ g F γ hf r hr hr5
    obtain ⟨hPhysHit, hProjSky, hAtlasData⟩ := holoAtlas ρ₀ R K T hR hRT hRρ g F γ hf r hr hr11
    refine ⟨hClosed, hOpenQ, hT2, hSkyEmb, hLeaf g F γ hf r hr hrLeaf', ?_⟩
    let X := Quotient (Relation.EqvGen.setoid (shortFlowStep g γ r R K T))
    let _ : T2Space X := hT2
    let e := Equiv.refl (Bool × Bool)
    let φ := hitTransition F γ T R e
    obtain ⟨c, U, a, tr, charts, over, _⟩ := hAtlasData
    let O (A B : X) : Set (Fin 5 → ℂ) := {w | ∃ hw : w ∈ U A, a A ⟨w, hw⟩ ∈ range (a B)}
    let ψ (A B : X) := φ (c A) (c B)
    obtain ⟨⟨line, form, nonzero, sympl, scale⟩, _, _⟩ :=
      contact g F γ ρ₀ R K T R T _ e φ hf hR le_rfl hRT le_rfl tr
    obtain ⟨G, H, I, Y, _, _, hit⟩ :=
      bundle Λ g F γ P₀ ρ₀ R K T R T _ e φ hf hP₀ hR le_rfl hRT le_rfl tr
    have identity (A : X) (w : U A) : ψ A A w = w.val := ((over A A).2.2.2 w w rfl).1
    have transfer {A B : X} {w : Fin 5 → ℂ} (hw : w ∈ O A B) :
        ∃ (h : w ∈ U A) (k : ψ A B w ∈ U B), a A ⟨w, h⟩ = a B ⟨ψ A B w, k⟩ := by
      obtain ⟨h, z, hz⟩ := hw
      have eq : ψ A B w = z.val := ((over A B).2.2.2 ⟨w, h⟩ z hz.symm).1
      exact ⟨h, eq.symm ▸ z.property, hz.symm.trans (congrArg (a B) (Subtype.ext eq.symm))⟩
    refine ⟨c, U, a, fun A => ⟨(charts A).2.2.1, (charts A).2.2.2.1, (charts A).2.2.2.2⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro A B w z
      constructor
      · intro eq
        exact ⟨⟨w.property, z, eq.symm⟩, ((over A B).2.2.2 w z eq).1⟩
      · rintro ⟨hw, coords⟩
        obtain ⟨_, hz, he⟩ := transfer hw
        exact he.trans (congrArg (a B) (show (⟨ψ A B w.val, hz⟩ : U B) = z from Subtype.ext coords))
    · refine ⟨fun A => (charts A).2.1, fun A B => ⟨(over A B).1, fun w hw => hw.choose⟩, ?_,
        fun A B => (over A B).2.2.1, ?_, ?_, ?_, ?_⟩
      · intro A
        refine ⟨Set.Subset.antisymm (fun w hw => hw.choose) (fun w hw => ⟨hw, ⟨w, hw⟩, rfl⟩),
          fun w hw => identity A ⟨w, hw⟩⟩
      · intro A B w hw
        obtain ⟨h, k, eq⟩ := transfer hw
        exact ⟨k, ⟨w, h⟩, eq⟩
      · intro A B w hw
        obtain ⟨h, k, eq⟩ := transfer hw
        exact ((over B A).2.2.2 ⟨_, k⟩ ⟨w, h⟩ eq.symm).1
      · intro A B C w hw hz
        obtain ⟨h, k, eq⟩ := transfer hw
        obtain ⟨_, l, eq'⟩ := transfer hz
        exact ⟨⟨h, ⟨_, l⟩, (eq.trans eq').symm⟩,
          ((over A C).2.2.2 ⟨_, h⟩ ⟨_, l⟩ (eq.trans eq')).1.symm⟩
      · intro A B w hw z hz hlim
        obtain ⟨u, hu, huw, huz⟩ := hlim
        choose h k eq using fun n => transfer (hu n)
        have src : Tendsto (fun n => (⟨u n, h n⟩ : U A)) atTop (𝓝 (⟨w, hw⟩ : U A)) :=
          tendsto_subtype_rng.mpr huw
        have dst : Tendsto (fun n => (⟨ψ A B (u n), k n⟩ : U B)) atTop (𝓝 (⟨z, hz⟩ : U B)) :=
          tendsto_subtype_rng.mpr huz
        have e1 := (charts A).2.2.1.continuous.continuousAt.tendsto.comp src
        have e2 := (charts B).2.2.1.continuous.continuousAt.tendsto.comp dst
        have eql : a A ⟨w, hw⟩ = a B ⟨z, hz⟩ :=
          tendsto_nhds_unique (e1.congr fun n => eq n) e2
        exact ⟨⟨hw, ⟨z, hz⟩, eql.symm⟩, ((over A B).2.2.2 _ _ eql).1⟩
    · refine ⟨⟨fun A B => (line.1 (c A) (c B)).mono (over A B).2.1,
        fun A w hw => line.2.1 (c A) w ((charts A).1 hw), ?_⟩,
        fun A => (form (c A)).mono (charts A).1,
        fun A w hw => nonzero (c A) w ((charts A).1 hw),
        fun A w hw => sympl (c A) w ((charts A).1 hw),
        fun A B w hw => scale (c A) (c B) w ((over A B).2.1 hw)⟩
      intro A B C w hw hz
      exact line.2.2 (c A) (c B) (c C) w ((over A B).2.1 hw) ((over B C).2.1 hz)
    · exact ⟨fun A B i j => (G.1 (c A) (c B) i j).mono (over A B).2.1,
        fun A w hw => G.2.1 (c A) w ((charts A).1 hw),
        fun A B C w hw hz => G.2.2 (c A) (c B) (c C) w ((over A B).2.1 hw) ((over B C).2.1 hz)⟩
    · exact ⟨fun A i j => (H.1 (c A) i j).mono (charts A).1,
        fun A w hw => H.2.1 (c A) w ((charts A).1 hw),
        fun A B w hw => H.2.2 (c A) (c B) w ((over A B).2.1 hw)⟩
    · exact ⟨fun A => (I.1 (c A)).mono (charts A).1,
        fun A B w hw hA hB => I.2 (c A) (c B) w ((over A B).2.1 hw) ((charts A).1 hA) ((charts B).1 hB)⟩
    · exact ⟨fun A => ⟨((Y.1 (c A)).1).mono (charts A).1, ((Y.1 (c A)).2).mono (charts A).1⟩,
        fun A w hw => Y.2.1 (c A) w ((charts A).1 hw),
        fun A B w hw => Y.2.2 (c A) (c B) w ((over A B).2.1 hw)⟩
    · exact fun A B w hw => hit (c A) (c B) w ((over A B).2.1 hw)
    · intro x hx
      have hxR : ‖x‖ < R / 5 := ((pi_norm_le_iff_of_nonneg (norm_nonneg
        (toLp 2 x : EuclideanSpace ℂ Index))).2
          (PiLp.norm_apply_le (toLp 2 x : EuclideanSpace ℂ Index))).trans_lt (hx.trans_le hrR5)
      let Q := skyFamily F γ T R e
      obtain ⟨sections, holoF⟩ :=
        sectionsExist Λ g F γ P₀ ρ₀ R K T R T _ e φ hf hP₀ hR le_rfl hRT le_rfl tr x hxR
      obtain ⟨lineT, nonzeroT, translation⟩ :=
        twist Λ g F γ P₀ ρ₀ R K T R T _ e φ hf hP₀ hR le_rfl hRT le_rfl tr x hxR
      refine ⟨sections, lineT, nonzeroT, ?_⟩
      intro a₀ b z
      let q := Q x a₀ b z
      obtain ⟨P, hP, hi⟩ := hProjSky x hx a₀ b z
      have hqR : q.2 ∈ canonChart R q.1 :=
        ((basic g F γ ρ₀ R K T R T _ e φ hf hR le_rfl hRT le_rfl tr).2 x hxR).2.1 a₀ b z
      have small (c' : Bool × Bool) (y : Fin 5 → ℂ) (hy : y ∈ canonChart R c')
          (h : shortChartIncidence g F γ r R K T c' y (Quotient.mk _ P)) : y ∈ canonChart δ c' :=
        ⟨by linarith [foot g F γ ρ₀ R K T hf r c' y hy _ h], hy.2⟩
      refine ⟨P, hP, hi, ?_⟩
      intro A w hw
      have hwR : w.val ∈ canonChart R (c A) := (charts A).1 w.property
      have hinc : shortChartIncidence g F γ r R K T (c A) w.val (Quotient.mk _ P) :=
        ((charts A).2.2.2.2 w _).mp hw
      obtain ⟨s, t, hh⟩ := hPhysHit q.1 (c A) q.2 w.val (small _ _ hqR hi) (small _ _ hwR hinc) _ hi hinc
      have hmem : q.2 ∈ hitOverlap F γ T R q.1 (c A) := ⟨hqR, w.val, hwR, s, t, hh⟩
      obtain ⟨_, _, _, _, only⟩ := tr q.1 (c A) q.2 hmem
      have eq : atlasCoord φ q (c A) = w.val := ((only w.val s t hwR hh).1).symm
      obtain ⟨basis, coord, aff, _⟩ :=
        frameAt Λ g F γ P₀ ρ₀ R K T R T _ e φ hf hP₀ hR le_rfl hRT le_rfl tr x hxR a₀ b z (c A) hmem
      refine ⟨eq, basis, holoF a₀ b z (c A) hmem, ?_, ?_, ?_⟩
      · rwa [← eq]
      · rwa [← eq]
      · rw [← eq]
        exact translation a₀ b z (c A) hmem

end ProjectiveTwistorEinsteinGerms.Cards
