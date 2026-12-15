module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_quantization_parents_v5

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- The native chart selection of H.3 for any prescribed relative incidence.
Only geometric regularity and separation of the four marked images are
used. The ten-dimensional auxiliary normalization is not imposed on the sky. -/
def T_h_3_prescribed_native_chart_selection_v6 : Prop :=
  ∀ {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (s : RelativeContactSeed D ι) (Q : D × MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    (
      Q 0 = s.sky ∧
      (∀ᶠ ρ in 𝓝 (0 : D), IsSkyIncidence (s.U ρ) (s.O ρ) (s.phi ρ) (s.alpha ρ)
        (s.c ρ) (fun x => Q (ρ,x))) ∧
      (∀ᶠ t in 𝓝 (0 : D × MPt), t.1 ∈ s.V ∧
        IsSkyAt (s.O t.1) (s.phi t.1) (s.alpha t.1) (s.c t.1) (fun x => Q (t.1,x)) t.2 ∧
        (let N := fun (v : MPt) a b (z : ℂ × ℂ) i =>
            (skyTangentRange (s.phi t.1) (Q t) a b z i).mkQ
              (fderiv ℂ (fun y => atlasCoord (s.phi t.1) (Q (t.1,y) a b z) i) t.2 v);
          (∀ v, IsSkyNormalSection (s.O t.1) (s.phi t.1) (Q t) (N v)) ∧
          (∀ n, IsSkyNormalSection (s.O t.1) (s.phi t.1) (Q t) n →
            ∃! v, ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i → n a b z i = N v a b z i) ∧
          ∃ μ, IsSkyLineSection (s.O t.1) (s.phi t.1) (s.c t.1) (Q t) (-1) (-1) μ ∧ SkyNowhereZero (s.O t.1) (Q t) μ ∧
          ∃ L : RawCentralBilinear ≃ₗ[ℂ] MPt,
            (∀ v : RawCentralBilinear, (∀ w, rawCentralPolar v w = 0) → v = 0) ∧
            (∀ v : RawCentralBilinear, v 0 * v 3 = v 1 * v 2 ↔
              ∃ a b z, ∃ k : ℂ, v = k • rawBilinearKernelGen a b z) ∧
            ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i →
              (∀ v, skyKod (s.phi t.1) (s.alpha t.1) (fun x => Q (t.1,x)) t.2 (L v) a b z i = μ a b z i * rawBilinearValue a b v z) ∧
              (∃ R : ((Fin 5 → ℂ) ⧸ skyTangentRange (s.phi t.1) (Q t) a b z i) ≃ₗ[ℂ] (Fin 3 → ℂ),
                ∀ v, R (N (L v) a b z i) = rawBilinearJet a b z v) ∧
              Function.Surjective (rawBilinearJet a b z) ∧ rawBilinearKernelGen a b z ≠ 0 ∧
              ∀ v, N (L v) a b z i = 0 ↔ v = rawBilinearLeading a b v • rawBilinearKernelGen a b z) ∧
        ∀ a b z i, AtlasInChart (s.O t.1) (Q t a b z) i →
          s.HolAt Q a b t z i ∧
          let f := fun p : (D × MPt) × (ℂ × ℂ) => atlasCoord (s.phi p.1.1) (Q p.1 a b p.2) i
          let d := fderiv ℂ (fun p : MPt × (ℂ × ℂ) => f ((t.1,p.1),p.2)) (t.2,z)
          let derivFamily := fderiv ℂ (fun p : (D × MPt) × (ℂ × ℂ) => (p.1.1,f p)) (t,z)
          Function.Surjective d ∧ Function.Surjective derivFamily ∧
          Module.finrank ℂ (LinearMap.ker d.toLinearMap) = 1 ∧
          Module.finrank ℂ (LinearMap.ker derivFamily.toLinearMap) = 1) ∧
      let grid : Fin 4 → ℂ × ℂ := ![(0,0),(1,0),(0,1),(1,1)]
      (∀ᶠ t in 𝓝 (0 : (D × MPt) × MPt),
        (∀ j, ∃ a b z, AtlasSame (s.O t.1.1) (s.phi t.1.1)
          (Q t.1 false false (grid j)) (Q (t.1.1,t.2) a b z)) → t.1.2 = t.2)) →
    ∀ (Ω : Set D) (L : D → ℂ) (S : D → RawCentralContactSeed ι)
      (A : ∀ b, H3InitialSimpleV4 (S b))
      (τ : D → ι → ι → MPt → Bool → Bool → ℂ × ℂ → ℂ)
      (c : D → ι → ι → MPt → ℂ) (lift : D → MPt → Bool → Bool → ℂ × ℂ → ι → ℂ),
    IsOpen Ω → 0 ∈ Ω → Ω ⊆ s.V →
    (∀ b ∈ Ω, (S b).U = s.U b ∧ (S b).O = s.O b ∧ (S b).phi = s.phi b ∧
      (S b).alpha = s.alpha b ∧ (S b).c = s.c b ∧ Q (b,0) = (S b).sky) →
    (∀ b ∈ Ω, (A b).Valid ∧
      (∀ i j, τ b i j 0 = (A b).rootTrans i j) ∧
      (∀ i j, c b i j 0 = (A b).baseCanonFactor i j)) →
    let J := fun b => (A b).along (fun x => Q (b,x)) (τ b) (c b)
    let O₀ := fun b => { J b with tau := lift b }
    let O := fun b => O₀ (Ω.indicator id b)
    ∀ (P : Set (D × MPt)), IsOpen P → 0 ∈ P → (∀ p ∈ P, p.1 ∈ Ω) →
      (∀ i, ∀ b ∈ Ω, ∀ᶠ b' in 𝓝 b, (O b').modPatch i = (O b).modPatch i) →
      (∀ b, (b,(0 : MPt)) ∈ P → IsH3PointAlgebroidV4 (L b) (O b)) →
      let Native := fun (i : ι) (dom : Set ((D × MPt) × H3ModQ))
          (straight straightInv : (D × MPt) → F1ZSym → F1ZSym) =>
        ∃ (b : D) (q₀ : H3ModQ) (Ω_in : Set (D × MPt)) (U_parent : Set F1PhasePt)
          (Ω' : Set ((D × MPt))) (rV rZ rTh : ℝ) (U_src U_rev : Set F1PhasePt)
          (phi_st phiInv_st : (D × MPt) → F1PhasePt → F1PhasePt),
        let p₀ := (b,(0 : MPt))
        let σ₀ := (O b).modPatch i
        IsOpen Ω_in ∧ Ω_in ⊆ P ∧ IsOpen U_parent ∧ f1IsConic U_parent ∧
        (∀ p ∈ Ω_in, U_parent ⊆ (O p.1).UOp i) ∧
        let V_mod := Metric.ball q₀ rV
        let T_mod := h3Tube V_mod rZ rTh
        dom = Ω' ×ˢ V_mod ∧ IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω_in ∧
        (∀ p ∈ Ω', (O p.1).modPatch i = σ₀) ∧
        0 < rV ∧ (∀ p ∈ Ω', ∀ q ∈ V_mod,
          AtlasInChart (O p.1).OY ((O p.1).Q p.2 σ₀.1 σ₀.2 (q 0,q 1)) i) ∧
        0 < rZ ∧ 0 < rTh ∧
        (∀ p ∈ Ω', U_src ⊆ (O p.1).UOp i) ∧
        IsOpen U_src ∧ f1IsConic U_src ∧ U_src ⊆ U_parent ∧
        IsOpen U_rev ∧ f1IsConic U_rev ∧ U_rev ⊆ U_src ∧
        AnalyticOnNhd ℂ (fun x : (D × MPt) × F1PhasePt => phi_st x.1 x.2) (Ω' ×ˢ T_mod) ∧
        AnalyticOnNhd ℂ (fun x : (D × MPt) × F1PhasePt => phiInv_st x.1 x.2) (Ω' ×ˢ U_rev) ∧
        (∀ p ∈ Ω',
          let U_st_p := U_rev ∩ phiInv_st p ⁻¹' T_mod
          Set.MapsTo (phi_st p) T_mod U_rev ∧
          (∀ pt ∈ T_mod, phiInv_st p (phi_st p pt) = pt) ∧
          (∀ z ∈ U_rev, phi_st p (phiInv_st p z) = z) ∧
          (∀ pt ∈ T_mod, ∀ c' : ℂ, c' ≠ 0 →
            phi_st p (pt.1, c' • pt.2) = ((phi_st p pt).1, c' • (phi_st p pt).2)) ∧
          (∀ z ∈ U_rev, ∀ c' : ℂ, c' ≠ 0 →
            phiInv_st p (z.1, c' • z.2) = ((phiInv_st p z).1, c' • (phiInv_st p z).2)) ∧
          (∀ pt ∈ T_mod, ∀ v : F1PhasePt,
            ∑ a : Fin 3, (phi_st p pt).2 a * (fderiv ℂ (phi_st p) pt v).1 a =
              ∑ a : Fin 3, pt.2 a * v.1 a) ∧
          (∀ pt ∈ T_mod ∩ h3Lambda0Set,
            let q2 : ℂ × ℂ := (h3BaseQ pt 0, h3BaseQ pt 1)
            ∃ t' : ℂ, t' ≠ 0 ∧
              phi_st p pt = f1ContactToPhase
                (atlasCoord (O p.1).phiY
                  ((O p.1).Q p.2 ((O p.1).modPatch i).1 ((O p.1).modPatch i).2 q2) i) t') ∧
          f1IsSheafLocalOpMap ((O p.1).UOp i) T_mod (straight p) (phi_st p) ∧
          f1IsSheafLocalOpMap T_mod U_st_p (straightInv p) (phiInv_st p) ∧
          (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_st_p →
            ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv p (straight p P)) P) ∧
          (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ T_mod →
            ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight p (straightInv p Q)) Q)) ∧
        (∀ B : Set (D × MPt), IsOpen B → B ⊆ Ω' → ∀ (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : (D × MPt) → F1ZSym),
          IsOpen V_src → f1IsConic V_src → (∀ p ∈ B, V_src ⊆ (O p.1).UOp i) →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ T_mod →
          (∀ p ∈ B, Set.MapsTo (phi_st p) V_tgt V_src) →
          f4FamilyIsAnalytic m B V_src P →
          f4FamilyIsAnalytic m B V_tgt (fun p => straight p (P p))) ∧
        (∀ B : Set (D × MPt), IsOpen B → B ⊆ Ω' → ∀ (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (Q : (D × MPt) → F1ZSym),
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ T_mod →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev →
          (∀ p ∈ B, Set.MapsTo (phiInv_st p) V_rev V_tgt) →
          f4FamilyIsAnalytic m B V_tgt Q →
          f4FamilyIsAnalytic m B V_rev (fun p => straightInv p (Q p)))
        ∧ ∃ (F G : (D × MPt) → P9Pt → P9Pt) (c d : (D × MPt) → P9Pt → ℂ),
          let contact := fun (A H : (D × MPt) → P9Pt → P9Pt) (m : (D × MPt) → P9Pt → ℂ)
              (p : D × MPt) (y : P9Pt) =>
            (∀ᶠ t : (D × MPt) × P9Pt in 𝓝 (p,y),
              AnalyticAt ℂ (fun z : (D × MPt) × P9Pt => A z.1 z.2) t ∧
              AnalyticAt ℂ (fun z : (D × MPt) × P9Pt => m z.1 z.2) t ∧
              m t.1 t.2 ≠ 0 ∧ H t.1 (A t.1 t.2) = t.2 ∧
              ∀ v, p81ContactForm (A t.1 t.2) (fderiv ℂ (A t.1) t.2 v) =
                m t.1 t.2 * p81ContactForm t.2 v) ∧
            (∀ᶠ t : (D × MPt) × P9Pt in 𝓝 (p,A p y),
              AnalyticAt ℂ (fun z : (D × MPt) × P9Pt => H z.1 z.2) t ∧ A t.1 (H t.1 t.2) = t.2)
          (∀ p, phi_st p = f1ContactSymplect (F p) (c p) ∧
            phiInv_st p = f1ContactSymplect (G p) (d p) ∧ ∀ y, d p y = (c p (G p y))⁻¹) ∧
          ∀ p ∈ Ω',
            (∀ z ∈ T_mod, contact F G c p (f1PhaseToContact z)) ∧
            (∀ z ∈ U_rev, contact G F d p (f1PhaseToContact z))
      ∃ V : Set D, IsOpen V ∧ 0 ∈ V ∧
        ∃ (γ : Type) (lab : γ → ι) (N : γ → H3JointVertexV5 (D × MPt)),
          (∀ j, H3VertexRealizesV5 O (lab j) (N j) ∧
            Native (lab j) ((N j).W ×ˢ (N j).V) (N j).up (N j).down) ∧
          ∀ b ∈ V, ∀ i, ∀ u : H3ModQ, ((u 0,u 1), (1 : ℂ)) ∈ (O b).modDom 0 i →
            ∃ j, lab j = i ∧ (b,(0 : MPt)) ∈ (N j).W ∧ u ∈ (N j).V

end ProjectiveTwistorEinsteinGerms.Cards
end
