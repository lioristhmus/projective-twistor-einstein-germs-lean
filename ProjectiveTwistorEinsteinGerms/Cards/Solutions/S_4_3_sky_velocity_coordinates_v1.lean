module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_velocity_coordinates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_kodaira_line_section
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_p1p1_section_O11
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_sky_coord_smooth
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Coefficients of a bilinear polynomial read from its values at four points. -/
def S_4_3_sky_velocity_coordinates_v1.cf (f : ℂ × ℂ → ℂ) : Fin 4 → ℂ :=
  ![f (0, 0), f (1, 0) - f (0, 0), f (0, 1) - f (0, 0), f (1, 1) - f (1, 0) - f (0, 1) + f (0, 0)]

theorem S_4_3_sky_velocity_coordinates_v1.cf_add (f g : ℂ × ℂ → ℂ) :
    S_4_3_sky_velocity_coordinates_v1.cf (f + g) =
      S_4_3_sky_velocity_coordinates_v1.cf f + S_4_3_sky_velocity_coordinates_v1.cf g := by
  funext k
  fin_cases k
  · simp [S_4_3_sky_velocity_coordinates_v1.cf]
  · simp [S_4_3_sky_velocity_coordinates_v1.cf]
    ring
  · simp [S_4_3_sky_velocity_coordinates_v1.cf]
    ring
  · simp [S_4_3_sky_velocity_coordinates_v1.cf]
    ring

theorem S_4_3_sky_velocity_coordinates_v1.cf_smul (t : ℂ) (f : ℂ × ℂ → ℂ) :
    S_4_3_sky_velocity_coordinates_v1.cf (t • f) = t • S_4_3_sky_velocity_coordinates_v1.cf f := by
  funext k
  fin_cases k
  · simp [S_4_3_sky_velocity_coordinates_v1.cf]
  · simp [S_4_3_sky_velocity_coordinates_v1.cf]
    ring
  · simp [S_4_3_sky_velocity_coordinates_v1.cf]
    ring
  · simp [S_4_3_sky_velocity_coordinates_v1.cf]
    ring

/-- For a bilinear polynomial the four read-off coefficients are its coefficients. -/
theorem S_4_3_sky_velocity_coordinates_v1.cf_eq (f : ℂ × ℂ → ℂ) (A B C D : ℂ)
    (hf : ∀ p : ℂ × ℂ, f p = A + B * p.1 + C * p.2 + D * (p.1 * p.2)) :
    S_4_3_sky_velocity_coordinates_v1.cf f 0 = A ∧ S_4_3_sky_velocity_coordinates_v1.cf f 1 = B ∧
      S_4_3_sky_velocity_coordinates_v1.cf f 2 = C ∧ S_4_3_sky_velocity_coordinates_v1.cf f 3 = D := by
  have h00 := hf (0, 0)
  have h10 := hf (1, 0)
  have h01 := hf (0, 1)
  have h11 := hf (1, 1)
  dsimp only at h00 h10 h01 h11
  refine ⟨?_, ?_, ?_, ?_⟩
  · show f (0, 0) = A
    linear_combination h00
  · show f (1, 0) - f (0, 0) = B
    linear_combination h10 - h00
  · show f (0, 1) - f (0, 0) = C
    linear_combination h01 - h00
  · show f (1, 1) - f (1, 0) - f (0, 1) + f (0, 0) = D
    linear_combination h11 - h10 - h01 + h00

/-- A bilinear polynomial with vanishing derivative at `p` satisfies the first-jet equations. -/
theorem S_4_3_sky_velocity_coordinates_v1.jet (P : ℂ × ℂ → ℂ) (A B C D : ℂ)
    (hP : ∀ z : ℂ × ℂ, P z = A + B * z.1 + C * z.2 + D * (z.1 * z.2)) (p : ℂ × ℂ)
    (hd : HasFDerivAt P (0 : ℂ × ℂ →L[ℂ] ℂ) p) : B + D * p.2 = 0 ∧ C + D * p.1 = 0 := by
  have hfst := hasFDerivAt_fst (𝕜 := ℂ) (p := p)
  have hsnd := hasFDerivAt_snd (𝕜 := ℂ) (p := p)
  have hpoly := (((hasFDerivAt_const (𝕜 := ℂ) A p).fun_add (hfst.const_mul B)).fun_add
    (hsnd.const_mul C)).fun_add ((hfst.mul hsnd).const_mul D)
  have hP' := hpoly.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => hP z)
  have hu := hP'.unique hd
  have h1 := congrArg (fun T : ℂ × ℂ →L[ℂ] ℂ => T (1, 0)) hu
  have h2 := congrArg (fun T : ℂ × ℂ →L[ℂ] ℂ => T (0, 1)) hu
  simp at h1 h2
  exact ⟨by linear_combination h1, by linear_combination h2⟩

/-- Divide the Kodaira section (`T_4_3_kodaira_line_section`) by a nowhere vanishing section of
`𝓛 ⊗ 𝒪(-1,-1)`, glue (`T_4_3_sky_glue`) to a section of `𝒪(1,1)` (`T_p1p1_section_O11`), and read
its coefficients from four values (linear in `v`). Injectivity is the Kodaira injectivity of
`IsSkyAt`; the jet equations come from the quotient rule at `p`. -/
theorem S_4_3_sky_velocity_coordinates_v1 (hLS : T_4_3_kodaira_line_section) (hglue : T_4_3_sky_glue)
    (hO11 : T_p1p1_section_O11) (hsm : T_4_3_sky_coord_smooth) : T_4_3_sky_velocity_coordinates := by
  intro ι U O φ α c Q hinc
  have hatlas : IsHoloAtlas 5 U O φ := hinc.1
  filter_upwards [hLS ι U O φ α c Q hinc, hsm ι U O φ α c Q hinc, hinc.2.2.2]
    with x hls hsmx hsky
  obtain ⟨s, hs, hsnz⟩ := hsky.2.2.2.1
  have hch : ∀ a b z, ∃ j, ∀ᶠ z' in nhds z, AtlasInChart O (Q x a b z') j := by
    intro a b z
    obtain ⟨j, hj, -⟩ := hsmx a b z
    exact ⟨j, ((continuous_const.prodMk continuous_id).tendsto z :
      Filter.Tendsto (fun z' : ℂ × ℂ => (x, z')) (nhds z) (nhds (x, z))).eventually hj⟩
  have hown : ∀ a b z, AtlasInChart O (Q x a b z) (Q x a b z).1 := by
    intro a b z
    obtain ⟨j, hj⟩ := hch a b z
    have hU : (Q x a b z).2 ∈ U (Q x a b z).1 := (hatlas.2.1 (Q x a b z).1 j).2 hj.self_of_nhds
    show (Q x a b z).2 ∈ O (Q x a b z).1 (Q x a b z).1
    rw [(hatlas.2.2.1 (Q x a b z).1).1]
    exact hU
  -- the quotient, glued
  have hF : ∀ v : MPt, ∃ F : Bool → Bool → ℂ × ℂ → ℂ, (∀ a b, Differentiable ℂ (F a b)) ∧
      ∀ a b z i, AtlasInChart O (Q x a b z) i →
        F a b z = skyKod φ α Q x v a b z i / s a b z i := by
    intro v
    have hσ := hls v
    refine hglue ι 5 O (Q x) ℂ (fun a b z i => skyKod φ α Q x v a b z i / s a b z i) ?_ ?_
    · intro a b z
      obtain ⟨j, hj⟩ := hch a b z
      refine ⟨j, hj, ?_⟩
      have h1 : DifferentiableAt ℂ (fun z' => skyKod φ α Q x v a b z' j) z :=
        (hσ.1 a b j).differentiableAt hj
      have h2 : DifferentiableAt ℂ (fun z' => s a b z' j) z := (hs.1 a b j).differentiableAt hj
      have hne : s a b z j ≠ 0 := hsnz a b z j hj.self_of_nhds
      exact (h1.fun_mul (h2.fun_inv hne)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z' => div_eq_mul_inv _ _)
    · intro a b z i j hi hj
      show skyKod φ α Q x v a b z i / s a b z i = skyKod φ α Q x v a b z j / s a b z j
      have hsj := hsnz a b z j hj
      have hc : c i j (atlasCoord φ (Q x a b z) i) ≠ 0 := by
        intro h0
        apply hsj
        rw [hs.2.1 a b z i j hi hj, h0, zero_mul]
      have ht : skyKod φ α Q x v a b z j =
          c i j (atlasCoord φ (Q x a b z) i) * skyKod φ α Q x v a b z i := hσ.2.1 a b z i j hi hj
      rw [ht, hs.2.1 a b z i j hi hj, mul_div_mul_left _ _ hc]
  choose F hFd hFq using hF
  -- the transitions of type (1, 1)
  have hrel1 : ∀ v (b : Bool) (p : ℂ × ℂ), p.1 ≠ 0 →
      F v false b p = p.1 * F v true b (p.1⁻¹, p.2) := by
    intro v b p hp
    have hsame := hsky.1 false b p true b (p.1⁻¹, p.2)
      ⟨Or.inr ⟨Bool.false_ne_true, hp, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
    have hi1 : AtlasInChart O (Q x false b p) (Q x true b (p.1⁻¹, p.2)).1 := hsame.1
    have hi2 := hown true b (p.1⁻¹, p.2)
    have ht : skyKod φ α Q x v false b p (Q x true b (p.1⁻¹, p.2)).1 =
        p.1 ^ (0 : ℤ) * skyKod φ α Q x v true b (p.1⁻¹, p.2) (Q x true b (p.1⁻¹, p.2)).1 :=
      (hls v).2.2.1 b p _ hp hi1 hi2
    rw [hFq v false b p _ hi1, hFq v true b (p.1⁻¹, p.2) _ hi2, ht,
      hs.2.2.1 b p _ hp hi1 hi2, zpow_zero, one_mul, zpow_neg_one, div_eq_mul_inv, mul_inv,
      inv_inv, div_eq_mul_inv]
    ring
  have hrel2 : ∀ v (a : Bool) (p : ℂ × ℂ), p.2 ≠ 0 →
      F v a false p = p.2 * F v a true (p.1, p.2⁻¹) := by
    intro v a p hp
    have hsame := hsky.1 a false p a true (p.1, p.2⁻¹)
      ⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨Bool.false_ne_true, hp, rfl⟩⟩
    have hi1 : AtlasInChart O (Q x a false p) (Q x a true (p.1, p.2⁻¹)).1 := hsame.1
    have hi2 := hown a true (p.1, p.2⁻¹)
    have ht : skyKod φ α Q x v a false p (Q x a true (p.1, p.2⁻¹)).1 =
        p.2 ^ (0 : ℤ) * skyKod φ α Q x v a true (p.1, p.2⁻¹) (Q x a true (p.1, p.2⁻¹)).1 :=
      (hls v).2.2.2 a p _ hp hi1 hi2
    rw [hFq v a false p _ hi1, hFq v a true (p.1, p.2⁻¹) _ hi2, ht,
      hs.2.2.2 a p _ hp hi1 hi2, zpow_zero, one_mul, zpow_neg_one, div_eq_mul_inv, mul_inv,
      inv_inv, div_eq_mul_inv]
    ring
  have hcoef := fun v => hO11 (F v) (hFd v) (hrel1 v) (hrel2 v)
  -- linearity in `v`
  have hlin : ∀ v w a b z, F (v + w) a b z = F v a b z + F w a b z := by
    intro v w a b z
    rw [hFq (v + w) a b z _ (hown a b z), hFq v a b z _ (hown a b z), hFq w a b z _ (hown a b z)]
    simp only [skyKod, map_add, add_div]
  have hsmul : ∀ (t : ℂ) v a b z, F (t • v) a b z = t * F v a b z := by
    intro t v a b z
    rw [hFq (t • v) a b z _ (hown a b z), hFq v a b z _ (hown a b z)]
    simp only [skyKod, map_smul, smul_eq_mul, mul_div_assoc]
  intro aa bb
  have hpoly (v : MPt) : ∃ A B C D : ℂ,
      (∀ p : ℂ × ℂ, F v aa bb p = A + B * p.1 + C * p.2 + D * (p.1 * p.2)) ∧
      (A = 0 → B = 0 → C = 0 → D = 0 → ∀ a b p, F v a b p = 0) := by
    obtain ⟨A,B,C,D,hf⟩ := hcoef v
    have hzero (hA : A = 0) (hB : B = 0) (hC : C = 0) (hD : D = 0)
        (a b : Bool) (p : ℂ × ℂ) : F v a b p = 0 := by
      obtain ⟨hf1,hf2,hf3,hf4⟩ := hf p
      cases a <;> cases b <;> simp_all only [zero_mul, zero_add]
    cases aa <;> cases bb
    · exact ⟨A,B,C,D,fun p => (hf p).1,hzero⟩
    · exact ⟨C,D,A,B,fun p => (hf p).2.2.1,fun hC hD hA hB => hzero hA hB hC hD⟩
    · exact ⟨B,A,D,C,fun p => (hf p).2.1,fun hB hA hD hC => hzero hA hB hC hD⟩
    · exact ⟨D,C,B,A,fun p => (hf p).2.2.2,fun hD hC hB hA => hzero hA hB hC hD⟩
  let Φ : MPt →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun v => S_4_3_sky_velocity_coordinates_v1.cf (F v aa bb)
      map_add' := fun v w => by
        show S_4_3_sky_velocity_coordinates_v1.cf (F (v + w) aa bb) =
          S_4_3_sky_velocity_coordinates_v1.cf (F v aa bb) + S_4_3_sky_velocity_coordinates_v1.cf (F w aa bb)
        rw [show F (v + w) aa bb = F v aa bb + F w aa bb from
          funext fun z => hlin v w aa bb z, S_4_3_sky_velocity_coordinates_v1.cf_add]
      map_smul' := fun t v => by
        show S_4_3_sky_velocity_coordinates_v1.cf (F (t • v) aa bb) =
          (RingHom.id ℂ) t • S_4_3_sky_velocity_coordinates_v1.cf (F v aa bb)
        rw [show F (t • v) aa bb = t • F v aa bb from
          funext fun z => hsmul t v aa bb z, S_4_3_sky_velocity_coordinates_v1.cf_smul]
        rfl }
  have hΦ : ∀ v, Φ v = S_4_3_sky_velocity_coordinates_v1.cf (F v aa bb) := fun v => rfl
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨A, B, C, D, hf,hzero⟩ := hpoly v
    obtain ⟨eA, eB, eC, eD⟩ := S_4_3_sky_velocity_coordinates_v1.cf_eq (F v aa bb) A B C D
      hf
    rw [hΦ] at hv
    have hA : A = 0 := by
      have h := congrFun hv 0
      rw [eA] at h
      exact h
    have hB : B = 0 := by
      have h := congrFun hv 1
      rw [eB] at h
      exact h
    have hC : C = 0 := by
      have h := congrFun hv 2
      rw [eC] at h
      exact h
    have hD : D = 0 := by
      have h := congrFun hv 3
      rw [eD] at h
      exact h
    have hF0 := hzero hA hB hC hD
    apply hsky.2.2.2.2.1 v
    intro a b z j hj
    have h := hFq v a b z j hj
    rw [hF0] at h
    exact (div_eq_zero_iff.1 h.symm).resolve_right (hsnz a b z j hj)
  refine ⟨Φ,hinj,?_⟩
  intro v p j hvne hjz hk0 hk1
  obtain ⟨A, B, C, D, hf,hzero⟩ := hpoly v
  obtain ⟨eA, eB, eC, eD⟩ := S_4_3_sky_velocity_coordinates_v1.cf_eq (F v aa bb) A B C D
    hf
  rw [hΦ, eB, eC, eD]
  have hpj : AtlasInChart O (Q x aa bb p) j := hjz.self_of_nhds
  have hσd : DifferentiableAt ℂ (fun z' => skyKod φ α Q x v aa bb z' j) p :=
    ((hls v).1 aa bb j).differentiableAt hjz
  have hsd : DifferentiableAt ℂ (fun z' => s aa bb z' j) p :=
    (hs.1 aa bb j).differentiableAt hjz
  have hne : s aa bb p j ≠ 0 := hsnz aa bb p j hpj
  have hfd0 : fderiv ℂ (fun z' => skyKod φ α Q x v aa bb z' j) p = 0 :=
    ContinuousLinearMap.ext fun w => hk1 w
  have hσ0 : HasFDerivAt (fun z' => skyKod φ α Q x v aa bb z' j)
      (0 : ℂ × ℂ →L[ℂ] ℂ) p := by
    have h := hσd.hasFDerivAt
    rw [hfd0] at h
    exact h
  have hprod := hσ0.mul (hsd.fun_inv hne).hasFDerivAt
  have hprod0 : HasFDerivAt (fun z' => skyKod φ α Q x v aa bb z' j * (s aa bb z' j)⁻¹)
      (0 : ℂ × ℂ →L[ℂ] ℂ) p :=
    hprod.congr_fderiv (by
      apply ContinuousLinearMap.ext
      intro w
      change skyKod φ α Q x v aa bb p j *
        (fderiv ℂ (fun z' => (s aa bb z' j)⁻¹) p w) + (s aa bb p j)⁻¹ * 0 = 0
      rw [hk0, zero_mul, mul_zero, add_zero])
  have hFP : HasFDerivAt (F v aa bb) (0 : ℂ × ℂ →L[ℂ] ℂ) p :=
    hprod0.congr_of_eventuallyEq (hjz.mono fun z hz => by
      rw [hFq v aa bb z j hz, div_eq_mul_inv])
  obtain ⟨j1, j2⟩ := S_4_3_sky_velocity_coordinates_v1.jet (F v aa bb) A B C D hf
    p hFP
  have hval : F v aa bb p = 0 := by
    rw [hFq v aa bb p j hpj, hk0, zero_div]
  rw [hf p] at hval
  have hD : D ≠ 0 := by
    intro hd
    have hb : B = 0 := by simpa [hd] using j1
    have hc : C = 0 := by simpa [hd] using j2
    have ha : A = 0 := by simpa [hd,hb,hc] using hval
    apply hvne
    apply hinj
    rw [map_zero,hΦ]
    funext k
    fin_cases k
    · exact eA.trans ha
    · exact eB.trans hb
    · exact eC.trans hc
    · exact eD.trans hd
  refine ⟨hD,(eq_div_iff hD).mpr ?_,(eq_div_iff hD).mpr ?_⟩
  · linear_combination j2
  · linear_combination j1

end ProjectiveTwistorEinsteinGerms.Cards
