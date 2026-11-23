import Feit.C2RegularUpperModelR40
import Feit.CoverTwoG24FixedOriginalR37
import Feit.OuterSemidirectCentralizerR38
import Lean

/-! The selected lower line yields the SAME upper/lower matched pair.
The upper field bound follows from the actual K-model, and the centralizer
scalar follows from the original central character. The original character
field, field-automorphism invariance and Whittaker multiplicity stay explicit. -/
noncomputable section
namespace Feit.C2RegularMatchedR40
open CyclicAutomorphismAmbient

variable {N : Type} [Group N] [Finite N]
    (gamma : MulAut N) (rho : OrdinaryIrreducibleCharacter N)
local notation "E" => Ambient gamma
local notation "T" => normal gamma
local notation "rhoN" => OrdinaryIrreducibleCharacter.pullbackOfEquiv rho (MulEquiv.symm (normalEquiv gamma))

set_option maxHeartbeats 800000 in
/-- The actual selected line and its induced model give one matched pair. -/
theorem exists_same_pair
    (H : Subgroup E) (Y : H →* ℂˣ)
    (alpha : OrdinaryIrreducibleCharacter (T ⊓ H : Subgroup E))
    (geo : MatchedPairGeometry T H)
    (hY : ∀ m : (T ⊓ H : Subgroup E),
      alpha.character m = (Y ⟨m.val, m.property.2⟩ : ℂ))
    (hYfield : characterField (fun h => (Y h : ℂ)) = alpha.field)
    (hYcentral : ∀ z : Subgroup.center N, ∃ h : H,
      (h : E) = SemidirectProduct.inl (z : N) ∧ Y h = rho.centralCharacter z)
    (houter : ∀ q : Subgroup.zpowers gamma,
      q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1)
    (hfield : rho.field ≤ alpha.field)
    (hinv : ∀ n : N, rho.character (gamma n) = rho.character n)
    (hmult : characterInnerProduct ((rhoN).character)
      (inducedCharacterFunction (H.subgroupOf T)
        (fun c => (Y ⟨((c : T) : E), c.property⟩ : ℂ))) = 1)
    (hB : BrauerRealisationInput E) :
    ∃ P : CyclotomicMatchedPairData T H rhoN (conjugationImage T),
      P.alpha = alpha ∧ P.lowerDimension = 1 ∧
      (∀ n : N, (P.upper.character (SemidirectProduct.inl n) : ℂ) = rho.character n) ∧
      (∀ h : H, (P.lower.character h : ℂ) = (Y h : ℂ)) := by
  classical
  letI : Fintype E := Fintype.ofFinite E
  have hrho : Irr.ofOrdinary rhoN = normalCharacter gamma (Irr.ofOrdinary rho) := by
    apply Irr.ext
    intro t
    exact (normalCharacter_apply gamma (Irr.ofOrdinary rho) t).symm
  have hfieldN : (Irr.ofOrdinary rhoN).field ≤ alpha.field := by
    change (rhoN).field ≤ alpha.field
    exact (rho.pullback_field (normalEquiv gamma).symm.toMonoidHom
      (normalEquiv gamma).symm.surjective).le.trans hfield
  have hinvN (a : E) (t : T) :
      (Irr.ofOrdinary rhoN) (conjugationAction T a t) = (Irr.ofOrdinary rhoN) t := by
    rw [hrho]
    exact normalCharacter_invariant gamma (Irr.ofOrdinary rho) hinv a t
  have hupper : ∃ X : OrdinaryIrreducibleCharacter E,
      (∀ t : T, X.character (t : E) = (rhoN).character t) ∧
      (∀ n : N, X.character (SemidirectProduct.inl n) = rho.character n) ∧
      (X.degree : ℂ) = (rho.degree : ℂ) ∧
      X.field ≤ alpha.field := by
    obtain ⟨d, R, _, hR, hRnormal⟩ :=
      C2RegularUpperModelR40.exists_upper_model T H alpha.field (Irr.ofOrdinary rhoN)
        hfieldN Y hYfield.le geo.factor hinvN hmult
    let X : OrdinaryIrreducibleCharacter E :=
      OrdinaryIrreducibleCharacter.mk (G := E) d
        (coordinateScalarExtension (K := alpha.field) (L := ℂ)
          (G := E) (m := Fin d) alpha.field.subtype R) hR
    have hX (t : T) : X.character (t : E) = (rhoN).character t := hRnormal t
    have hXoriginal (n : N) : X.character (SemidirectProduct.inl n) = rho.character n := by
      have ht := hX (normalEquiv gamma n)
      change X.character (SemidirectProduct.inl n) =
        rho.character ((normalEquiv gamma).symm (normalEquiv gamma n)) at ht
      simpa only [MulEquiv.symm_apply_apply] using ht
    have hdegree : (X.degree : ℂ) = (rho.degree : ℂ) := by
      have h := hXoriginal 1
      simpa only [map_one, X.character_one, rho.character_one] using h
    have hXfield : X.field ≤ alpha.field := by
      apply characterField_le_iff.mpr
      intro g
      change (coordinateScalarExtension alpha.field.subtype R).character g ∈ alpha.field
      rw [coordinateScalarExtension_character]
      exact (R.character g).property
    exact ⟨X, hX, hXoriginal, hdegree, hXfield⟩
  obtain ⟨X, hX, hXoriginal, hdegree, hXfield⟩ := hupper
  have hnormal : T = (SemidirectProduct.inl : N →* E).range :=
    SemidirectProduct.range_inl_eq_ker_rightHom.symm
  have hscalar (c : Subgroup.centralizer (T : Set E)) :
      X.character c.val / (X.degree : ℂ) =
        (Y ⟨c.val, geo.centralizer_le c.property⟩ : ℂ) := by
    have hc : c.val ∈ (Subgroup.center N).map (SemidirectProduct.inl : N →* E) := by
      rw [← OuterSemidirectCentralizerR38.centralizer_normal
        (Subgroup.zpowers gamma).subtype houter, ← hnormal]
      exact c.property
    obtain ⟨z, hz, hzc⟩ := hc
    obtain ⟨h, hh, hYh⟩ := hYcentral ⟨z, hz⟩
    have hch : (⟨c.val, geo.centralizer_le c.property⟩ : H) = h :=
      Subtype.ext (hzc.symm.trans hh.symm)
    rw [hch, hYh, ← hzc, hXoriginal, hdegree]
    exact (rho.centralCharacter_coe_eq_character_div_degree ⟨z, hz⟩).symm
  have hfixed (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (hsigma : FixesFieldInCyclotomicClosure alpha.field sigma) :
      LinearCharacterGalois.coefficient sigma Y = Y := by
    apply MonoidHom.ext
    intro h
    apply Units.ext
    rw [LinearCharacterGalois.coefficient_coe]
    have hf := hsigma (LinearCharacterGalois.closure Y h) (by
      rw [LinearCharacterGalois.closure_coe]
      exact hYfield.le (mem_characterField _ h))
    rw [hf, LinearCharacterGalois.closure_coe]
  have hpair : ∃ P : CyclotomicMatchedPairData T H rhoN (conjugationImage T),
      P.alpha = alpha ∧ P.lowerDimension = 1 ∧
      (∀ g : E, (P.upper.character g : ℂ) = X.character g) ∧
      (∀ h : H, (P.lower.character h : ℂ) = (Y h : ℂ)) := by
    run_tac
      let declaration := Lean.mkPrivateNameCore `Feit.CoverTwoG24FixedOriginalR37
        `Feit.CoverTwoG24FixedOriginalR37.same_line_matched
      unless declaration ==
          "_private.Feit.CoverTwoG24FixedOriginalR37.0.Feit.CoverTwoG24FixedOriginalR37.same_line_matched".toName do
        throwError "Unexpected retained same_line_matched private identifier"
      unless (← Lean.getEnv).contains declaration do
        throwError "Retained same_line_matched declaration is unavailable"
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        exact $(Lean.mkIdent declaration) (normal $(Lean.mkIdent `gamma)) $(Lean.mkIdent `H)
          ($(Lean.mkIdent `rho).pullbackOfEquiv (normalEquiv $(Lean.mkIdent `gamma)).symm)
          $(Lean.mkIdent `X) $(Lean.mkIdent `hX) $(Lean.mkIdent `Y) $(Lean.mkIdent `alpha)
          (fun m => ($(Lean.mkIdent `hY) m).symm) $(Lean.mkIdent `geo)
          $(Lean.mkIdent `hscalar) $(Lean.mkIdent `hXfield) $(Lean.mkIdent `hfixed)
          $(Lean.mkIdent `hB)))
  obtain ⟨P, hPa, hPd, hPX, hPY⟩ := hpair
  exact ⟨P, hPa, hPd, fun n => (hPX _).trans (hXoriginal n), hPY⟩

end Feit.C2RegularMatchedR40
