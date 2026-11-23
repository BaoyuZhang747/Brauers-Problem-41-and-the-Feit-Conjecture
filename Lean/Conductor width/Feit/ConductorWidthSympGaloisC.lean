import Feit.ConductorWidthWeilParityGaloisC
import Feit.ConductorWidthSympNorm

/-! Galois covariance of the actual canonically normalized Weil character
on the full symplectic group. No perfectness or extension theorem is an input. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary ConductorWidthGalois FiniteAdditiveCharacterFieldR2
variable (q : ℕ) [Fact q.Prime]

theorem sympWeil_character_galois_of_primeCharacter (hq : Admissible q)
    (τ : ℂ ≃+* ℂ) (a : (ZMod q)ˣ)
    (ha : ∀ z : ZMod q, τ (primeCharacter q z) = primeCharacter q ((a : ZMod q) * z))
    (g : Symp q) :
    τ ((sympWeilRepresentation q hq).character g) =
      (sympWeilRepresentation q hq).character (normSymp q a g) := by
  let χ := (heisenbergCharacter q hq).realization
  let ρ := heisenbergRepresentation q hq
  let R := sympWeilRepresentation q hq
  let J := actualParity q hq
  letI : Nonempty (Fin χ.dimension) := ⟨⟨0, χ.degree_pos⟩⟩
  letI : Representation.IsIrreducible ρ := χ.irreducible
  let b := normSimilitude q a
  let ρτ : Representation ℂ (Heisenberg q) (RepresentationSpace q hq) :=
    coordinateScalarExtension τ.toRingHom ρ
  let ρb : Representation ℂ (Heisenberg q) (RepresentationSpace q hq) := ρ.comp b.toMonoidHom
  letI : Representation.IsIrreducible ρτ := (complexConjugate χ τ).irreducible
  have hchar : ρτ.character = ρb.character := by
    funext h
    change (complexConjugate χ τ).character h = χ.character (b h)
    rw [complexConjugate_character]
    simpa only [χ, Irr.realization_character] using
      heisenbergCharacter_galois_of_primeCharacter q hq τ a ha h
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left ρτ ρb hchar
  let E := e.toLinearEquiv.conjAlgEquiv ℂ
  let C := coefficientEnd χ.dimension τ
  let Rτ := coordinateScalarExtension τ.toRingHom R
  let T : Representation ℂ (Symp q) (RepresentationSpace q hq) := E.toMonoidHom.comp Rτ
  let S : Representation ℂ (Symp q) (RepresentationSpace q hq) :=
    R.comp (normSymp q a).toMonoidHom
  let action : Symp q →* MulAut (Heisenberg q) :=
    (sympAction q).comp (normSymp q a).toMonoidHom
  have he (h : Heisenberg q) : E (ρτ h) = ρ (b h) := conjugation_of_equiv ρτ ρb e h
  have hCJ : E (C J) = J := transported_actualParity q hq τ a e
  have hc (x : Symp q) (h : Heisenberg q) :
      Rτ x * ρτ h = ρτ (sympAction q x h) * Rτ x :=
    coordinate_covariance τ ρ R (sympAction q) (sympWeilRepresentation_covariance q hq) x h
  have hT (x : Symp q) (h : Heisenberg q) : T x * ρ h = ρ (action x h) * T x := by
    have hh := congrArg E (hc x (b.symm h))
    simp only [map_mul, he, b.apply_symm_apply] at hh
    have hb : b (sympAction q x (b.symm h)) = sympAction q (normSymp q a x) h := by
      change normSimilitude q a (sympAction q x ((normSimilitude q a).symm h)) = _
      rw [normSimilitude_symp, MulEquiv.apply_symm_apply]
    rw [hb] at hh
    exact hh
  have hS (x : Symp q) (h : Heisenberg q) : S x * ρ h = ρ (action x h) * S x :=
    sympWeilRepresentation_covariance q hq (normSymp q a x) h
  have hTc (x : Symp q) : Commute J (T x) := by
    have hh := congrArg (fun U => E (C U)) (sympWeilRepresentation_commute q hq x).eq
    simp only [map_mul] at hh
    change E (C J) * E (C (R x)) = E (C (R x)) * E (C J) at hh
    rw [hCJ] at hh
    exact hh
  have hTn (x : Symp q) : ParityNormalized J (actualParity_square q hq)
      (T.asGroupHom x) (hTc x) := by
    apply (parityNormalized_iff_polynomial J (actualParity_square q hq) _ _).mpr
    have hn := (parityNormalized_iff_polynomial J (actualParity_square q hq)
      (R.asGroupHom x) (sympWeilRepresentation_commute q hq x)).mp
      (sympWeilRepresentation_normalized q hq x)
    have hcn := coefficientEnd_normalization χ.dimension τ J (R x) hn
    have hen := conjugation_normalization e.toLinearEquiv (C J) (C (R x)) hcn
    rw [hCJ] at hen
    exact hen
  obtain ⟨c, hscalar⟩ := action_implementers_scalar ρ action
    (representation_implements ρ action T hT g) (representation_implements ρ action S hS g)
  have heq : T g = S g := congrArg Units.val
    (eq_of_scalar_of_parityNormalized J (actualParity_square q hq) (actualParity_trace q hq)
      (T.asGroupHom g) (S.asGroupHom g) (hTc g)
      (sympWeilRepresentation_commute q hq (normSymp q a g)) (hTn g)
      (sympWeilRepresentation_normalized q hq (normSymp q a g)) c hscalar)
  have htrace : T.character g = τ (R.character g) := by
    change LinearMap.trace ℂ _ (e.toLinearEquiv.conj (Rτ g)) = _
    rw [LinearMap.trace_conj']
    exact coordinateScalarExtension_character τ.toRingHom R g
  calc
    _ = T.character g := htrace.symm
    _ = _ := congrArg (LinearMap.trace ℂ _) heq

theorem sympWeil_character_galois (hq : Admissible q) (τ : ℂ ≃+* ℂ) :
    ∃ a : (ZMod q)ˣ,
      (∀ z : ZMod q, τ (primeCharacter q z) = primeCharacter q ((a : ZMod q) * z)) ∧
      ∀ g : Symp q, τ ((sympWeilRepresentation q hq).character g) =
        (sympWeilRepresentation q hq).character (normSymp q a g) := by
  obtain ⟨a, ha⟩ := primeCharacter_galois q τ
  exact ⟨a, ha, sympWeil_character_galois_of_primeCharacter q hq τ a ha⟩

end Feit.ConductorWidthWeil

