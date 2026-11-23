import Feit.ConductorWidthWeilGalois
import Feit.ConductorWidthWeilUnique

/-! Galois descent for the actual unitary Weil linearization on the original
SU3. Complex matrix conjugation, norm similitudes and proved perfectness
give fixed trace values without an assumed Weil formula or extension. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary ConductorWidthGalois

section Transport
variable {H A : Type*} [Group H] [Group A] {d : ℕ}

theorem coordinate_covariance (τ : ℂ ≃+* ℂ)
    (ρ : Representation ℂ H (Fin d → ℂ)) (R : Representation ℂ A (Fin d → ℂ))
    (a : A →* MulAut H)
    (hc : ∀ g h, R g * ρ h = ρ (a g h) * R g) (g : A) (h : H) :
    coordinateScalarExtension τ.toRingHom R g * coordinateScalarExtension τ.toRingHom ρ h =
      coordinateScalarExtension τ.toRingHom ρ (a g h) * coordinateScalarExtension τ.toRingHom R g := by
  apply (LinearMap.toMatrixAlgEquiv').injective
  change LinearMap.toMatrix' (coordinateScalarExtension τ.toRingHom R g *
      coordinateScalarExtension τ.toRingHom ρ h) =
    LinearMap.toMatrix' (coordinateScalarExtension τ.toRingHom ρ (a g h) *
      coordinateScalarExtension τ.toRingHom R g)
  simp only [LinearMap.toMatrix'_mul, toMatrix_coordinateScalarExtension]
  rw [← Matrix.map_mul, ← LinearMap.toMatrix'_mul, hc,
    LinearMap.toMatrix'_mul, Matrix.map_mul]

theorem conjugation_of_equiv (ρ σ : Representation ℂ H (Fin d → ℂ))
    (e : ρ.Equiv σ) (h : H) : e.toLinearEquiv.conjAlgEquiv ℂ (ρ h) = σ h := by
  apply LinearMap.ext
  intro v
  change e.toLinearEquiv (ρ h (e.toLinearEquiv.symm v)) = σ h v
  have he := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' h)
    (e.toLinearEquiv.symm v)
  change e.toLinearEquiv (ρ h (e.toLinearEquiv.symm v)) =
    σ h (e.toLinearEquiv (e.toLinearEquiv.symm v)) at he
  rw [e.toLinearEquiv.apply_symm_apply] at he
  exact he

end Transport

variable (q : ℕ) [Fact q.Prime]

theorem unitaryLinear_character_fixed (hq : Admissible q) (τ : ℂ ≃+* ℂ) (s : SU3 q) :
    τ ((unitaryLinearRepresentation q hq).character (specialInclusion q s)) =
      (unitaryLinearRepresentation q hq).character (specialInclusion q s) := by
  let χ := (heisenbergCharacter q hq).realization
  let ρ := heisenbergRepresentation q hq
  let R := unitaryLinearRepresentation q hq
  letI : Nonempty (Fin χ.dimension) := ⟨⟨0, χ.degree_pos⟩⟩
  obtain ⟨a, ha⟩ := heisenbergCharacter_galois q hq τ
  let b := normSimilitude q a
  let ρτ : Representation ℂ (Heisenberg q) (RepresentationSpace q hq) :=
    coordinateScalarExtension τ.toRingHom ρ
  let ρb : Representation ℂ (Heisenberg q) (RepresentationSpace q hq) := ρ.comp b.toMonoidHom
  letI : Representation.IsIrreducible ρτ := (complexConjugate χ τ).irreducible
  have hchar : ρτ.character = ρb.character := by
    funext h
    change (complexConjugate χ τ).character h = χ.character (b h)
    rw [complexConjugate_character]
    simpa only [χ, Irr.realization_character] using ha h
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left ρτ ρb hchar
  let E := e.toLinearEquiv.conjAlgEquiv ℂ
  let Rτ := coordinateScalarExtension τ.toRingHom R
  let T : Representation ℂ (GU3 q) (RepresentationSpace q hq) := E.toMonoidHom.comp Rτ
  have he (h : Heisenberg q) : E (ρτ h) = ρ (b h) := conjugation_of_equiv ρτ ρb e h
  have hc (g : GU3 q) (h : Heisenberg q) :
      Rτ g * ρτ h = ρτ (unitaryAction q g h) * Rτ g :=
    coordinate_covariance τ ρ R (unitaryAction q)
      (unitaryLinearRepresentation_covariance q hq) g h
  have hT (g : GU3 q) (h : Heisenberg q) : T g * ρ h = ρ (unitaryAction q g h) * T g := by
    have hh := congrArg E (hc g (b.symm h))
    simp only [map_mul, he, b.apply_symm_apply] at hh
    have hb : b (unitaryAction q g (b.symm h)) = unitaryAction q g h := by
      change normSimilitude q a (unitaryAction q g ((normSimilitude q a).symm h)) = _
      rw [normSimilitude_unitary, MulEquiv.apply_symm_apply]
    rw [hb] at hh
    exact hh
  have htrace (g : GU3 q) : T.character g = τ (R.character g) := by
    change LinearMap.trace ℂ _ (e.toLinearEquiv.conj (Rτ g)) = _
    rw [LinearMap.trace_conj']
    exact coordinateScalarExtension_character τ.toRingHom R g
  have hu := unitary_linearization_restriction_unique q hq T hT s
  calc
    _ = T.character (specialInclusion q s) := (htrace _).symm
    _ = _ := congrArg (LinearMap.trace ℂ _) hu

end Feit.ConductorWidthWeil
