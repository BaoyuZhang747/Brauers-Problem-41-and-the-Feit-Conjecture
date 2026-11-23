import Feit.CoefficientCharacterEquivalence
import Feit.CyclotomicGaloisIrreducibility
import Feit.CyclotomicMatchedPairs
import Feit.WreathTensorReturns

/-!
# Actual coefficient matrices from an irreducible character return

An equality of transformed traces constructs the invertible intertwiner over
the given cyclotomic coefficient field, on the original representation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Feit

section Composition
variable {K L F G m : Type*} [Field K] [Field L] [Field F] [Monoid G]
  [Fintype m] [DecidableEq m]

theorem coordinateScalarExtension_comp (φ : K →+* L) (ψ : L →+* F)
    (R : Representation K G (m → K)) :
    coordinateScalarExtension ψ (coordinateScalarExtension φ R) =
      coordinateScalarExtension (ψ.comp φ) R := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.toMatrix'.injective
  simp only [toMatrix_coordinateScalarExtension, Matrix.map_map]
  rfl

end Composition

section Irreducibility
variable {K G m : Type*} [Field K] [Group G] [Finite G]
  [Fintype m] [DecidableEq m]

theorem coordinateScalarExtension_irreducible_twice
    (φ : K →+* ℂ) (τ : K →+* K) (R : Representation K G (m → K))
    [Representation.IsIrreducible (coordinateScalarExtension φ R)] :
    Representation.IsIrreducible (coordinateScalarExtension φ
      (coordinateScalarExtension τ R)) := by
  rw [coordinateScalarExtension_comp]
  exact coordinateScalarExtension_irreducible_of_embedding φ (φ.comp τ) R

end Irreducibility

variable {G : Type*} [Group G] [Finite G] {d : ℕ}

/-- Trace return yields an actual equivalence over the given coefficient field. -/
theorem nonempty_cyclotomic_equiv_of_trace_return
    (R : Representation cyclotomicClosure G (Fin d → cyclotomicClosure))
    [Representation.IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype R)]
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ℓ : G →* cyclotomicClosureˣ)
    (htrace : ∀ g, σ (R.character g) = (ℓ g : cyclotomicClosure) * R.character g) :
    Nonempty (Representation.Equiv (coordinateScalarExtension σ.toRingHom R)
      (WreathTensor.scalarTwist ℓ R)) := by
  let Rσ : Representation cyclotomicClosure G (Fin d → cyclotomicClosure) :=
    coordinateScalarExtension σ.toRingHom R
  let S : Representation cyclotomicClosure G (Fin d → cyclotomicClosure) :=
    WreathTensor.scalarTwist ℓ R
  let : Representation.IsIrreducible
      (coordinateScalarExtension cyclotomicClosure.subtype Rσ) :=
    coordinateScalarExtension_irreducible_twice (K := cyclotomicClosure) (G := G)
      (m := Fin d) cyclotomicClosure.subtype σ.toRingHom R
  have hc : (coordinateScalarExtension cyclotomicClosure.subtype Rσ).character =
      (coordinateScalarExtension cyclotomicClosure.subtype S).character := by
    funext g
    rw [coordinateScalarExtension_character cyclotomicClosure.subtype Rσ,
      coordinateScalarExtension_character cyclotomicClosure.subtype S]
    apply congrArg cyclotomicClosure.subtype
    change (coordinateScalarExtension σ.toRingHom R).character g =
      (WreathTensor.scalarTwist ℓ R).character g
    rw [coordinateScalarExtension_character]
    change σ (R.character g) =
      LinearMap.trace cyclotomicClosure _ ((ℓ g : cyclotomicClosure) • R g)
    rw [map_smul]
    exact htrace g
  exact coefficientEquiv_of_complex_character_eq (K := cyclotomicClosure) (G := G)
    (m := Fin d) (n := Fin d) cyclotomicClosure.subtype Rσ S hc

omit [Finite G] in
theorem matrix_return_of_cyclotomic_equiv
    (R : Representation cyclotomicClosure G (Fin d → cyclotomicClosure))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ℓ : G →* cyclotomicClosureˣ)
    (e : Representation.Equiv (coordinateScalarExtension σ.toRingHom R)
      (WreathTensor.scalarTwist ℓ R)) :
    ∃ T : (Matrix (Fin d) (Fin d) cyclotomicClosure)ˣ, ∀ g,
      (T : Matrix (Fin d) (Fin d) cyclotomicClosure) *
          (cyclotomicRepresentationMatrix R g).map σ =
        (ℓ g : cyclotomicClosure) • cyclotomicRepresentationMatrix R g *
          (T : Matrix (Fin d) (Fin d) cyclotomicClosure) := by
  let Rσ := coordinateScalarExtension σ.toRingHom R
  let S := WreathTensor.scalarTwist ℓ R
  let T : (Matrix (Fin d) (Fin d) cyclotomicClosure)ˣ :=
    Units.map (LinearMap.toMatrixAlgEquiv').toMonoidHom
      (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv)
  refine ⟨T, fun g => ?_⟩
  have he := congrArg LinearMap.toMatrix' (e.toIntertwiningMap.isIntertwining' g)
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp] at he
  change LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' (Rσ g) =
    LinearMap.toMatrix' (S g) * LinearMap.toMatrix' e.toLinearMap at he
  change LinearMap.toMatrix' e.toLinearMap *
      (LinearMap.toMatrix' (R g)).map σ =
    (ℓ g : cyclotomicClosure) • LinearMap.toMatrix' (R g) *
      LinearMap.toMatrix' e.toLinearMap
  have hs : S g = (ℓ g : cyclotomicClosure) • R g := rfl
  rw [hs, map_smul, show LinearMap.toMatrix' (Rσ g) =
    (LinearMap.toMatrix' (R g)).map σ from toMatrix_coordinateScalarExtension _ _ _] at he
  exact he

/-- An actual matrix unit, over the original cyclotomic coefficient field,
realizes the prescribed character return for every group element. -/
theorem exists_cyclotomic_matrix_return
    (R : Representation cyclotomicClosure G (Fin d → cyclotomicClosure))
    [Representation.IsIrreducible (coordinateScalarExtension cyclotomicClosure.subtype R)]
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ℓ : G →* cyclotomicClosureˣ)
    (htrace : ∀ g, σ (R.character g) = (ℓ g : cyclotomicClosure) * R.character g) :
    ∃ T : (Matrix (Fin d) (Fin d) cyclotomicClosure)ˣ, ∀ g,
      (T : Matrix (Fin d) (Fin d) cyclotomicClosure) *
          (cyclotomicRepresentationMatrix R g).map σ =
        (ℓ g : cyclotomicClosure) • cyclotomicRepresentationMatrix R g *
          (T : Matrix (Fin d) (Fin d) cyclotomicClosure) := by
  obtain ⟨e⟩ := nonempty_cyclotomic_equiv_of_trace_return R σ ℓ htrace
  exact matrix_return_of_cyclotomic_equiv R σ ℓ e

end Feit
