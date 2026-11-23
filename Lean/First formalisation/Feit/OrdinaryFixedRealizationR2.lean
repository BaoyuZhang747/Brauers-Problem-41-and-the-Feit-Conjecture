import Feit.CoprimeMultiplicityGaloisR2
import Feit.CyclotomicCharacterMatrixReturn
import Feit.OrdinaryRealization

/-!+# Returns and scalars on the fixed published coefficient realization

The original ordinary character determines a chosen cyclotomic realization.
Actual character returns produce matrix units on these same matrices, and
scalar actions transport through its actual equivalence and coefficient
embedding. No scalar character on the whole ambient group is required.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryFixedRealizationR2

section Equivalence
variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

theorem scalar_of_equiv {R : Representation K G V} {S : Representation K G W}
    (e : Representation.Equiv R S) (g : G) (z : K)
    (hR : R g = z • (1 : Module.End K V)) :
    S g = z • (1 : Module.End K W) := by
  apply LinearMap.ext
  intro v
  have h := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) (e.toLinearEquiv.symm v)
  change e.toLinearEquiv (R g (e.toLinearEquiv.symm v)) =
    S g (e.toLinearEquiv (e.toLinearEquiv.symm v)) at h
  rw [hR, LinearMap.smul_apply, Module.End.one_apply, map_smul,
    e.toLinearEquiv.apply_symm_apply] at h
  exact h.symm

end Equivalence

variable {G : Type*} [Group G] [Finite G]
  (X : OrdinaryIrreducibleCharacter G) (hG : BrauerRealisationInput G)

theorem trace_return (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (a : G →* ℂˣ)
    (ha : Irr.galoisConjugate hG σ (Irr.ofOrdinary X) = (Irr.ofOrdinary X).twist a)
    (g : G) :
    σ ((hG.realise X).representation.character g) =
      (LinearCharacterGalois.closure a g : cyclotomicClosure) *
        (hG.realise X).representation.character g := by
  have he := congrArg (fun χ : Irr G => χ g) ha
  rw [Irr.galoisConjugate_apply, Irr.twist_apply] at he
  have hv : (Irr.ofOrdinary X).closureValue g = (hG.realise X).representation.character g := by
    apply Subtype.ext
    rw [Irr.closureValue_coe, Irr.coe_ofOrdinary]
    exact ((hG.realise X).affords g).symm
  rw [hv] at he
  apply Subtype.ext
  rw [IntermediateField.coe_mul, LinearCharacterGalois.closure_coe, (hG.realise X).affords]
  exact he

/-- The same fixed coefficient matrices have the required actual matrix
return, on every group element simultaneously. -/
theorem matrix_return (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (a : G →* ℂˣ)
    (ha : Irr.galoisConjugate hG σ (Irr.ofOrdinary X) = (Irr.ofOrdinary X).twist a) :
    ∃ T : (Matrix (Fin X.degree) (Fin X.degree) cyclotomicClosure)ˣ, ∀ g,
      (T : Matrix (Fin X.degree) (Fin X.degree) cyclotomicClosure) *
          (cyclotomicRepresentationMatrix (hG.realise X).representation g).map σ =
        (LinearCharacterGalois.closure a g : cyclotomicClosure) •
          cyclotomicRepresentationMatrix (hG.realise X).representation g *
          (T : Matrix (Fin X.degree) (Fin X.degree) cyclotomicClosure) := by
  let : Representation.IsIrreducible X.representation := X.irreducible
  let : Representation.IsIrreducible
      (coordinateScalarExtension cyclotomicClosure.subtype (hG.realise X).representation) :=
    isIrreducible_of_representationEquiv (hG.realise X).equivalence.symm
  exact exists_cyclotomic_matrix_return (hG.realise X).representation σ
    (LinearCharacterGalois.closure a) (trace_return X hG σ a ha)

omit [Finite G] in
/-- A prescribed scalar at a single element transports to the original
cyclotomic realization. The scalar may come from a proper subgroup such as
the full centralizer. -/
theorem scalar (g : G) (z : cyclotomicClosureˣ)
    (hz : X.representation g = ((z : cyclotomicClosure) : ℂ) •
      (1 : Module.End ℂ (Fin X.degree → ℂ))) :
    (hG.realise X).representation g = (z : cyclotomicClosure) •
      (1 : Module.End cyclotomicClosure (Fin X.degree → cyclotomicClosure)) := by
  have he := scalar_of_equiv (hG.realise X).equivalence g
    ((z : cyclotomicClosure) : ℂ) hz
  apply LinearMap.ext
  intro v
  funext i
  apply Subtype.ext
  have hv := congrArg (fun f : Module.End ℂ (Fin X.degree → ℂ) =>
    f (fun j => (v j : ℂ)) i) he
  change (coordinateEndScalarExtension cyclotomicClosure.subtype
      ((hG.realise X).representation g) (fun j => cyclotomicClosure.subtype (v j))) i =
    (((z : cyclotomicClosure) : ℂ) • (fun j => (v j : ℂ))) i at hv
  have hmap := congrFun (coordinateEndScalarExtension_apply_map cyclotomicClosure.subtype
    ((hG.realise X).representation g) v) i
  exact hmap.symm.trans hv

end Feit.OrdinaryFixedRealizationR2
