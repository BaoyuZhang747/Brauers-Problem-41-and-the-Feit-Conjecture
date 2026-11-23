import Feit.LinearCharacterGalois
import Feit.CyclotomicMatchedPairs

/-! A literal one-dimensional cyclotomic-closure realization of a complex
linear character, retaining its exact coefficient returns. -/

noncomputable section
namespace Feit.CyclotomicLinearCharacter

variable {G : Type*} [Group G] [Finite G] (Y : G →* ℂˣ)

def representation : Representation cyclotomicClosure G (Fin 1 → cyclotomicClosure) :=
  (Algebra.lsmul cyclotomicClosure cyclotomicClosure
    (Fin 1 → cyclotomicClosure)).toMonoidHom.comp
      ((Units.coeHom cyclotomicClosure).comp (LinearCharacterGalois.closure Y))

theorem representation_apply (g : G) (v : Fin 1 → cyclotomicClosure) :
    representation Y g v = (LinearCharacterGalois.closure Y g : cyclotomicClosure) • v := rfl

theorem character (g : G) :
    (representation Y).character g = (LinearCharacterGalois.closure Y g : cyclotomicClosure) := by
  change LinearMap.trace cyclotomicClosure (Fin 1 → cyclotomicClosure)
    ((LinearCharacterGalois.closure Y g : cyclotomicClosure) •
      (1 : Module.End cyclotomicClosure (Fin 1 → cyclotomicClosure))) = _
  simp

theorem character_coe (g : G) : ((representation Y).character g : ℂ) = (Y g : ℂ) := by
  rw [character, LinearCharacterGalois.closure_coe]

theorem matrix (g : G) :
    cyclotomicRepresentationMatrix (representation Y) g =
      (LinearCharacterGalois.closure Y g : cyclotomicClosure) • 1 := by
  change LinearMap.toMatrix' ((LinearCharacterGalois.closure Y g : cyclotomicClosure) •
    (1 : Module.End cyclotomicClosure (Fin 1 → cyclotomicClosure))) = _
  simp

theorem coefficient_return (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ℓ : G →* ℂˣ) (h : LinearCharacterGalois.coefficient σ Y = ℓ * Y) (g : G) :
    (cyclotomicRepresentationMatrix (representation Y) g).map σ =
      (LinearCharacterGalois.closure ℓ g : cyclotomicClosure) •
        cyclotomicRepresentationMatrix (representation Y) g := by
  have he : σ (LinearCharacterGalois.closure Y g : cyclotomicClosure) =
      (LinearCharacterGalois.closure ℓ g : cyclotomicClosure) *
        (LinearCharacterGalois.closure Y g : cyclotomicClosure) := by
    apply Subtype.ext
    rw [IntermediateField.coe_mul, LinearCharacterGalois.closure_coe,
      LinearCharacterGalois.closure_coe, ← LinearCharacterGalois.coefficient_coe]
    rw [h]
    rfl
  rw [matrix]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
  rw [he]
  have hij : i = j := Subsingleton.elim _ _
  subst j
  simp [Matrix.one_apply, mul_assoc]

end Feit.CyclotomicLinearCharacter
