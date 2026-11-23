import Feit.WeightedUnipotentNoncentralR3
import Feit.CenteredUnitaryNoncentralR3
import Feit.VirtualCentralizerTheorem

/-!
Character coordinates for the literal determinant-one embeddings. These
equivalences identify the original positive-weight groups with their actual
SL/SU image subgroups. The transported irreducible character has exactly the
original values, degree and character field; no new choice of character is made.
-/

noncomputable section
namespace Feit.UnipotentCharacterCoordinatesR3

section Linear

open WeightedUnipotentSubgroupsR2 WeightedUnipotentSpecialLinearR2

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]
  (w : n → ℤ) (a : ℤ) (ha : 0 < a)

def specialLinearEquiv : unitSubgroup K w a ha ≃*
    specialLinearSubgroup (K := K) w a ha :=
  MulEquiv.ofBijective (toSpecialLinear (K := K) w a ha).rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr (toSpecialLinear_injective w a ha),
      (toSpecialLinear (K := K) w a ha).rangeRestrict_surjective⟩

@[simp] theorem specialLinearEquiv_val (u : unitSubgroup K w a ha) :
    (specialLinearEquiv w a ha u).val = toSpecialLinear w a ha u := rfl

def specialLinearCharacter (η : Irr (unitSubgroup K w a ha)) :
    Irr (specialLinearSubgroup (K := K) w a ha) :=
  VirtualFiberProduct.pullbackIrr (specialLinearEquiv w a ha).symm η

@[simp] theorem specialLinearCharacter_apply (η : Irr (unitSubgroup K w a ha))
    (u : specialLinearSubgroup (K := K) w a ha) :
    specialLinearCharacter w a ha η u = η ((specialLinearEquiv w a ha).symm u) :=
  VirtualFiberProduct.pullbackIrr_apply _ _ _

@[simp] theorem specialLinearCharacter_equiv (η : Irr (unitSubgroup K w a ha))
    (u : unitSubgroup K w a ha) :
    specialLinearCharacter w a ha η (specialLinearEquiv w a ha u) = η u := by
  rw [specialLinearCharacter_apply, MulEquiv.symm_apply_apply]

@[simp] theorem specialLinearCharacter_degree (η : Irr (unitSubgroup K w a ha)) :
    (specialLinearCharacter w a ha η).degree = η.degree :=
  VirtualFiberProduct.pullbackIrr_degree _ _

@[simp] theorem specialLinearCharacter_field (η : Irr (unitSubgroup K w a ha)) :
    (specialLinearCharacter w a ha η).field = η.field :=
  VirtualCentralizer.pullbackIrr_field _ _

end Linear

section Unitary

open CenteredUnitaryFiltrationR2 CenteredUnitaryTransvectionsR3 CenteredUnitaryNoncentralR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (a : ℤ) (ha : 0 < a)

def specialUnitaryEquiv : unitaryFiltration F K hquad lengths a ha ≃*
    specialUnitaryFiltration F K hquad lengths a ha :=
  MulEquiv.ofBijective (toSpecialUnitary F K hquad lengths a ha).rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr
      (toSpecialUnitary_injective F K hquad lengths a ha),
      (toSpecialUnitary F K hquad lengths a ha).rangeRestrict_surjective⟩

@[simp] theorem specialUnitaryEquiv_val (u : unitaryFiltration F K hquad lengths a ha) :
    (specialUnitaryEquiv F K hquad lengths a ha u).val =
      toSpecialUnitary F K hquad lengths a ha u := rfl

def specialUnitaryCharacter (η : Irr (unitaryFiltration F K hquad lengths a ha)) :
    Irr (specialUnitaryFiltration F K hquad lengths a ha) :=
  VirtualFiberProduct.pullbackIrr (specialUnitaryEquiv F K hquad lengths a ha).symm η

@[simp] theorem specialUnitaryCharacter_apply
    (η : Irr (unitaryFiltration F K hquad lengths a ha))
    (u : specialUnitaryFiltration F K hquad lengths a ha) :
    specialUnitaryCharacter F K hquad lengths a ha η u =
      η ((specialUnitaryEquiv F K hquad lengths a ha).symm u) :=
  VirtualFiberProduct.pullbackIrr_apply _ _ _

@[simp] theorem specialUnitaryCharacter_equiv
    (η : Irr (unitaryFiltration F K hquad lengths a ha))
    (u : unitaryFiltration F K hquad lengths a ha) :
    specialUnitaryCharacter F K hquad lengths a ha η
      (specialUnitaryEquiv F K hquad lengths a ha u) = η u := by
  rw [specialUnitaryCharacter_apply, MulEquiv.symm_apply_apply]

@[simp] theorem specialUnitaryCharacter_degree
    (η : Irr (unitaryFiltration F K hquad lengths a ha)) :
    (specialUnitaryCharacter F K hquad lengths a ha η).degree = η.degree :=
  VirtualFiberProduct.pullbackIrr_degree _ _

@[simp] theorem specialUnitaryCharacter_field
    (η : Irr (unitaryFiltration F K hquad lengths a ha)) :
    (specialUnitaryCharacter F K hquad lengths a ha η).field = η.field :=
  VirtualCentralizer.pullbackIrr_field _ _

end Unitary
end Feit.UnipotentCharacterCoordinatesR3
