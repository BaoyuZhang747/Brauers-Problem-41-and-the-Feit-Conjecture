import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! The actual determinant quotient of GL by the literal SL inclusion.
The pinned determinant-surjectivity theorem constructs a diagonal matrix.
This module identifies its kernel and resulting quotient; no character or
label, twist stabilizer, or restriction conclusion is assumed.
-/

noncomputable section
namespace Feit.GeneralLinearDeterminantQuotientR3

variable (K : Type*) [Field K] (n : Type*) [Fintype n] [DecidableEq n]

abbrev specialImage : Subgroup (Matrix n n K)ˣ :=
  (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup n K →* (Matrix n n K)ˣ).range

@[simp] theorem determinant_toGL (s : Matrix.SpecialLinearGroup n K) :
    Matrix.GeneralLinearGroup.det (Matrix.SpecialLinearGroup.toGL s) = 1 :=
  Units.ext s.property

theorem determinant_ker :
    (Matrix.GeneralLinearGroup.det : (Matrix n n K)ˣ →* Kˣ).ker = specialImage K n := by
  ext g
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    exact ⟨⟨g.val, congrArg Units.val hg⟩, Units.ext rfl⟩
  · rintro ⟨s, rfl⟩
    exact determinant_toGL K n s

instance specialImage_normal : (specialImage K n).Normal := by
  rw [← determinant_ker]
  infer_instance

variable [Nonempty n]

/-- The quotient map has exactly the original matrix determinant as value. -/
def quotientEquiv : (Matrix n n K)ˣ ⧸ specialImage K n ≃* Kˣ :=
  (QuotientGroup.quotientMulEquivOfEq (determinant_ker K n).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective Matrix.GeneralLinearGroup.det
      Matrix.GeneralLinearGroup.det_surjective)

@[simp] theorem quotientEquiv_mk (g : (Matrix n n K)ˣ) :
    quotientEquiv K n (QuotientGroup.mk' (specialImage K n) g) =
      Matrix.GeneralLinearGroup.det g := rfl

variable [Finite K]

theorem quotient_isCyclic : IsCyclic ((Matrix n n K)ˣ ⧸ specialImage K n) :=
  isCyclic_of_injective (quotientEquiv K n).toMonoidHom (quotientEquiv K n).injective

theorem specialImage_index : (specialImage K n).index = Nat.card K - 1 := by
  change Nat.card ((Matrix n n K)ˣ ⧸ specialImage K n) = _
  rw [Nat.card_congr (quotientEquiv K n).toEquiv, Nat.card_units]

end Feit.GeneralLinearDeterminantQuotientR3
