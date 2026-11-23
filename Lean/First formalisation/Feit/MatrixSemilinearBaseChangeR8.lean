import Feit.MatrixFrobeniusConjugacyR8
import Feit.GeneralLinearCorrectedGraphR6

/-! Literal semilinear matrix endomorphisms over arbitrary commutative
algebras. Coefficient Frobenius need not be invertible. A base-field
intertwiner gives the same conjugation square over each compatible algebra,
using only its actual scalar extension. No finite-point argument is used. -/
noncomputable section
namespace Feit.MatrixSemilinearBaseChangeR8
open Matrix MatrixPermutationConjugationR3 GeneralLinearCorrectedGraphR6
variable (I : Type*) [Fintype I] [DecidableEq I]

def word (A : Type*) [CommRing A] (f : A →+* A) (b : Bool) :
    GeneralLinearGroup I A →* GeneralLinearGroup I A :=
  if b then (inverseTranspose I A).toMonoidHom.comp (GeneralLinearGroup.map f)
  else GeneralLinearGroup.map f

theorem word_natural (A B : Type*) [CommRing A] [CommRing B]
    (f : A →+* A) (g : B →+* B) (a : A →+* B)
    (ha : ∀x,g (a x)=a (f x)) (b : Bool) (x : GeneralLinearGroup I A) :
    word I B g b (GeneralLinearGroup.map a x)=
      GeneralLinearGroup.map a (word I A f b x) := by
  cases b <;> apply Units.ext <;> ext i j
  · exact ha _
  · exact ha _

theorem word_field (L : Type*) [Field L] (f : L ≃+* L) (b : Bool)
    (x : GeneralLinearGroup I L) :
    word I L f.toRingHom b x=StandardUnitaryMatrixActionsR7.matrixAction L f b x := by
  cases b <;> rfl

def frobenius (A : Type*) [CommRing A] (f : A →+* A)
    (b : Bool) (e : Equiv.Perm I) : GeneralLinearGroup I A →* GeneralLinearGroup I A :=
  (MulAut.conj (permutationUnit A e)).toMonoidHom.comp (word I A f b)

theorem permutation_map (A B : Type*) [CommRing A] [CommRing B]
    (f : A →+* B) (e : Equiv.Perm I) :
    GeneralLinearGroup.map f (permutationUnit A e)=permutationUnit B e := by
  apply Units.ext
  ext i j
  change f ((permutationUnit A e).val i j)=(permutationUnit B e).val i j
  rw [permutationUnit_apply,permutationUnit_apply]
  split <;> simp

section BaseField
variable (L : Type*) [Field L] (sigma : L ≃+* L) (b : Bool)
  (e p : Equiv.Perm I) (C : GeneralLinearGroup I L)
  (hC : permutationUnit L e*StandardUnitaryMatrixActionsR7.matrixAction L sigma b C=
    C*permutationUnit L p)
  (A : Type*) [CommRing A] [Algebra L A] (f : A →+* A)
  (hf : ∀x,f (algebraMap L A x)=algebraMap L A (sigma x))

include hC hf in
theorem base_equation :
    permutationUnit A e*word I A f b (GeneralLinearGroup.map (algebraMap L A) C)=
      GeneralLinearGroup.map (algebraMap L A) C*permutationUnit A p := by
  rw [word_natural I L A sigma.toRingHom f (algebraMap L A) hf b C,
    word_field]
  have h := congrArg (GeneralLinearGroup.map (algebraMap L A)) hC
  simpa only [map_mul,permutation_map] using h

include hC hf in
theorem conjugation_square (g : GeneralLinearGroup I A) :
    frobenius I A f b e
      (GeneralLinearGroup.map (algebraMap L A) C*g*
        (GeneralLinearGroup.map (algebraMap L A) C)⁻¹)=
      GeneralLinearGroup.map (algebraMap L A) C*frobenius I A f b p g*
        (GeneralLinearGroup.map (algebraMap L A) C)⁻¹ := by
  have h := base_equation I L sigma b e p C hC A f hf
  change permutationUnit A e*word I A f b (_*g*_)*(permutationUnit A e)⁻¹=
    _*(permutationUnit A p*word I A f b g*(permutationUnit A p)⁻¹)*_
  rw [map_mul,map_mul,map_inv]
  have hinv := congrArg Inv.inv h
  simp only [_root_.mul_inv_rev] at hinv
  calc
    _=(permutationUnit A e*word I A f b (GeneralLinearGroup.map (algebraMap L A) C))*
        word I A f b g*((word I A f b (GeneralLinearGroup.map (algebraMap L A) C))⁻¹*
          (permutationUnit A e)⁻¹) := by group
    _=_ := by rw [h,hinv]; group

end BaseField
end Feit.MatrixSemilinearBaseChangeR8
