import Feit.TypeAMonomialTorusBaseChangeR9

/-! WORK ONLY: a concrete base-field Levi residual identifies the normalized
 action with the original action on every matrix over every coefficient
 algebra. R need not be monomial; SAME-Levi membership is supplied separately
 by its actual construction. No inverse coefficient map is used. -/
noncomputable section
namespace Feit.TypeALeviResidualBaseChangeR9
open Matrix MatrixPermutationConjugationR3 MatrixSemilinearBaseChangeR8
variable (I L : Type) [Fintype I] [DecidableEq I] [Field L]
  (f : L →+* L) (b : Bool) (v : Equiv.Perm I) (C Y R : GeneralLinearGroup I L)
  (hres : C⁻¹*Y*word I L f b C=R*permutationUnit L v)
  (A : Type) [CommRing A] [Algebra L A] (g : A →+* A)
  (hg : ∀x,g (algebraMap L A x)=algebraMap L A (f x))

include hres hg in
theorem base_equation :
    GeneralLinearGroup.map (algebraMap L A) Y*
      word I A g b (GeneralLinearGroup.map (algebraMap L A) C)=
    GeneralLinearGroup.map (algebraMap L A) C*
      GeneralLinearGroup.map (algebraMap L A) R*permutationUnit A v := by
  have hs : (GeneralLinearGroup.map (algebraMap L A) C)⁻¹*
      GeneralLinearGroup.map (algebraMap L A) Y*
      word I A g b (GeneralLinearGroup.map (algebraMap L A) C)=
      GeneralLinearGroup.map (algebraMap L A) R*permutationUnit A v := by
    rw [word_natural I L A f g (algebraMap L A) hg b C]
    have h := congrArg (GeneralLinearGroup.map (algebraMap L A)) hres
    simpa only [map_mul,map_inv,permutation_map] using h
  calc
    _=GeneralLinearGroup.map (algebraMap L A) C*
        ((GeneralLinearGroup.map (algebraMap L A) C)⁻¹*
          GeneralLinearGroup.map (algebraMap L A) Y*
          word I A g b (GeneralLinearGroup.map (algebraMap L A) C)) := by group
    _=_ := by rw [hs]; group

include hres hg in
theorem conjugation_square (x : GeneralLinearGroup I A) :
    GeneralLinearGroup.map (algebraMap L A) Y*
      word I A g b (GeneralLinearGroup.map (algebraMap L A) C*x*
        (GeneralLinearGroup.map (algebraMap L A) C)⁻¹)*
      (GeneralLinearGroup.map (algebraMap L A) Y)⁻¹ =
    GeneralLinearGroup.map (algebraMap L A) C*
      (GeneralLinearGroup.map (algebraMap L A) R*frobenius I A g b v x*
        (GeneralLinearGroup.map (algebraMap L A) R)⁻¹)*
      (GeneralLinearGroup.map (algebraMap L A) C)⁻¹ := by
  have h := base_equation I L f b v C Y R hres A g hg
  have hi := congrArg Inv.inv h
  simp only [_root_.mul_inv_rev] at hi
  change GeneralLinearGroup.map (algebraMap L A) Y*
      word I A g b (GeneralLinearGroup.map (algebraMap L A) C*x*
        (GeneralLinearGroup.map (algebraMap L A) C)⁻¹)*
      (GeneralLinearGroup.map (algebraMap L A) Y)⁻¹ =
    GeneralLinearGroup.map (algebraMap L A) C*
      (GeneralLinearGroup.map (algebraMap L A) R*
        (permutationUnit A v*word I A g b x*(permutationUnit A v)⁻¹)*
        (GeneralLinearGroup.map (algebraMap L A) R)⁻¹)*
      (GeneralLinearGroup.map (algebraMap L A) C)⁻¹
  rw [map_mul,map_mul,map_inv]
  calc
    _=(GeneralLinearGroup.map (algebraMap L A) Y*
        word I A g b (GeneralLinearGroup.map (algebraMap L A) C))*word I A g b x*
        ((word I A g b (GeneralLinearGroup.map (algebraMap L A) C))⁻¹*
          (GeneralLinearGroup.map (algebraMap L A) Y)⁻¹) := by group
    _=_ := by rw [h,hi]; group

section Polynomial
variable [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ)
  (hpoly : C⁻¹*Y*StandardUnitaryMatrixActionsR7.matrixAction L
    (iterateFrobeniusEquiv L p k) b C=R*permutationUnit L v)

include hpoly in
theorem polynomial_conjugation_square (x : GeneralLinearGroup I A) :
    GeneralLinearGroup.map (algebraMap L A) Y*
      TypeATorusForwardConjugationR8.matrixWord L I p k b 1 A
        (GeneralLinearGroup.map (algebraMap L A) C*x*
          (GeneralLinearGroup.map (algebraMap L A) C)⁻¹)*
      (GeneralLinearGroup.map (algebraMap L A) Y)⁻¹ =
    GeneralLinearGroup.map (algebraMap L A) C*
      (GeneralLinearGroup.map (algebraMap L A) R*
        TypeATorusForwardConjugationR8.matrixWord L I p k b v A x*
        (GeneralLinearGroup.map (algebraMap L A) R)⁻¹)*
      (GeneralLinearGroup.map (algebraMap L A) C)⁻¹ := by
  have hs : C⁻¹*Y*word I L (iterateFrobeniusEquiv L p k).toRingHom b C=
      R*permutationUnit L v := by
    simpa only [word_field] using hpoly
  have hf (z : L) : SpecialLinearPolynomialActionsR8.scalarPower L p k A (algebraMap L A z)=
      algebraMap L A (iterateFrobeniusEquiv L p k z) :=
    (map_pow (algebraMap L A) z (p^k)).symm
  have h := conjugation_square I L (iterateFrobeniusEquiv L p k).toRingHom b v C Y R hs A
    (SpecialLinearPolynomialActionsR8.scalarPower L p k A) hf x
  have hp : permutationUnit A (1:Equiv.Perm I)=1 :=
    map_one ((Matrix.permMatrixHom (R:=A) (n:=I)).toHomUnits)
  have hw (z : GeneralLinearGroup I A) :
      TypeATorusForwardConjugationR8.matrixWord L I p k b 1 A z=
        word I A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b z := by
    change permutationUnit A 1*word I A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b z*
      (permutationUnit A 1)⁻¹=_
    simp only [hp,inv_one,one_mul,mul_one]
  rw [hw]
  exact h

end Polynomial
end Feit.TypeALeviResidualBaseChangeR9
