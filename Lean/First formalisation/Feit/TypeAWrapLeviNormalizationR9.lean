import Feit.TypeARecursiveLeviFramesR9
import Feit.TypeAMonomialTorusBaseChangeR9

/-! WORK ONLY: the normalized wrap inner is an actual element of the SAME
 equality-weight Levi. Original external frames are C0*H; normalized frames
 are H. This does not assert that C0 itself belongs to the standard Levi. -/
noncomputable section
namespace Feit.TypeAWrapLeviNormalizationR9
open Matrix MatrixPermutationConjugationR3 GeneralLinearWeightCentralizerR6
open WeightCentralizerFrobeniusPowerR6 TypeARecursiveLeviFramesR9
open MatrixSemilinearBaseChangeR8 ClassicalConcreteTorusBaseChangeR8
open TypeAMonomialTorusChartsR9
variable (I L : Type) [Fintype I] [DecidableEq I] [Field L]
  (weight : I → ℤ) (w : Equiv.Perm I)
  (hw : ∀i j, weight (w i)=weight (w j) ↔ weight i=weight j)
  (b : Bool) (f : L ≃+* L) (H : centralizer I weight L)

/-- The wrap residual is in the actual Levi by construction. -/
def normalizedInner : centralizer I weight L :=
  (action I L weight w hw b f H)⁻¹

theorem normalizedInner_mul_permutation :
    (normalizedInner I L weight w hw b f H).val*permutationUnit L w =
      permutationUnit L w*(word I L f.toRingHom b H.val)⁻¹ := by
  change (ambient I L w b f H.val)⁻¹*permutationUnit L w=_
  rw [ambient_eq_frobenius]
  change (permutationUnit L w*word I L f.toRingHom b H.val*(permutationUnit L w)⁻¹)⁻¹*
    permutationUnit L w=_
  group

/-- An actual external last-frame residual gives the normalized raw inner. -/
theorem normalized_residual (C0 Y : GeneralLinearGroup I L)
    (hwrap : C0⁻¹*Y*word I L f.toRingHom b (C0*H.val)=permutationUnit L w) :
    C0⁻¹*Y*word I L f.toRingHom b C0 =
      (normalizedInner I L weight w hw b f H).val*permutationUnit L w := by
  have hs : (C0⁻¹*Y*word I L f.toRingHom b C0)*word I L f.toRingHom b H.val=
      permutationUnit L w := by
    simpa only [map_mul,mul_assoc] using hwrap
  calc
    _=((C0⁻¹*Y*word I L f.toRingHom b C0)*word I L f.toRingHom b H.val)*
        (word I L f.toRingHom b H.val)⁻¹ := by group
    _=permutationUnit L w*(word I L f.toRingHom b H.val)⁻¹ := by rw [hs]
    _=_ := (normalizedInner_mul_permutation I L weight w hw b f H).symm

theorem normalized_frame_residual :
    (normalizedInner I L weight w hw b f H).val*
      frobenius I L f.toRingHom b w H.val=1 := by
  change (ambient I L w b f H.val)⁻¹*frobenius I L f.toRingHom b w H.val=1
  rw [ambient_eq_frobenius]
  exact inv_mul_cancel _

section Polynomial
variable [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p] (k : ℕ)

/-- The normalized wrap returns the actual H chart to the identity chart. -/
theorem normalized_wrap_chart (A : Type) [CommRing A] [Algebra L A] (t : I → Aˣ) :
    GeneralLinearGroup.map (algebraMap L A)
        (normalizedInner I L weight w hw b (iterateFrobeniusEquiv L p k) H).val*
      TypeATorusForwardConjugationR8.matrixWord L I p k b w A
        (GeneralLinearGroup.map (algebraMap L A) H.val*diagonalUnit A I t*
          (GeneralLinearGroup.map (algebraMap L A) H.val)⁻¹)*
      (GeneralLinearGroup.map (algebraMap L A)
        (normalizedInner I L weight w hw b (iterateFrobeniusEquiv L p k) H).val)⁻¹ =
      diagonalUnit A I (diagonalAction I A
        (SpecialLinearPolynomialActionsR8.scalarPower L p k A) b w t) := by
  have hd : diagonalUnit L I (fun _=>(1:Lˣ))=1 := by
    apply Units.ext
    exact Matrix.diagonal_one
  have hp : permutationUnit L (1:Equiv.Perm I)=1 :=
    map_one ((Matrix.permMatrixHom (R:=L) (n:=I)).toHomUnits)
  have hr : (1:GeneralLinearGroup I L)⁻¹*
      (normalizedInner I L weight w hw b (iterateFrobeniusEquiv L p k) H).val*
      frobenius I L (iterateFrobeniusEquiv L p k).toRingHom b w H.val=
      diagonalUnit L I (fun _=>(1:Lˣ))*permutationUnit L (1:Equiv.Perm I) := by
    simpa only [hd,hp,inv_one,one_mul,mul_one] using
      normalized_frame_residual I L weight w hw b (iterateFrobeniusEquiv L p k) H
  have hf (x : L) : SpecialLinearPolynomialActionsR8.scalarPower L p k A (algebraMap L A x)=
      algebraMap L A (iterateFrobeniusEquiv L p k x) :=
    (map_pow (algebraMap L A) x (p^k)).symm
  have h := TypeAMonomialTorusBaseChangeR9.base_chart I L
    (iterateFrobeniusEquiv L p k).toRingHom b w 1
    (normalizedInner I L weight w hw b (iterateFrobeniusEquiv L p k) H).val
    H.val 1 (fun _=>(1:Lˣ)) hr A (SpecialLinearPolynomialActionsR8.scalarPower L p k A) hf t
  simpa only [TypeATorusForwardConjugationR8.matrixWord,map_one,inv_one,one_mul,mul_one] using h

end Polynomial
end Feit.TypeAWrapLeviNormalizationR9
