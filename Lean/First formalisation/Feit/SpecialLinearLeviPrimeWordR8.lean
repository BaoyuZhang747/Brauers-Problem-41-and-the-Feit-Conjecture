import Feit.SpecialLinearLeviPolynomialR8
import Feit.SpecialLinearCorrectedPrimeSchemeR8

/-! The actual corrected prime-power word restricts to the SAME conjugated
source Levi. The actual base-field matrix equation and source-fiber condition
give every algebra-valued square; no finite-subfield or preservation premise. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.SpecialLinearLeviPrimeWordR8
open SpecialLinearWeightBlocksR6 SpecialLinearCentralizerSchemeR6
open SpecialLinearAmbientSchemeR6 SpecialLinearFrobeniusConjugacySchemeR8
open SpecialLinearLeviRestrictionR8 SpecialLinearLeviPolynomialR8
open GeneralLinearInnerSchemeR7 MatrixPermutationConjugationR3
variable (L : Type) [Field L] [IsAlgClosed L]
  (I : Type) [Fintype I] [DecidableEq I]
  (ell : ℕ) [Fact ell.Prime] [CharP L ell] (k : ℕ)
  (b : Bool) (e v : Equiv.Perm I) (Y C D : GeneralLinearGroup I L)
  (hC : Y*permutationUnit L e*
    StandardUnitaryMatrixActionsR7.matrixAction L (iterateFrobeniusEquiv L ell k) b C=
      C*D*permutationUnit L v)
  (w : I → ℤ)
  (hD : D∈GeneralLinearWeightCentralizerR6.centralizer I w L)
  (hv : ∀i j,w (v i)=w (v j) ↔ w i=w j)

theorem scalar_compatible (A : Type) [CommRing A] [Algebra L A] (x : L) :
    SpecialLinearPolynomialActionsR8.scalarPower L ell k A (algebraMap L A x)=
      algebraMap L A (iterateFrobeniusEquiv L ell k x) := by
  change (algebraMap L A x)^(ell^k)=algebraMap L A (x^(ell^k))
  rw [map_pow]

include hC in
theorem base_equation (A : Type) [CommRing A] [Algebra L A] :
    baseMatrix L I Y A*permutationUnit A e*
      MatrixSemilinearBaseChangeR8.word I A
        (SpecialLinearPolynomialActionsR8.scalarPower L ell k A) b (baseMatrix L I C A)=
    baseMatrix L I C A*baseMatrix L I D A*permutationUnit A v := by
  simp only [baseMatrix]
  rw [MatrixSemilinearBaseChangeR8.word_natural I L A
    (iterateFrobeniusEquiv L ell k).toRingHom
    (SpecialLinearPolynomialActionsR8.scalarPower L ell k A) (algebraMap L A)
    (scalar_compatible L ell k A) b C,MatrixSemilinearBaseChangeR8.word_field]
  have h := congrArg (GeneralLinearGroup.map (algebraMap L A)) hC
  simpa only [map_mul,MatrixSemilinearBaseChangeR8.permutation_map,baseMatrix] using h

include hC in
theorem all_algebra_square (A : Type) [CommRing A] [Algebra L A]
    (s : SpecialLinearGroup I A) :
    SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix L I Y A)
      (operation L I ell k b A e
        (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix L I C A) s))=
    SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix L I C A)
      (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix L I D A)
        (operation L I ell k b A v s)) := by
  apply SpecialLinearGroup.toGL_injective
  simp only [SpecialLinearConjugateCoordinatesR7.conjugation_toGL,operation_toGL]
  let X:=baseMatrix L I C A
  let Z:=baseMatrix L I Y A
  let T:=baseMatrix L I D A
  let P:=permutationUnit A e
  let Q:=permutationUnit A v
  let f:=MatrixSemilinearBaseChangeR8.word I A
    (SpecialLinearPolynomialActionsR8.scalarPower L ell k A) b
  have h : Z*P*f X=X*T*Q := base_equation L I ell k b e v Y C D hC A
  have hi := congrArg Inv.inv h
  simp only [_root_.mul_inv_rev,mul_assoc] at hi
  change Z*(P*f (X*SpecialLinearGroup.toGL s*X⁻¹)*P⁻¹)*Z⁻¹=
    X*(T*(Q*f (SpecialLinearGroup.toGL s)*Q⁻¹)*T⁻¹)*X⁻¹
  rw [map_mul,map_mul,map_inv]
  calc
    _=(Z*P*f X)*f (SpecialLinearGroup.toGL s)*((f X)⁻¹*(P⁻¹*Z⁻¹)) := by group
    _=_ := by rw [h,hi]; group

include hD hv in
theorem lower_operation_mem (A : Type) [CommRing A] [Algebra L A]
    (s : SpecialLinearGroup I A) (hs : s∈specialCentralizer I w A) :
    SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix L I D A)
      (operation L I ell k b A v s)∈specialCentralizer I w A := by
  have hd : baseMatrix L I D A∈GeneralLinearWeightCentralizerR6.centralizer I w A :=
    (GeneralLinearWeightCentralizerR6.map I w (algebraMap L A) ⟨D,hD⟩).property
  have ht := operation_mem L I ell k b w v hv A s hs
  change SpecialLinearGroup.toGL _∈GeneralLinearWeightCentralizerR6.centralizer I w A
  rw [SpecialLinearConjugateCoordinatesR7.conjugation_toGL]
  exact (GeneralLinearWeightCentralizerR6.centralizer I w A).mul_mem
    ((GeneralLinearWeightCentralizerR6.centralizer I w A).mul_mem hd ht)
    ((GeneralLinearWeightCentralizerR6.centralizer I w A).inv_mem hd)

include hC hD hv in
theorem preserves_word : Preserves L I w C
    (SpecialLinearCorrectedPrimeSchemeR8.morphism L I ell k b e Y) := by
  intro A f
  rw [←Category.assoc,SpecialLinearCorrectedPrimeSchemeR8.point,
    SpecialLinearConjugateAmbientSchemeR8.inclusion_point,
    all_algebra_square L I ell k b e v Y C D hC A,MulEquiv.symm_apply_apply]
  exact lower_operation_mem L I ell k b v D w hD hv A _ (pointEquiv L I w A f).property

def lowerWord : End (specialGroup L I w) :=
  restrict L I w C (SpecialLinearCorrectedPrimeSchemeR8.morphism L I ell k b e Y)
    (preserves_word L I ell k b e v Y C D hC w hD hv)

theorem lowerWord_square : lowerWord L I ell k b e v Y C D hC w hD hv ≫
    SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C=
    SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C ≫
      SpecialLinearCorrectedPrimeSchemeR8.morphism L I ell k b e Y :=
  restrict_square L I w C _ (preserves_word L I ell k b e v Y C D hC w hD hv)

theorem lowerWord_point (A : CommAlgCat L)
    (f : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (specialGroup L I w).X) :
    (pointEquiv L I w A (f ≫ (lowerWord L I ell k b e v Y C D hC w hD hv).hom.hom)).val=
    SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix L I D A)
      (operation L I ell k b A v (pointEquiv L I w A f).val) := by
  apply (SpecialLinearConjugateCoordinatesR7.conjugation I A (baseMatrix L I C A)).injective
  have hs := restrict_point_square L I w C _
    (preserves_word L I ell k b e v Y C D hC w hD hv) A f
  have h := congrArg (ambientPointEquiv L I A) hs
  rw [SpecialLinearConjugateAmbientSchemeR8.inclusion_point,
    SpecialLinearCorrectedPrimeSchemeR8.point,
    SpecialLinearConjugateAmbientSchemeR8.inclusion_point,
    all_algebra_square L I ell k b e v Y C D hC A] at h
  exact h

end Feit.SpecialLinearLeviPrimeWordR8
