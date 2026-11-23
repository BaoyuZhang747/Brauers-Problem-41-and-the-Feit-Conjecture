import Feit.SpecialLinearPrimeWordRelationsR8
import Feit.StandardKernelSchemeActionR8

/-! Exact polynomial composition with a genuine inner/graph kernel action.
The positive coefficient exponent and complete ordered matrix norm remain
literal; no finite-point comparison identifies these scheme morphisms. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.SpecialLinearPrimeKernelCompositeR8
open SpecialLinearInnerGraphSchemeR8 SpecialLinearPrimeWordRelationsR8
open CorrectedAutomorphismNormR6
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
  (p : ℕ) [Fact p.Prime] [CharP L p]
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _=>0)

theorem inner_graph_comp (N Z : GeneralLinearGroup I L) (q : Multiplicative (ZMod 2)) :
    (innerHom L I Z).hom ≫ (innerHom L I N*graphHom L I q).hom=
      (graphHom L I q).hom ≫ (innerHom L I (N*matrixGraphHom L I q Z)).hom := by
  have hq : graphHom L I q*innerHom L I Z=
      innerHom L I (matrixGraphHom L I q Z)*graphHom L I q := by
    rw [equivariance]
    group
  have h : innerHom L I N*graphHom L I q*innerHom L I Z=
      innerHom L I (N*matrixGraphHom L I q Z)*graphHom L I q := by
    rw [mul_assoc,hq,←mul_assoc,←map_mul]
  simpa only [Aut.Aut_mul_def,Iso.trans_hom,Category.assoc] using
    congrArg (fun a : Aut G=>a.hom) h

theorem kernel_after_power (k m : ℕ) (Y N : GeneralLinearGroup I L)
    (q : Multiplicative (ZMod 2)) :
    ((End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k false 1 Y))^m) ≫
      (innerHom L I N*graphHom L I q).hom=
    SpecialLinearPolynomialSchemeR8.power L I p (k*m) ≫
      (graphHom L I q).hom ≫
        (innerHom L I (N*matrixGraphHom L I q
          (orderedNorm (StandardUnitaryMatrixActionsR7.matrixAction L
            (iterateFrobeniusEquiv L p k) false) Y m))).hom := by
  rw [corrected_power,word_power]
  simp only [Bool.false_eq_true,↓reduceIte,one_pow,one_mul]
  rw [Category.assoc,inner_graph_comp]

theorem power_graph_word (k : ℕ) (b : Bool) :
    SpecialLinearPolynomialSchemeR8.power L I p k ≫
      ((graphHom L I (Multiplicative.ofAdd (1:ZMod 2)))^(if b then 1 else 0)).hom=
    SpecialLinearPolynomialSchemeR8.word L I p k b 1 := by
  have hq : graphHom L I (Multiplicative.ofAdd (1:ZMod 2))=graphAut L I := by
    change (if Multiplicative.ofAdd (1:ZMod 2)=1 then 1 else graphAut L I)=_
    exact if_neg (by decide)
  rw [hq]
  have hh := word_product L I p k b
  cases b
  · change SpecialLinearPolynomialSchemeR8.power L I p k ≫ 𝟙 G=
      SpecialLinearPolynomialSchemeR8.word L I p k false 1
    rw [Category.comp_id]
    change SpecialLinearPolynomialSchemeR8.word L I p k false 1=
      SpecialLinearPolynomialSchemeR8.power L I p k at hh
    exact hh.symm
  · change SpecialLinearPolynomialSchemeR8.power L I p k ≫
      SpecialLinearPolynomialSchemeR8.graph L I=SpecialLinearPolynomialSchemeR8.word L I p k true 1
    change SpecialLinearPolynomialSchemeR8.word L I p k true 1=
      SpecialLinearPolynomialSchemeR8.power L I p k ≫ SpecialLinearPolynomialSchemeR8.graph L I at hh
    exact hh.symm

end Feit.SpecialLinearPrimeKernelCompositeR8
