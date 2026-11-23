import Feit.SpecialLinearPrimePowerDefectR8
import Feit.TypeAMatrixWordReturnR9

/-! The literal graph-adjusted wrap is the original corrected scheme word
followed by the inverse of its actual ordered-norm defect. The proof uses
the existing all-algebra inner/graph scheme laws; no Frobenius is inverted. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAPrimeGraphWrapSchemeR10
open SpecialLinearInnerGraphSchemeR8 SpecialLinearPrimePowerDefectR8
open SpecialLinearPrimeWordRelationsR8 TypeAPrimeGraphWrapChartsR9
open WeightCentralizerFrobeniusPowerR6 WeightCentralizerActionPowersR7
open CorrectedAutomorphismNormR6
variable (L I : Type) [Field L] [IsAlgClosed L] [Fintype I] [DecidableEq I]
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _=>0)

theorem graphPart_mul (a b : Bool) :
    graphPart L I a*graphPart L I b=graphPart L I (Bool.xor a b) := by
  cases a with
  | false => cases b <;> exact one_mul _
  | true =>
    cases b with
    | false => exact mul_one _
    | true => exact graph_square L I

theorem graphPart_inv (b : Bool) : (graphPart L I b)⁻¹=graphPart L I b := by
  cases b
  · simp [graphPart]
  · change (graphAut L I)⁻¹=graphAut L I
    calc
      (graphAut L I)⁻¹=(graphAut L I)⁻¹*(graphAut L I*graphAut L I) := by
        rw [graph_square,mul_one]
      _=graphAut L I := by group

theorem graphPart_power (b : Bool) (N : ℕ) :
    graphPart L I b^N=graphPart L I (powerGraph b N) := by
  induction N with
  | zero =>
    rw [pow_zero,powerGraph_even b 0 ⟨0,rfl⟩]
    rfl
  | succ N ih =>
    rw [pow_succ',ih,graphPart_mul,TypeAMatrixWordReturnR9.graph_power_succ]

theorem graphPart_inner (b : Bool) (C : GeneralLinearGroup I L) :
    graphPart L I b*innerHom L I C=
      innerHom L I (optionalGraph I L b C)*graphPart L I b := by
  cases b
  · simp [graphPart,optionalGraph]
  · exact graph_inner L I C

theorem defect_part (N : ℕ) (b epsilon : Bool) :
    graphPart L I b^N*(graphPart L I epsilon)⁻¹=
      graphPart L I (defectGraph N b epsilon) := by
  rw [graphPart_power,graphPart_inv,graphPart_mul]
  rfl

variable (p : ℕ) [Fact p.Prime] [CharP L p]

theorem wrapInner_eq (k N : ℕ) (b epsilon : Bool) (Y : GeneralLinearGroup I L) :
    wrapInner I L p k N b epsilon Y=
      optionalGraph I L (defectGraph N b epsilon)
        ((orderedNorm (StandardUnitaryMatrixActionsR7.matrixAction L
          (iterateFrobeniusEquiv L p k) b) Y N)⁻¹*Y) := by
  rw [wrapInner,graphCorrection_eq]
  change (optionalGraph I L (defectGraph N b epsilon))⁻¹ _=_
  rw [optionalGraph_inv]

theorem wrap_automorphism (k N : ℕ) (b epsilon : Bool) (Y : GeneralLinearGroup I L) :
    (sigma L I p k N b epsilon Y)⁻¹*innerHom L I Y*graphPart L I b=
      innerHom L I (wrapInner I L p k N b epsilon Y)*
        graphPart L I (wrapGraph N b epsilon) := by
  let S := orderedNorm (StandardUnitaryMatrixActionsR7.matrixAction L
    (iterateFrobeniusEquiv L p k) b) Y N
  have hs : sigma L I p k N b epsilon Y=innerHom L I S*
      graphPart L I (defectGraph N b epsilon) := by
    rw [sigma,mul_assoc,defect_part]
  rw [hs,_root_.mul_inv_rev,graphPart_inv,←map_inv]
  calc
    (graphPart L I (defectGraph N b epsilon)*(innerHom L I S⁻¹))*
        innerHom L I Y*graphPart L I b=
      (graphPart L I (defectGraph N b epsilon)*innerHom L I (S⁻¹*Y))*
        graphPart L I b := by rw [map_mul]; group
    _=innerHom L I (optionalGraph I L (defectGraph N b epsilon) (S⁻¹*Y))*
        graphPart L I (wrapGraph N b epsilon) := by
      rw [graphPart_inner,mul_assoc,graphPart_mul]
      rfl
    _=innerHom L I (wrapInner I L p k N b epsilon Y)*
        graphPart L I (wrapGraph N b epsilon) := by rw [wrapInner_eq]

theorem corrected_product (k : ℕ) (b : Bool) (Y : GeneralLinearGroup I L) :
    End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y)=
      Aut.toEnd G (innerHom L I Y*graphPart L I b)*
        End.of (SpecialLinearPolynomialSchemeR8.power L I p k) := by
  change Aut.toEnd G (innerHom L I Y)*
    End.of (SpecialLinearPolynomialSchemeR8.word L I p k b 1)=_
  rw [word_product,←graphPart_toEnd,map_mul,mul_assoc]

theorem wrap_morphism (k N : ℕ) (b epsilon : Bool) (Y : GeneralLinearGroup I L) :
    SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k
      (wrapGraph N b epsilon) 1 (wrapInner I L p k N b epsilon Y)=
    SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y ≫
      (sigma L I p k N b epsilon Y).inv := by
  change End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k
    (wrapGraph N b epsilon) 1 (wrapInner I L p k N b epsilon Y))=
      Aut.toEnd G ((sigma L I p k N b epsilon Y)⁻¹)*
        End.of (SpecialLinearCorrectedPrimeSchemeR8.morphism L I p k b 1 Y)
  calc
    _=Aut.toEnd G (innerHom L I (wrapInner I L p k N b epsilon Y)*
        graphPart L I (wrapGraph N b epsilon))*
        End.of (SpecialLinearPolynomialSchemeR8.power L I p k) :=
      corrected_product L I p k (wrapGraph N b epsilon) (wrapInner I L p k N b epsilon Y)
    _=Aut.toEnd G ((sigma L I p k N b epsilon Y)⁻¹*innerHom L I Y*graphPart L I b)*
        End.of (SpecialLinearPolynomialSchemeR8.power L I p k) := by rw [wrap_automorphism]
    _=_ := by rw [corrected_product]; simp only [map_mul,mul_assoc]

end Feit.TypeAPrimeGraphWrapSchemeR10
