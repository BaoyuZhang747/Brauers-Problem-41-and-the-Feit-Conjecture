import Feit.GroupSchemeFixedPointActionR8
import Feit.AlgebraicSchemeBasePointsR8
import Feit.StandardRegularPrimeFrobeniusR8
import Feit.StandardLinearFixedPointsR6
import Feit.StandardUnitaryFixedPointsR6

/-! The actual standard polynomial Frobenius fixed rational points are
exactly the original finite SL/SU. The SAME coefficient embedding and
literal matrix inclusion are retained; no Lang or density input is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.StandardSpecialSchemeFixedPointsR8
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open SpecialLinearAmbientSchemeR6 FiniteFieldFixedMatricesR3

section General
variable (L I : Type) [Field L] [Fintype I] [DecidableEq I]
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _=>0)
local notation "A" => CommAlgCat.of L L

def matrixEquiv : (base L ⟶ (G).X)≃*SpecialLinearGroup I L :=
  (AlgebraicSchemeBasePointsR8.pointEquiv L G).symm.trans (ambientPointEquiv L I A)

def matrixHom : (base L ⟶ (G).X)→*GeneralLinearGroup I L :=
  SpecialLinearGroup.toGL.comp (matrixEquiv L I).toMonoidHom

theorem matrixHom_injective : Function.Injective (matrixHom L I) :=
  SpecialLinearGroup.toGL_injective.comp (matrixEquiv L I).injective

theorem matrixHom_pointEquiv
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (G).X) :
    matrixHom L I (AlgebraicSchemeBasePointsR8.pointEquiv L G x)=
      SpecialLinearGroup.toGL (ambientPointEquiv L I A x) := by
  change SpecialLinearGroup.toGL (ambientPointEquiv L I A
    ((AlgebraicSchemeBasePointsR8.pointEquiv L G).symm
      (AlgebraicSchemeBasePointsR8.pointEquiv L G x)))=_
  rw [MulEquiv.symm_apply_apply]

def matrixFixed (phi : MulAut (GeneralLinearGroup I L)) : Subgroup (GeneralLinearGroup I L) :=
  LangFixedTransporterR3.fixedSubgroup phi ⊓ (GeneralLinearGroup.det (n:=I) (R:=L)).ker

variable (S : End (SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _=>0))) (phi : MulAut (GeneralLinearGroup I L))
  (hs : ∀x : base L ⟶ (SpecialLinearCentralizerSchemeR6.specialGroup L I (fun _=>0)).X,matrixHom L I (pointEnd L S x)=phi (matrixHom L I x))

def fixedMatrixHom : fixedPoints L S→*matrixFixed L I phi where
  toFun x := ⟨matrixHom L I x.val,by
    refine ⟨?_,?_⟩
    · change phi (matrixHom L I x.val)=matrixHom L I x.val
      have hx : pointEnd L S x.val=x.val := x.property
      rw [←hs,hx]
    · change GeneralLinearGroup.det (SpecialLinearGroup.toGL (matrixEquiv L I x.val))=1
      apply Units.ext
      exact (matrixEquiv L I x.val).property⟩
  map_one' := Subtype.ext (map_one (matrixHom L I))
  map_mul' x y := Subtype.ext (map_mul (matrixHom L I) x.val y.val)

theorem fixedMatrixHom_bijective : Function.Bijective (fixedMatrixHom L I S phi hs) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply matrixHom_injective L I
    exact congrArg Subtype.val hxy
  · intro g
    have hd : g.val.val.det=1 := by
      have hh : GeneralLinearGroup.det g.val=1 := g.property.2
      exact congrArg Units.val hh
    let s : SpecialLinearGroup I L := ⟨g.val.val,hd⟩
    have hsg : SpecialLinearGroup.toGL s=g.val := Units.ext rfl
    let x := (matrixEquiv L I).symm s
    have hx : matrixHom L I x=g.val := by
      change SpecialLinearGroup.toGL ((matrixEquiv L I) ((matrixEquiv L I).symm s))=g.val
      rw [MulEquiv.apply_symm_apply,hsg]
    have hfix : pointEnd L S x=x := by
      apply matrixHom_injective L I
      rw [hs,hx]
      exact g.property.1
    exact ⟨⟨x,hfix⟩,Subtype.ext hx⟩

def fixedMatrixEquiv : fixedPoints L S≃*matrixFixed L I phi :=
  MulEquiv.ofBijective (fixedMatrixHom L I S phi hs) (fixedMatrixHom_bijective L I S phi hs)

theorem fixedMatrixEquiv_value (x : fixedPoints L S) :
    (fixedMatrixEquiv L I S phi hs x).val=matrixHom L I x.val := rfl
end General

section Formula
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n p f : ℕ) [Fact p.Prime] [CharP L p]
  (hq : Nat.card F=p^f)
local notation "G" => SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)
local notation "A" => CommAlgCat.of L L

include hq in
theorem power_toGL (s : SpecialLinearGroup (Fin n) L) :
    SpecialLinearGroup.toGL (SpecialLinearPolynomialActionsR8.power L (Fin n) p f L s)=
      MatrixGraphFrobeniusR3.coefficients (qFrobeniusEquiv F L) (SpecialLinearGroup.toGL s) := by
  apply Units.ext
  ext i j
  change s.val i j^(p^f)=qFrobeniusEquiv F L (s.val i j)
  rw [qFrobeniusEquiv_apply,hq]

include hq in
theorem operation_toGL (b : Bool) (s : SpecialLinearGroup (Fin n) L) :
    SpecialLinearGroup.toGL
      (SpecialLinearFrobeniusConjugacySchemeR8.operation L (Fin n) p f b L 1 s)=
      StandardUnitaryMatrixActionsR7.matrixAction L (qFrobeniusEquiv F L) b
        (SpecialLinearGroup.toGL s) := by
  unfold SpecialLinearFrobeniusConjugacySchemeR8.operation
  rw [SpecialLinearPolynomialActionsR8.reindex_one]
  cases b
  · exact power_toGL F L n p f hq s
  · change SpecialLinearGroup.toGL
      (SpecialLinearCorrectedGraphR6.inverseTransposeValue (Fin n) L _)=_
    rw [SpecialLinearCorrectedGraphR6.inverseTransposeValue_toGL,
      power_toGL F L n p f hq]
    rfl

include hq in
theorem matrix_word_affine (b : Bool)
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (G).X) :
    SpecialLinearGroup.toGL (ambientPointEquiv L (Fin n) A
      (x ≫ (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f b 1).hom.hom))=
      StandardUnitaryMatrixActionsR7.matrixAction L (qFrobeniusEquiv F L) b
        (SpecialLinearGroup.toGL (ambientPointEquiv L (Fin n) A x)) := by
  rw [SpecialLinearPolynomialSchemeR8.word_point]
  exact operation_toGL F L n p f hq b _

include hq in
theorem matrix_word (b : Bool) (x : base L ⟶ (G).X) :
    matrixHom L (Fin n) (pointEnd L (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f b 1) x)=
      StandardUnitaryMatrixActionsR7.matrixAction L (qFrobeniusEquiv F L) b (matrixHom L (Fin n) x) := by
  obtain ⟨y,rfl⟩ := (AlgebraicSchemeBasePointsR8.pointEquiv L G).surjective x
  change matrixHom L (Fin n) (AlgebraicSchemeBasePointsR8.pointEquiv L G y ≫
    (SpecialLinearPolynomialSchemeR8.word L (Fin n) p f b 1).hom.hom)=_
  rw [←AlgebraicSchemeBasePointsR8.pointEquiv_natural,
    matrixHom_pointEquiv,matrixHom_pointEquiv]
  exact matrix_word_affine F L n p f hq b y
end Formula

namespace Linear
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n p f : ℕ) [Fact p.Prime] [CharP L p]
  (hq : Nat.card F=p^f)
local notation "S" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f false 1

def originalEquiv : SpecialLinearGroup (Fin n) F≃*fixedPoints L S :=
  (StandardLinearFixedPointsR6.specialEquiv F L n).trans
    (fixedMatrixEquiv L (Fin n) S (FiniteClassicalLangStatementR6.linearFrobenius F L n)
      (matrix_word F L n p f hq false)).symm

theorem originalEquiv_matrix (g : SpecialLinearGroup (Fin n) F) :
    matrixHom L (Fin n) (originalEquiv F L n p f hq g).val=
      unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL g) := by
  have hh := congrArg Subtype.val
    ((fixedMatrixEquiv L (Fin n) S (FiniteClassicalLangStatementR6.linearFrobenius F L n)
      (matrix_word F L n p f hq false)).apply_symm_apply
        (StandardLinearFixedPointsR6.specialEquiv F L n g))
  exact hh
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F K L : Type) [Field F] [Finite F] [Field K] [Field L] [IsAlgClosed L]
  [Algebra F K] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hquad : Module.finrank F K=2) (e : K→ₐ[F]L) (n p f : ℕ)
  [Fact p.Prime] [CharP L p] (hq : Nat.card F=p^f)
local notation "S" => SpecialLinearPolynomialSchemeR8.word L (Fin n) p f true 1

include hq in
theorem fixed_square (x : base L ⟶ (SpecialLinearCentralizerSchemeR6.specialGroup L (Fin n) (fun _=>0)).X) :
    matrixHom L (Fin n) (pointEnd L S x)=
      StandardUnitaryFixedPointsR6.standardF F L n (matrixHom L (Fin n) x) := by
  rw [matrix_word F L n p f hq,StandardUnitaryFixedPointsR6.standardF_apply]
  rfl

def originalEquiv : standardSU F K hquad n≃*fixedPoints L S :=
  (StandardUnitaryFixedPointsR6.specialEquiv F L n K hquad e).trans
    (fixedMatrixEquiv L (Fin n) S (StandardUnitaryFixedPointsR6.standardF F L n)
      (fixed_square F L n p f hq)).symm

theorem originalEquiv_matrix (g : standardSU F K hquad n) :
    matrixHom L (Fin n) (originalEquiv F K L hquad e n p f hq g).val=
      unitEmbedding e.toRingHom g.val := by
  have hh := congrArg Subtype.val
    ((fixedMatrixEquiv L (Fin n) S (StandardUnitaryFixedPointsR6.standardF F L n)
      (fixed_square F L n p f hq)).apply_symm_apply
        (StandardUnitaryFixedPointsR6.specialEquiv F L n K hquad e g))
  exact hh
end Unitary
end Feit.StandardSpecialSchemeFixedPointsR8
