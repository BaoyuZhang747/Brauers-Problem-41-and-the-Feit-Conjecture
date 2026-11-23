import Feit.SourceLeviFrobeniusSchemeR8
import Feit.SourceLinearConcretePrimalR7
import Feit.SourceUnitaryConcretePrimalR7
import Feit.StandardSpecialSchemeCoordinatesR8
import Feit.ClassicalBlockPolynomialFrobeniusR8

/-! The full fixed-point group of the actual source Levi Frobenius is the
original rational M, with the SAME Lang conjugator and coefficient embedding.
The closed inclusion square identifies its embedding into the original N.
Only literal matrix fixedness is used; no density or lower Lang premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Matrix
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceLeviSchemeFixedPointsR8
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open SpecialLinearCentralizerSchemeR6 SpecialLinearWeightBlocksR6
open ClassicalBlockRationalDLInterfaceR7 FiniteFieldFixedMatricesR3

section Matrix
variable (L I : Type) [Field L] [Fintype I] [DecidableEq I] (w : I→ℤ)
local notation "M" => specialGroup L I w
local notation "A" => CommAlgCat.of L L

def matrixEquiv : (base L ⟶ (M).X)≃*specialCentralizer I w L :=
  (AlgebraicSchemeBasePointsR8.pointEquiv L M).symm.trans (pointEquiv L I w A)

def matrixHom : (base L ⟶ (M).X)→*GeneralLinearGroup I L :=
  SpecialLinearGroup.toGL.comp ((specialCentralizer I w L).subtype.comp (matrixEquiv L I w).toMonoidHom)

theorem matrixHom_injective : Function.Injective (matrixHom L I w) :=
  SpecialLinearGroup.toGL_injective.comp (Subtype.val_injective.comp (matrixEquiv L I w).injective)

theorem matrixHom_pointEquiv
    (x : (algSpec (CommRingCat.of L)).obj (op A) ⟶ (M).X) :
    matrixHom L I w (AlgebraicSchemeBasePointsR8.pointEquiv L M x)=
      SpecialLinearGroup.toGL (pointEquiv L I w A x).val := by
  change SpecialLinearGroup.toGL (pointEquiv L I w A
    ((AlgebraicSchemeBasePointsR8.pointEquiv L M).symm
      (AlgebraicSchemeBasePointsR8.pointEquiv L M x))).val=_
  rw [MulEquiv.symm_apply_apply]

theorem matrixHom_inclusion (C : GeneralLinearGroup I L) (x : base L ⟶ (M).X) :
    StandardSpecialSchemeFixedPointsR8.matrixHom L I
      (x ≫ (SpecialLinearConjugateAmbientSchemeR8.inclusion L I w C).hom.hom)=
      C*matrixHom L I w x*C⁻¹ := by
  obtain ⟨y,rfl⟩ := (AlgebraicSchemeBasePointsR8.pointEquiv L M).surjective x
  rw [←AlgebraicSchemeBasePointsR8.pointEquiv_natural,
    StandardSpecialSchemeFixedPointsR8.matrixHom_pointEquiv,matrixHom_pointEquiv,
    SpecialLinearConjugateAmbientSchemeR8.inclusion_point_toGL]
  have hC : GeneralLinearInnerSchemeR7.baseMatrix L I C L=C := by
    apply Units.ext
    ext i j
    rfl
  rw [hC]
end Matrix

section Rational
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (D : BlockDatum F L)
local notation "M" => specialGroup L (Fin D.n) D.weight
variable (S : End (specialGroup L (Fin D.n) D.weight))
  (hs : ∀x : base L ⟶ (specialGroup L (Fin D.n) D.weight).X,
    matrixHom L (Fin D.n) D.weight (pointEnd L S x)=
      matrixFrobenius F L D.n D.permutation D.graph (matrixHom L (Fin D.n) D.weight x))

def fixedRationalHom : fixedPoints L S→*rationalGroup F L D true where
  toFun x := ⟨matrixHom L (Fin D.n) D.weight x.val,by
    refine ⟨⟨?_,?_⟩,?_⟩
    · change GeneralLinearGroup.det (SpecialLinearGroup.toGL (matrixEquiv L (Fin D.n) D.weight x.val).val)=1
      exact Units.ext (matrixEquiv L (Fin D.n) D.weight x.val).val.property
    · change matrixFrobenius F L D.n D.permutation D.graph (matrixHom L (Fin D.n) D.weight x.val)=_
      have hx : pointEnd L S x.val=x.val := x.property
      rw [←hs,hx]
      rfl
    · exact (matrixEquiv L (Fin D.n) D.weight x.val).property⟩
  map_one' := Subtype.ext (map_one (matrixHom L (Fin D.n) D.weight))
  map_mul' x y := Subtype.ext (map_mul (matrixHom L (Fin D.n) D.weight) x.val y.val)

theorem fixedRationalHom_bijective : Function.Bijective (fixedRationalHom F L D S hs) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply matrixHom_injective L (Fin D.n) D.weight
    exact congrArg Subtype.val hxy
  · intro g
    have hd : g.val.val.det=1 := congrArg Units.val g.property.1.1
    let s : SpecialLinearGroup (Fin D.n) L := ⟨g.val.val,hd⟩
    have hsg : SpecialLinearGroup.toGL s=g.val := Units.ext rfl
    have hm : s∈specialCentralizer (Fin D.n) D.weight L := by
      change SpecialLinearGroup.toGL s∈GeneralLinearWeightCentralizerR6.centralizer (Fin D.n) D.weight L
      rw [hsg]
      exact g.property.2
    let x := (matrixEquiv L (Fin D.n) D.weight).symm ⟨s,hm⟩
    have hx : matrixHom L (Fin D.n) D.weight x=g.val := by
      change SpecialLinearGroup.toGL ((matrixEquiv L (Fin D.n) D.weight)
        ((matrixEquiv L (Fin D.n) D.weight).symm ⟨s,hm⟩)).val=g.val
      rw [MulEquiv.apply_symm_apply,hsg]
    have hfix : pointEnd L S x=x := by
      apply matrixHom_injective L (Fin D.n) D.weight
      rw [hs,hx]
      exact g.property.1.2
    exact ⟨⟨x,hfix⟩,Subtype.ext hx⟩

def fixedRationalEquiv : fixedPoints L S≃*rationalGroup F L D true :=
  MulEquiv.ofBijective (fixedRationalHom F L D S hs) (fixedRationalHom_bijective F L D S hs)

theorem fixedRationalEquiv_symm_matrix (g : rationalGroup F L D true) :
    matrixHom L (Fin D.n) D.weight ((fixedRationalEquiv F L D S hs).symm g).val=g.val :=
  congrArg Subtype.val ((fixedRationalEquiv F L D S hs).apply_symm_apply g)
end Rational

namespace Linear
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
  (p : ℕ) [Fact p.Prime] [CharP L p] (f : ℕ) (hq : Nat.card F=p^f)
  (w : Index L (scalarFrobenius F L) d n lam→ℤ)
  (hw : ∀i j,w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceLinearFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)
local notation "D" => SourceLinearConcreteDualR7.datum F L d n lam hn w hw
local notation "WF" => w ∘ (SourceLinearFixedReindexR6.indexEquiv F L d n lam).symm
local notation "FM" => SourceLeviFrobeniusSchemeR8.Linear.lowerF F L d n lam hn hLang p f hq w hw
local notation "M" => specialGroup L (Fin n) WF
local notation "C" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "v" => SourceStandardFrobeniusIndexR7.Linear.standardIndex F L d n lam

theorem lowerF_matrix (x : base L ⟶ (M).X) :
    matrixHom L (Fin n) WF (pointEnd L FM x)=
      matrixFrobenius F L n v false (matrixHom L (Fin n) WF x) := by
  obtain ⟨y,rfl⟩ := (AlgebraicSchemeBasePointsR8.pointEquiv L M).surjective x
  change matrixHom L (Fin n) WF (AlgebraicSchemeBasePointsR8.pointEquiv L M y ≫ (FM).hom.hom)=_
  rw [←AlgebraicSchemeBasePointsR8.pointEquiv_natural,matrixHom_pointEquiv,matrixHom_pointEquiv]
  rw [SourceLeviFrobeniusSchemeR8.Linear.lowerF_point]
  exact ClassicalBlockPolynomialFrobeniusR8.operation_toGL F L p f hq n v false _

local notation "MM" => SourceLinearRationalWeightSubgroupR6.rationalM F L d n lam hn hLang w
local notation "std" => SourceLinearConcretePrimalR7.lowerStandardEquiv F L d n lam hn w hw hLang
local notation "eta" => StandardSpecialSchemeCoordinatesR8.Linear.embedding F L n p f hq

def originalEquiv : MM≃*fixedPoints L FM :=
  (std).symm.trans (fixedRationalEquiv F L D FM
    (lowerF_matrix F L d n lam hn hLang p f hq w hw)).symm

theorem originalEquiv_matrix (g : MM) :
    matrixHom L (Fin n) WF (originalEquiv F L d n lam hn hLang p f hq w hw g).val=
      ((std).symm g).val :=
  fixedRationalEquiv_symm_matrix F L D FM
    (lowerF_matrix F L d n lam hn hLang p f hq w hw) ((std).symm g)

theorem originalEquiv_inclusion (g : MM) :
    (originalEquiv F L d n lam hn hLang p f hq w hw g).val ≫
      (SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n) WF C).hom.hom=eta g.val := by
  apply StandardSpecialSchemeFixedPointsR8.matrixHom_injective L (Fin n)
  rw [matrixHom_inclusion,originalEquiv_matrix]
  change C*(show GeneralLinearGroup (Fin n) L from ((std).symm g).val)*C⁻¹=
    StandardSpecialSchemeFixedPointsR8.matrixHom L (Fin n)
      (StandardSpecialSchemeFixedPointsR8.Linear.originalEquiv F L n p f hq g.val).val
  rw [StandardSpecialSchemeFixedPointsR8.Linear.originalEquiv_matrix]
  have hh := SourceLinearConcretePrimalR7.standard_embedding F L d n lam hn w hw hLang
    ⟨((std).symm g).val,((std).symm g).property.1⟩
  rw [←SourceLinearConcretePrimalR7.lower_inclusion] at hh
  have he := congrArg Subtype.val ((std).apply_symm_apply g)
  rw [he] at hh
  exact hh.symm
end Linear

namespace Unitary
open FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelProjectiveCentralizerR6 CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
  (p : ℕ) [Fact p.Prime] [CharP L p] (f : ℕ) (hq : Nat.card F=p^f)
  (w : Index L (inverseFrobenius F L) d n lam→ℤ)
  (hw : ∀i j,w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam i)=
    w (SourceUnitaryFrobeniusCentralizerR6.frobeniusIndex F L d n lam j) ↔w i=w j)
local notation "D" => SourceUnitaryConcreteDualR7.datum F L d n lam hn w hw
local notation "WF" => w ∘ (SourceUnitaryFixedReindexR6.indexEquiv F L d n lam).symm
local notation "FM" => SourceLeviFrobeniusSchemeR8.Unitary.lowerF F L d n lam hn hLang p f hq w hw
local notation "M" => specialGroup L (Fin n) WF
local notation "C" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "v" => SourceStandardFrobeniusIndexR7.Unitary.standardIndex F L d n lam

theorem lowerF_matrix (x : base L ⟶ (M).X) :
    matrixHom L (Fin n) WF (pointEnd L FM x)=
      matrixFrobenius F L n v true (matrixHom L (Fin n) WF x) := by
  obtain ⟨y,rfl⟩ := (AlgebraicSchemeBasePointsR8.pointEquiv L M).surjective x
  change matrixHom L (Fin n) WF (AlgebraicSchemeBasePointsR8.pointEquiv L M y ≫ (FM).hom.hom)=_
  rw [←AlgebraicSchemeBasePointsR8.pointEquiv_natural,matrixHom_pointEquiv,matrixHom_pointEquiv]
  rw [SourceLeviFrobeniusSchemeR8.Unitary.lowerF_point]
  exact ClassicalBlockPolynomialFrobeniusR8.operation_toGL F L p f hq n v true _

variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K→ₐ[F]L)

local notation "MM" => SourceUnitaryRationalSubgroupR6.rationalM F L d n lam hn hLang K hquad e w
local notation "std" => SourceUnitaryConcretePrimalR7.lowerStandardEquiv F L d n lam hn w hw hLang K hquad e
local notation "eta" => StandardSpecialSchemeCoordinatesR8.Unitary.embedding F K L hquad e n p f hq

def originalEquiv : MM≃*fixedPoints L FM :=
  (std).symm.trans (fixedRationalEquiv F L D FM
    (lowerF_matrix F L d n lam hn hLang p f hq w hw)).symm

theorem originalEquiv_matrix (g : MM) :
    matrixHom L (Fin n) WF (originalEquiv F L d n lam hn hLang p f hq w hw K hquad e g).val=
      ((std).symm g).val :=
  fixedRationalEquiv_symm_matrix F L D FM
    (lowerF_matrix F L d n lam hn hLang p f hq w hw) ((std).symm g)

theorem originalEquiv_inclusion (g : MM) :
    (originalEquiv F L d n lam hn hLang p f hq w hw K hquad e g).val ≫
      (SpecialLinearConjugateAmbientSchemeR8.inclusion L (Fin n) WF C).hom.hom=eta g.val := by
  apply StandardSpecialSchemeFixedPointsR8.matrixHom_injective L (Fin n)
  rw [matrixHom_inclusion,originalEquiv_matrix]
  change C*(show GeneralLinearGroup (Fin n) L from ((std).symm g).val)*C⁻¹=
    StandardSpecialSchemeFixedPointsR8.matrixHom L (Fin n)
      (StandardSpecialSchemeFixedPointsR8.Unitary.originalEquiv F K L hquad e n p f hq g.val).val
  rw [StandardSpecialSchemeFixedPointsR8.Unitary.originalEquiv_matrix]
  have hh := SourceUnitaryConcretePrimalR7.standard_embedding F L d n lam hn w hw hLang K hquad e
    ⟨((std).symm g).val,((std).symm g).property.1⟩
  rw [←SourceUnitaryConcretePrimalR7.lower_inclusion] at hh
  have he := congrArg Subtype.val ((std).apply_symm_apply g)
  rw [he] at hh
  exact hh.symm
end Unitary

end Feit.SourceLeviSchemeFixedPointsR8
