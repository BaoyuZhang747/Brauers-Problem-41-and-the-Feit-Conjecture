import Feit.SpecialLinearConjugateLangR8
import Feit.ClassicalConcreteLowerImageR8
import Feit.ClassicalConcreteTorusEquivalenceR8
import Feit.ClassicalBlockReferenceInductionR8
import Feit.CompactSupportIsomorphismR8
import Feit.FiniteBimoduleContractionEquivalenceR8

/-! The geometric induction on the SAME Cp-image lower group. Its geometry
is the actual conjugated strict-radical Lang pullback. Its N times M action
is transported by the proved scheme isomorphism and literal matrix group
maps. The fixed published compact-support isomorphism and reference clauses
derive equality with source U.induction. Target D.weight is never substituted
for the chosen image, and no new induction covariance input is introduced. -/
noncomputable section
open Matrix CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ClassicalConcreteGeometricInductionR8
open MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 ClassicalBlockRationalDLInterfaceR7
open ClassicalCompactSupportInterfaceR8 ClassicalConcreteTorusEquivalenceR8
open VirtualFiberProduct
variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (ell : ℕ) [hp : Fact ell.Prime] [hchar : CharP L ell]
  (D : BlockDatum F L) (p : Equiv.Perm (Fin D.n)) (w : Fin D.n → ℤ)
  (hw : ∀i j,w (p i)=w (p j) ↔ w i=w j)
  (C : GeneralLinearGroup (Fin D.n) L)
  (hC : permutationUnit L D.permutation*matrixAction L (qFrobeniusEquiv F L) D.graph C=
    C*permutationUnit L p)
  (r : ℕ) (hq : Nat.card F=ell^r)
  (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement L)
  (hOrbit : ReducedOrbitImmersionInputR8.Statement L)
local notation "Ds" => ClassicalBlockConcreteDatumR7.blockDatum F L D.n D.positive p D.graph w hw
local notation "N" => rationalGroup F L D false
local notation "M" => ClassicalConcreteLowerImageR8.image F L D p w hw C hC
local notation "eN" => primalEquiv F L D p w hw C hC
local notation "eM" => ClassicalConcreteLowerImageR8.imageEquiv F L D p w hw C hC
local notation "X" => ClassicalBlockLangActionR8.geometry F L Ds ell r hQuotient hOrbit
local notation "Y" => SpecialLinearConjugateLangR8.geometry F L (Fin D.n) ell r hq
  D.permutation p D.graph w C hC ⟨0,D.positive⟩ hQuotient hOrbit

def schemeIso : (X).obj ≅ (Y).obj :=
  SpecialLinearConjugateLangR8.schemeIso F L (Fin D.n) ell r hq
    D.permutation p D.graph w C hC ⟨0,D.positive⟩ hQuotient hOrbit

def productEquiv : (rationalGroup F L Ds false × rationalGroup F L Ds true) ≃* (N×M) :=
  MulEquiv.prodCongr eN eM

def action : (N×M) →* CategoryTheory.Aut (Y).obj :=
  ((CategoryTheory.Aut.autMulEquivOfIso
    (schemeIso F L ell D p w hw C hC r hq hQuotient hOrbit)).toMonoidHom.comp
      (ClassicalBlockLangActionR8.action F L Ds ell r hq hQuotient hOrbit)).comp
        (productEquiv F L D p w hw C hC).symm.toMonoidHom

theorem action_at (n : rationalGroup F L Ds false) (m : rationalGroup F L Ds true) :
    action F L ell D p w hw C hC r hq hQuotient hOrbit (eN n,eM m)=
      (CategoryTheory.Aut.autMulEquivOfIso
        (schemeIso F L ell D p w hw C hC r hq hQuotient hOrbit))
        (ClassicalBlockLangActionR8.action F L Ds ell r hq hQuotient hOrbit (n,m)) := by
  change (CategoryTheory.Aut.autMulEquivOfIso _)
    (ClassicalBlockLangActionR8.action F L Ds ell r hq hQuotient hOrbit
      ((productEquiv F L D p w hw C hC).symm
        ((productEquiv F L D p w hw C hC) (n,m))))=_
  rw [MulEquiv.symm_apply_apply]

theorem action_equivariant (n : rationalGroup F L Ds false) (m : rationalGroup F L Ds true) :
    (ClassicalBlockLangActionR8.action F L Ds ell r hq hQuotient hOrbit (n,m)).hom ≫
      (schemeIso F L ell D p w hw C hC r hq hQuotient hOrbit).hom=
    (schemeIso F L ell D p w hw C hC r hq hQuotient hOrbit).hom ≫
      (action F L ell D p w hw C hC r hq hQuotient hOrbit (eN n,eM m)).hom := by
  rw [action_at]
  change _ = (schemeIso F L ell D p w hw C hC r hq hQuotient hOrbit).hom ≫
    ((schemeIso F L ell D p w hw C hC r hq hQuotient hOrbit).inv ≫
      (ClassicalBlockLangActionR8.action F L Ds ell r hq hQuotient hOrbit (n,m)).hom ≫
        (schemeIso F L ell D p w hw C hC r hq hQuotient hOrbit).hom)
  simp only [←Category.assoc,Iso.hom_inv_id,Category.id_comp]

/-- The transported action is literally conjugated left/inverse-right
translation on every test scheme, not merely an abstract action on points. -/
theorem action_on_lift (n : rationalGroup F L Ds false) (m : rationalGroup F L Ds true)
    (T : Over (Spec (CommRingCat.of L))) (y : T ⟶ (X).obj)
    (g : T ⟶ (SpecialLinearStrictAlgebraicR8.ambientGroup L (Fin D.n)).X)
    (hy : y ≫ ClassicalBlockLangActionR8.quotientProjection F L Ds ell r hQuotient hOrbit=
      g ≫ (SpecialLinearStrictQuotientR8.quotientData L (Fin D.n) w hQuotient).quotientMap) :
    ((y ≫ (schemeIso F L ell D p w hw C hC r hq hQuotient hOrbit).hom) ≫
      (action F L ell D p w hw C hC r hq hQuotient hOrbit (eN n,eM m)).hom) ≫
        SpecialLinearConjugateLangR8.quotientProjection F L (Fin D.n) ell r hq
          D.permutation p D.graph w C hC ⟨0,D.positive⟩ hQuotient hOrbit=
    (((AlgebraicSchemeActionR8.baseMap L T ≫ ClassicalBlockBaseSchemePointsR8.rationalPoint F L Ds false n) ≫
        (SpecialLinearInnerSchemeR8.schemeIso L (Fin D.n) C).hom.hom.hom) *
      (g ≫ (SpecialLinearInnerSchemeR8.schemeIso L (Fin D.n) C).hom.hom.hom) *
      ((AlgebraicSchemeActionR8.baseMap L T ≫ ClassicalBlockBaseSchemePointsR8.rationalPoint F L Ds true m) ≫
        (SpecialLinearInnerSchemeR8.schemeIso L (Fin D.n) C).hom.hom.hom)⁻¹) ≫
      (SpecialLinearConjugateStrictQuotientR8.quotientData L (Fin D.n) w C hQuotient).quotientMap := by
  have ht := ClassicalBlockLangActionR8.action_on_lift F L Ds ell r hq hQuotient hOrbit n m T y g hy
  have hi := SpecialLinearConjugateLangR8.schemeIso_on_lift F L (Fin D.n) ell r hq
    D.permutation p D.graph w C hC ⟨0,D.positive⟩ hQuotient hOrbit T
    (y ≫ (ClassicalBlockLangActionR8.action F L Ds ell r hq hQuotient hOrbit (n,m)).hom) _ ht
  rw [Category.assoc y,←action_equivariant,←Category.assoc y]
  simpa only [MonObj.mul_comp,GrpObj.inv_comp,Category.assoc] using hi

variable (cohomology : PublishedCompactSupport L ell)
  (hSupport : SupportInput cohomology) (hIso : IsomorphismTransportInput cohomology)

include hp hchar hSupport hIso in
theorem euler_at (c : CoefficientPrime ell)
    (n : rationalGroup F L Ds false) (m : rationalGroup F L Ds true) :
    eulerTrace cohomology X c (ClassicalBlockLangActionR8.action F L Ds ell r hq hQuotient hOrbit) (n,m)=
      eulerTrace cohomology Y c (action F L ell D p w hw C hC r hq hQuotient hOrbit) (eN n,eM m) := by
  exact CompactSupportIsomorphismR8.eulerTrace_isomorphism (Fact.out : ell.Prime)
    cohomology hSupport hIso X Y c
    (schemeIso F L ell D p w hw C hC r hq hQuotient hOrbit)
    (ClassicalBlockLangActionR8.action F L Ds ell r hq hQuotient hOrbit)
    (action F L ell D p w hw C hC r hq hQuotient hOrbit)
    (productEquiv F L D p w hw C hC).toMonoidHom
    (fun z => (action_at F L ell D p w hw C hC r hq hQuotient hOrbit z.1 z.2).symm) (n,m)

/-- The contraction on the actual conjugated geometry and chosen lower group. -/
def induction (c : CoefficientPrime ell) (beta : Irr M) (n : N) : ℂ :=
  FiniteBimoduleContractionR8.contract
    (eulerTrace cohomology Y c (action F L ell D p w hw C hC r hq hQuotient hOrbit))
    (beta : M → ℂ) n

variable (psi : SourceFiniteFieldConventionR5.Convention L ell)
  (U : PublishedSource F L ell psi)
  (hReference : ReferenceDLCompactSupportInterfaceR8.ReferenceInductionInput F L ell psi U cohomology)
  (hCE : ConcreteSpecialLinearLangInputR8.Statement F L (Fin D.n))

include hp hchar hSupport hIso hReference hCE in
theorem induction_at (c : CoefficientPrime ell) (beta : Irr M)
    (n : rationalGroup F L Ds false) :
    induction F L ell D p w hw C hC r hq hQuotient hOrbit cohomology c beta (eN n)=
      (U.induction Ds (pullbackIrr eM beta).closureValue n : ℂ) := by
  have htrace := euler_at F L ell D p w hw C hC r hq hQuotient hOrbit cohomology hSupport hIso c
  calc
    induction F L ell D p w hw C hC r hq hQuotient hOrbit cohomology c beta (eN n)=
      FiniteBimoduleContractionR8.contract
        (eulerTrace cohomology X c (ClassicalBlockLangActionR8.action F L Ds ell r hq hQuotient hOrbit))
        (fun m => beta (eM m)) n :=
      (FiniteBimoduleContractionEquivalenceR8.of_trace_equiv eN eM _ _ htrace (beta : M → ℂ) n).symm
    _ = _ := by
      simpa only [pullbackIrr_apply] using
        ClassicalBlockReferenceInductionR8.contract_eq_induction F L ell psi U cohomology hReference
          Ds r hq hQuotient hOrbit hCE c (pullbackIrr eM beta) n

end Feit.ClassicalConcreteGeometricInductionR8
