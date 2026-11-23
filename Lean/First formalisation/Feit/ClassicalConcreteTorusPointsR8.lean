import Feit.ClassicalConcreteTorusTransportR8

/-! Actual rational torus maps under the same primal and inverse-dual
matrix intertwiners. All maps retain their literal ambient conjugations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.ClassicalConcreteTorusPointsR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 ClassicalBlockRationalDLInterfaceR7
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (D : BlockDatum F L) (p : Equiv.Perm (Fin D.n)) (w : Fin D.n → ℤ)
  (hw : ∀i j,w (p i)=w (p j) ↔ w i=w j)
  (re rp : Equiv.Perm (Fin D.n))
  (he : re*D.permutation*re⁻¹=D.permutation⁻¹) (hp : rp*p*rp⁻¹=p⁻¹)
  (C : GeneralLinearGroup (Fin D.n) L)
  (hC : permutationUnit L D.permutation*matrixAction L (qFrobeniusEquiv F L) D.graph C=
    C*permutationUnit L p)
local notation "Ds" => ClassicalBlockConcreteDatumR7.blockDatum F L D.n D.positive p D.graph w hw
local notation "Cd" => MatrixInverseDualConjugacyR8.dualMatrix (Fin D.n) L re rp C
local notation "TT" => ClassicalConcreteTorusTransportR8.transportTorus F L D p w hw re rp he hp C hC

theorem torus_conjugation (n : ℕ) (C k x : GeneralLinearGroup (Fin n) L)
    (hx : x∈torusConjugate L n k) : C*x*C⁻¹∈torusConjugate L n (C*k) := by
  obtain ⟨g,hg,hgx⟩ := hx
  refine ⟨g,hg,?_⟩
  change (C*k)*g*(C*k)⁻¹=C*x*C⁻¹
  change k*g*k⁻¹=x at hgx
  rw [←hgx]
  group

theorem projective_torus_conjugation (n : ℕ) (C k : GeneralLinearGroup (Fin n) L)
    (x : ProjGenLinGroup (Fin n) L)
    (hx : x∈(torusConjugate L n k).map ProjGenLinGroup.mk) :
    ProjGenLinGroup.mk C*x*(ProjGenLinGroup.mk C)⁻¹∈
      (torusConjugate L n (C*k)).map ProjGenLinGroup.mk := by
  obtain ⟨g,hg,rfl⟩ := hx
  refine ⟨C*g*C⁻¹,torus_conjugation L n C k g hg,?_⟩
  rw [map_mul,map_mul,map_inv]

include hC in
def primalMap : rationalGroup F L Ds false →* rationalGroup F L D false :=
  (MatrixFrobeniusConjugacyR8.specialEquiv (Fin D.n) L D.permutation p D.graph
    (qFrobeniusEquiv F L) C hC).toMonoidHom

include he hp hC in
def dualMap : rationalDual F L Ds false →* rationalDual F L D false where
  toFun x := ⟨ProjGenLinGroup.mk Cd*(show ProjGenLinGroup (Fin D.n) L from x.val)*(ProjGenLinGroup.mk Cd)⁻¹,by
    change D.projective _=_
    rw [ProjectiveMatrixFrobeniusR7.action_unique (Fin D.n) L D.permutation.symm D.graph
      (qFrobeniusEquiv F L) D.projective D.projective_square]
    exact (MatrixFrobeniusConjugacyR8.projective_fixed_iff (Fin D.n) L
      D.permutation⁻¹ p⁻¹ D.graph (qFrobeniusEquiv F L) Cd
      (MatrixInverseDualConjugacyR8.dual_equation (Fin D.n) L D.permutation p re rp
        he hp D.graph (qFrobeniusEquiv F L) C hC) x.val).mpr x.property⟩
  map_one' := Subtype.ext ((MulAut.conj (ProjGenLinGroup.mk Cd)).map_one)
  map_mul' x y := Subtype.ext ((MulAut.conj (ProjGenLinGroup.mk Cd)).map_mul x.val y.val)

include he hp hC in
def torusMap (T : TorusPair F L Ds false) :
    torusPoints F L Ds false T →* torusPoints F L D false (TT T) where
  toFun t := ⟨primalMap F L D p w hw C hC t.val,
    torus_conjugation L D.n C (show GeneralLinearGroup (Fin D.n) L from T.primalConjugator) t.val.val t.property⟩
  map_one' := Subtype.ext ((primalMap F L D p w hw C hC).map_one)
  map_mul' x y := Subtype.ext ((primalMap F L D p w hw C hC).map_mul x.val y.val)

include he hp hC in
def dualTorusMap (T : TorusPair F L Ds false) :
    dualTorusPoints F L Ds false T →* dualTorusPoints F L D false (TT T) where
  toFun s := ⟨dualMap F L D p w hw re rp he hp C hC s.val,
    projective_torus_conjugation L D.n Cd (show GeneralLinearGroup (Fin D.n) L from T.dualConjugator) s.val.val s.property⟩
  map_one' := Subtype.ext ((dualMap F L D p w hw re rp he hp C hC).map_one)
  map_mul' x y := Subtype.ext ((dualMap F L D p w hw re rp he hp C hC).map_mul x.val y.val)

theorem torusMap_val (T : TorusPair F L Ds false) (t : torusPoints F L Ds false T) :
    (torusMap F L D p w hw re rp he hp C hC T t).val.val=C*(show GeneralLinearGroup (Fin D.n) L from t.val.val)*C⁻¹ := rfl

theorem dualTorusMap_val (T : TorusPair F L Ds false) (s : dualTorusPoints F L Ds false T) :
    (dualTorusMap F L D p w hw re rp he hp C hC T s).val.val=
      ProjGenLinGroup.mk Cd*(show ProjGenLinGroup (Fin D.n) L from s.val.val)*(ProjGenLinGroup.mk Cd)⁻¹ := rfl

end Feit.ClassicalConcreteTorusPointsR8
