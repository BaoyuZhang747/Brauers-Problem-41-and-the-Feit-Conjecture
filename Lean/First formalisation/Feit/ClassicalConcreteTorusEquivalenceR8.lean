import Feit.ClassicalConcreteTorusPointsR8

/-! The literal ambient and torus-point transports are genuine group
equivalences. Their inverses remain the inverse of the same Cp/Cd
conjugations; no independent finite isomorphism is chosen. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.ClassicalConcreteTorusEquivalenceR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 ClassicalBlockRationalDLInterfaceR7
open ClassicalConcreteTorusPointsR8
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

theorem torus_conjugation_iff (n : ℕ) (C k x : GeneralLinearGroup (Fin n) L) :
    C*x*C⁻¹∈torusConjugate L n (C*k) ↔ x∈torusConjugate L n k := by
  constructor
  · intro hx
    have hh:=torus_conjugation L n C⁻¹ (C*k) (C*x*C⁻¹) hx
    have hleft : C⁻¹*(C*k)=k := by group
    have hback : C⁻¹*(C*x*C⁻¹)*(C⁻¹)⁻¹=x := by group
    rw [hleft,hback] at hh
    exact hh
  · exact torus_conjugation L n C k x

theorem projective_torus_conjugation_iff (n : ℕ) (C k : GeneralLinearGroup (Fin n) L)
    (x : ProjGenLinGroup (Fin n) L) :
    ProjGenLinGroup.mk C*x*(ProjGenLinGroup.mk C)⁻¹∈
        (torusConjugate L n (C*k)).map ProjGenLinGroup.mk ↔
      x∈(torusConjugate L n k).map ProjGenLinGroup.mk := by
  constructor
  · intro hx
    have hh:=projective_torus_conjugation L n C⁻¹ (C*k)
      (ProjGenLinGroup.mk C*x*(ProjGenLinGroup.mk C)⁻¹) hx
    have hleft : C⁻¹*(C*k)=k := by group
    have hback : ProjGenLinGroup.mk C⁻¹*
        (ProjGenLinGroup.mk C*x*(ProjGenLinGroup.mk C)⁻¹)*(ProjGenLinGroup.mk C⁻¹)⁻¹=x := by
      rw [map_inv]
      group
    rw [hleft,hback] at hh
    exact hh
  · exact projective_torus_conjugation L n C k x

include hC in
def primalEquiv : rationalGroup F L Ds false ≃* rationalGroup F L D false :=
  MatrixFrobeniusConjugacyR8.specialEquiv (Fin D.n) L D.permutation p D.graph
    (qFrobeniusEquiv F L) C hC

include he hp hC in
def dualEquiv : rationalDual F L Ds false ≃* rationalDual F L D false :=
  MulEquiv.ofBijective (dualMap F L D p w hw re rp he hp C hC) (by
    constructor
    · intro x y h
      apply Subtype.ext
      apply (MulAut.conj (ProjGenLinGroup.mk Cd)).injective
      exact congrArg (fun x : rationalDual F L D false=>x.val) h
    · intro y
      have hy : y.val∈LangFixedTransporterR3.fixedSubgroup
          (ProjectiveMatrixFrobeniusR7.action (Fin D.n) L D.permutation⁻¹ D.graph
            (qFrobeniusEquiv F L)) := by
        have hy:=y.property
        change D.projective y.val=y.val at hy
        rwa [ProjectiveMatrixFrobeniusR7.action_unique (Fin D.n) L D.permutation.symm
          D.graph (qFrobeniusEquiv F L) D.projective D.projective_square] at hy
      let E:=MatrixFrobeniusConjugacyR8.projectiveEquiv (Fin D.n) L D.permutation⁻¹ p⁻¹
        D.graph (qFrobeniusEquiv F L) Cd
        (MatrixInverseDualConjugacyR8.dual_equation (Fin D.n) L D.permutation p re rp
          he hp D.graph (qFrobeniusEquiv F L) C hC)
      obtain ⟨x,hx⟩:=E.surjective ⟨y.val,hy⟩
      refine ⟨x,Subtype.ext ?_⟩
      have hval := congrArg (fun z : LangFixedTransporterR3.fixedSubgroup
        (ProjectiveMatrixFrobeniusR7.action (Fin D.n) L D.permutation⁻¹ D.graph
          (qFrobeniusEquiv F L)) => z.val) hx
      exact hval)

include he hp hC in
def torusEquiv (T : TorusPair F L Ds false) :
    torusPoints F L Ds false T ≃* torusPoints F L D false (TT T) :=
  MulEquiv.ofBijective (torusMap F L D p w hw re rp he hp C hC T) (by
    constructor
    · intro x y h
      apply Subtype.ext
      exact (primalEquiv F L D p w hw C hC).injective (congrArg Subtype.val h)
    · intro y
      let x:=(primalEquiv F L D p w hw C hC).symm y.val
      have hxy : C*(show GeneralLinearGroup (Fin D.n) L from x.val)*C⁻¹=y.val.val :=
        congrArg Subtype.val ((primalEquiv F L D p w hw C hC).apply_symm_apply y.val)
      have hx : x∈torusPoints F L Ds false T := by
        apply (torus_conjugation_iff L D.n C (show GeneralLinearGroup (Fin D.n) L from T.primalConjugator) x.val).mp
        rw [hxy]
        exact y.property
      refine ⟨⟨x,hx⟩,?_⟩
      apply Subtype.ext
      exact (primalEquiv F L D p w hw C hC).apply_symm_apply y.val)

include he hp hC in
def dualTorusEquiv (T : TorusPair F L Ds false) :
    dualTorusPoints F L Ds false T ≃* dualTorusPoints F L D false (TT T) :=
  MulEquiv.ofBijective (dualTorusMap F L D p w hw re rp he hp C hC T) (by
    constructor
    · intro x y h
      apply Subtype.ext
      exact (dualEquiv F L D p w hw re rp he hp C hC).injective (congrArg Subtype.val h)
    · intro y
      let x:=(dualEquiv F L D p w hw re rp he hp C hC).symm y.val
      have hxy : ProjGenLinGroup.mk Cd*(show ProjGenLinGroup (Fin D.n) L from x.val)*(ProjGenLinGroup.mk Cd)⁻¹=y.val.val :=
        congrArg Subtype.val ((dualEquiv F L D p w hw re rp he hp C hC).apply_symm_apply y.val)
      have hx : x∈dualTorusPoints F L Ds false T := by
        apply (projective_torus_conjugation_iff L D.n Cd (show GeneralLinearGroup (Fin D.n) L from T.dualConjugator) x.val).mp
        rw [hxy]
        exact y.property
      refine ⟨⟨x,hx⟩,?_⟩
      apply Subtype.ext
      exact (dualEquiv F L D p w hw re rp he hp C hC).apply_symm_apply y.val)

end Feit.ClassicalConcreteTorusEquivalenceR8
