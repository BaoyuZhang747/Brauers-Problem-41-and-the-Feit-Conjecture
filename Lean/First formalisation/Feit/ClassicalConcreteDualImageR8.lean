import Feit.ClassicalConcreteTorusEquivalenceR8

/-! The chosen dual block is the literal Cd-image of the source block.
The same lower parameter is transported into it. Geometric and rational
full-centralizer containment are transported separately; no identification
with the pre-existing target D.weight subgroup is made. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.ClassicalConcreteDualImageR8
open Matrix MatrixPermutationConjugationR3 StandardUnitaryMatrixActionsR7
open FiniteFieldFixedMatricesR3 ClassicalBlockRationalDLInterfaceR7
open ClassicalConcreteTorusPointsR8 ClassicalConcreteTorusEquivalenceR8
open GeneralLinearWeightCentralizerR6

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
local notation "Ed" => dualEquiv F L D p w hw re rp he hp C hC

def sourceInclusion : rationalDual F L Ds true →* rationalDual F L Ds false where
  toFun x := ⟨x.val,x.property.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def lowerHom : rationalDual F L Ds true →* rationalDual F L D false :=
  (dualMap F L D p w hw re rp he hp C hC).comp (sourceInclusion F L D p w hw)

theorem lowerHom_val (s : rationalDual F L Ds true) :
    (lowerHom F L D p w hw re rp he hp C hC s).val=
      ProjGenLinGroup.mk Cd*(show ProjGenLinGroup (Fin D.n) L from s.val)*(ProjGenLinGroup.mk Cd)⁻¹ := rfl

theorem lowerHom_injective : Function.Injective (lowerHom F L D p w hw re rp he hp C hC) := by
  intro x y h
  apply Subtype.ext
  apply (MulAut.conj (ProjGenLinGroup.mk Cd)).injective
  exact congrArg Subtype.val h

def image : Subgroup (rationalDual F L D false) :=
  (lowerHom F L D p w hw re rp he hp C hC).range

def imageEquiv : rationalDual F L Ds true ≃* image F L D p w hw re rp he hp C hC :=
  MulEquiv.ofBijective (lowerHom F L D p w hw re rp he hp C hC).rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr
      (lowerHom_injective F L D p w hw re rp he hp C hC),
      (lowerHom F L D p w hw re rp he hp C hC).rangeRestrict_surjective⟩

theorem inclusion_square (s : rationalDual F L Ds true) :
    (imageEquiv F L D p w hw re rp he hp C hC s).val=
      Ed (lowerToUpperDual (F:=F) (L:=L) Ds s) := rfl

theorem dualEquiv_symm_val (x : rationalDual F L D false) :
    (show ProjGenLinGroup (Fin D.n) L from ((Ed).symm x).val)=(ProjGenLinGroup.mk Cd)⁻¹*x.val*ProjGenLinGroup.mk Cd := by
  have h := congrArg (fun z : rationalDual F L D false => z.val) ((Ed).apply_symm_apply x)
  change ProjGenLinGroup.mk Cd*(show ProjGenLinGroup (Fin D.n) L from ((Ed).symm x).val)*(ProjGenLinGroup.mk Cd)⁻¹=x.val at h
  calc
    (show ProjGenLinGroup (Fin D.n) L from ((Ed).symm x).val)=(ProjGenLinGroup.mk Cd)⁻¹*
      (ProjGenLinGroup.mk Cd*(show ProjGenLinGroup (Fin D.n) L from ((Ed).symm x).val)*(ProjGenLinGroup.mk Cd)⁻¹)*ProjGenLinGroup.mk Cd := by group
    _=_ := congrArg (fun z => (ProjGenLinGroup.mk Cd)⁻¹*z*ProjGenLinGroup.mk Cd) h

theorem mem_image_iff (x : rationalDual F L D false) :
    x∈image F L D p w hw re rp he hp C hC ↔
      (ProjGenLinGroup.mk Cd)⁻¹*x.val*ProjGenLinGroup.mk Cd∈
        (centralizer (Fin D.n) w L).map ProjGenLinGroup.mk := by
  constructor
  · rintro ⟨s,rfl⟩
    rw [lowerHom_val]
    have hh : (ProjGenLinGroup.mk Cd)⁻¹*
        (ProjGenLinGroup.mk Cd*(show ProjGenLinGroup (Fin D.n) L from s.val)*(ProjGenLinGroup.mk Cd)⁻¹)*
        ProjGenLinGroup.mk Cd=s.val := by group
    rw [hh]
    exact s.property.2
  · intro hx
    have hs : ((Ed).symm x).val∈(centralizer (Fin D.n) w L).map ProjGenLinGroup.mk := by
      exact (congrArg (fun z : ProjGenLinGroup (Fin D.n) L =>
        z∈(centralizer (Fin D.n) w L).map ProjGenLinGroup.mk)
        (dualEquiv_symm_val F L D p w hw re rp he hp C hC x)).mpr hx
    let s : rationalDual F L Ds true := ⟨((Ed).symm x).val,⟨((Ed).symm x).property,hs⟩⟩
    refine ⟨s,?_⟩
    apply Subtype.ext
    exact congrArg (fun z : rationalDual F L D false => z.val) ((Ed).apply_symm_apply x)

/-- Actual algebraically closed-field points of the conjugated full block. -/
def geometricImage : Subgroup (ProjGenLinGroup (Fin D.n) L) :=
  ((centralizer (Fin D.n) w L).map ProjGenLinGroup.mk).map
    (MulAut.conj (ProjGenLinGroup.mk Cd)).toMonoidHom

theorem mem_geometricImage_iff (x : ProjGenLinGroup (Fin D.n) L) :
    x∈geometricImage F L D w re rp C ↔
      (ProjGenLinGroup.mk Cd)⁻¹*x*ProjGenLinGroup.mk Cd∈
        (centralizer (Fin D.n) w L).map ProjGenLinGroup.mk := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hh : (ProjGenLinGroup.mk Cd)⁻¹*
        (ProjGenLinGroup.mk Cd*y*(ProjGenLinGroup.mk Cd)⁻¹)*ProjGenLinGroup.mk Cd=y := by group
    change (ProjGenLinGroup.mk Cd)⁻¹*(ProjGenLinGroup.mk Cd*y*(ProjGenLinGroup.mk Cd)⁻¹)*
      ProjGenLinGroup.mk Cd∈(centralizer (Fin D.n) w L).map ProjGenLinGroup.mk
    rw [hh]
    exact hy
  · intro hx
    refine ⟨_,hx,?_⟩
    change ProjGenLinGroup.mk Cd*((ProjGenLinGroup.mk Cd)⁻¹*x*ProjGenLinGroup.mk Cd)*
      (ProjGenLinGroup.mk Cd)⁻¹=x
    group

theorem rational_geometric_iff (x : rationalDual F L D false) :
    x∈image F L D p w hw re rp he hp C hC ↔ x.val∈geometricImage F L D w re rp C := by
  rw [mem_image_iff,mem_geometricImage_iff]

theorem inverse_commute (s : rationalDual F L Ds true)
    (x : ProjGenLinGroup (Fin D.n) L)
    (hx : Commute x (lowerHom F L D p w hw re rp he hp C hC s).val) :
    Commute ((ProjGenLinGroup.mk Cd)⁻¹*x*ProjGenLinGroup.mk Cd) s.val := by
  have h := hx.map (MulAut.conj (ProjGenLinGroup.mk Cd)).symm.toMonoidHom
  change Commute ((ProjGenLinGroup.mk Cd)⁻¹*x*ProjGenLinGroup.mk Cd)
    ((ProjGenLinGroup.mk Cd)⁻¹*
      (ProjGenLinGroup.mk Cd*(show ProjGenLinGroup (Fin D.n) L from s.val)*(ProjGenLinGroup.mk Cd)⁻¹)*
      ProjGenLinGroup.mk Cd) at h
  have hh : (ProjGenLinGroup.mk Cd)⁻¹*
      (ProjGenLinGroup.mk Cd*(show ProjGenLinGroup (Fin D.n) L from s.val)*(ProjGenLinGroup.mk Cd)⁻¹)*
      ProjGenLinGroup.mk Cd=s.val := by group
  rwa [hh] at h

theorem full_geometric (s : rationalDual F L Ds true)
    (hs : fullAlgebraicCentralizerContained F L Ds s)
    (x : ProjGenLinGroup (Fin D.n) L)
    (hx : Commute x (lowerHom F L D p w hw re rp he hp C hC s).val) :
    x∈geometricImage F L D w re rp C := by
  apply (mem_geometricImage_iff F L D w re rp C x).mpr
  exact hs _ (inverse_commute F L D p w hw re rp he hp C hC s x hx)

theorem full_rational (s : rationalDual F L Ds true)
    (hs : fullCentralizerContained F L Ds s)
    (x : rationalDual F L D false)
    (hx : Commute x.val (lowerHom F L D p w hw re rp he hp C hC s).val) :
    x∈image F L D p w hw re rp he hp C hC := by
  apply (mem_image_iff F L D p w hw re rp he hp C hC x).mpr
  have hc := inverse_commute F L D p w hw re rp he hp C hC s x.val hx
  rw [←dualEquiv_symm_val F L D p w hw re rp he hp C hC x] at hc ⊢
  exact hs ((Ed).symm x) hc

theorem lowerHom_semisimple (s : rationalDual F L Ds true)
    (hs : semisimple F L Ds s.val) :
    semisimple F L D (lowerHom F L D p w hw re rp he hp C hC s).val := by
  have hs0 : ∃ k : GeneralLinearGroup (Fin D.n) L, ∃ u : Fin D.n → Lˣ,
      (show ProjGenLinGroup (Fin D.n) L from s.val)=ProjGenLinGroup.mk
        (k*ProjectiveDiagonalCentralizerR6.diagonalUnit L (Fin D.n) u*k⁻¹) := hs
  obtain ⟨k,u,hk⟩ := hs0
  refine ⟨Cd*k,u,?_⟩
  rw [lowerHom_val,hk,←map_inv,←map_mul,←map_mul]
  apply congrArg ProjGenLinGroup.mk
  group
end Feit.ClassicalConcreteDualImageR8
