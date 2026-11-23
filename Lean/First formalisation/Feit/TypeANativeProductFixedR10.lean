import Feit.TypeAProductCorrectedFixedR10
import Feit.PairedCyclicProductToralDomainR9

/-! The actual native upper fixed group is the fixed point group of the
represented corrected SL product. Local labels are shifted to predecessor
exactly once, and every matrix coordinate is unchanged. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits Matrix
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeANativeProductFixedR10
open PairedCyclicProductToralDomainR9 TypeAProductSpecialPointsR10
open GroupSchemeProductNormalizerR8
attribute [local instance] TypeAProductSpecialPointsR10.overFiniteLimits
  TypeAProductSpecialPointsR10.groupFiniteLimits
variable (L : Type) [Field L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] {r n : ℕ} (D : WordDatum L p r n)
local notation "s" => Equiv.symm (next r)
local notation "K" => (fun j=>D.step (s j))
local notation "B" => (fun j=>D.graph (s j))
local notation "E" => (fun j=>D.permutation (s j))
local notation "Y" => (fun j=>D.primalInner (s j))
local notation "a" => TypeACorrectedWordPointsR9.primalAut (Index r) (Fin n) L p s K B E Y

theorem base_self (C : MatrixGL L n) : baseChange L L C=C := by
  apply Units.ext
  ext i j
  rfl

theorem primal_eq : D.primal=a := by
  apply MulEquiv.ext
  intro g
  rw [D.primal_square,TypeACorrectedWordPointsR9.primal_square]
  funext j
  dsimp only [primalPolynomial]
  rw [base_self]

theorem upper_eq : rationalGroup L p D false=
    LangFixedTransporterR3.fixedSubgroup a ⊓ determinantTuples L (Index r) (Fin n) := by
  rw [rationalGroup,primal_eq]
  ext g
  change (a g=g ∧ ((∀j,GeneralLinearGroup.det (g j)=1) ∧ True)) ↔ _
  rw [Subgroup.mem_inf,mem_determinantTuples]
  tauto

def fixedEquiv : rationalGroup L p D false ≃*
    GroupSchemeFixedPointActionR8.fixedPoints L
      (TypeAProductCorrectedFixedR10.schemeWord L (Index r) (Fin n) p s K B E Y) :=
  (MulEquiv.subgroupCongr (upper_eq L p D)).trans
    (TypeAProductCorrectedFixedR10.fixedEquiv L (Index r) (Fin n) p s K B E Y)

theorem fixedEquiv_coordinate (x : rationalGroup L p D false) (j : Index r) :
    SpecialLinearGroup.toGL (specialPointEquiv L (Fin n)
      (pointProjection L (Index r) (fun _=>specialScheme L (Fin n)) j
        (fixedEquiv L p D x).val))=x.val j :=
  TypeAProductCorrectedFixedR10.fixedEquiv_coordinate L (Index r) (Fin n) p s K B E Y
    (MulEquiv.subgroupCongr (upper_eq L p D) x) j

end Feit.TypeANativeProductFixedR10
