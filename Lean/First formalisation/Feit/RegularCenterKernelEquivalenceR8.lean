import Feit.RegularCenterIntersectionR8
import Feit.RegularScalarQuotientR8

/-! Identify the actual scalar quotient kernel with the whole original
SL/SU center, and verify that the scalar-image quotient is a group cokernel.
All cardinalities refer to the actual group maps already constructed. -/
noncomputable section
open scoped Classical
namespace Feit.RegularCenterKernelEquivalenceR8
open Matrix

def subgroupOfInfEquiv {G : Type*} [Group G] (N C : Subgroup G) :
    ↥(N.subgroupOf C) ≃* ↥(N ⊓ C : Subgroup G) :=
  ((N.subgroupOf C).equivMapOfInjective C.subtype Subtype.val_injective).trans
    (MulEquiv.subgroupCongr (Subgroup.subgroupOf_map_subtype N C))

namespace Linear
variable (F : Type) [Field F] [Finite F] (n : ℕ)
local notation "C" => MonoidHom.range (GeneralLinearGroup.scalar (Fin n) : Fˣ→*GeneralLinearGroup (Fin n) F)
local notation "N" => GeneralLinearDeterminantQuotientR3.specialImage F (Fin n)

def centerEquivKernel (hn : 0<n) : Subgroup.center (SpecialLinearGroup (Fin n) F) ≃*
    (RegularScalarQuotientR8.Linear.projection F n).ker :=
  ((Subgroup.center (SpecialLinearGroup (Fin n) F)).equivMapOfInjective
    SpecialLinearGroup.toGL (RegularGroupConjugationR7.Linear.inclusion_injective F n)).trans
    ((MulEquiv.subgroupCongr (RegularCenterIntersectionR8.Linear.special_center_image F n hn)).trans
      ((MulEquiv.subgroupCongr (inf_comm C N)).trans
        ((subgroupOfInfEquiv N C).symm.trans
          (MulEquiv.subgroupCongr (RegularScalarQuotientR8.Linear.projection_ker F n).symm))))

theorem center_card (hn : 0<n) :
    Nat.card (Subgroup.center (SpecialLinearGroup (Fin n) F))=Nat.gcd n (Nat.card F-1) := by
  rw [Nat.card_congr (centerEquivKernel F n hn).toEquiv]
  exact RegularScalarQuotientR8.Linear.kernel_card F n hn

theorem projection_range_normal (hn : 0<n) :
    (RegularScalarQuotientR8.Linear.projection F n).range.Normal := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : IsCyclic (GeneralLinearGroup (Fin n) F ⧸ N) :=
    GeneralLinearDeterminantQuotientR3.quotient_isCyclic F (Fin n)
  infer_instance
end Linear

namespace Unitary
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K=2) (n : ℕ)
local notation "C" => MonoidHom.range (RegularScalarKernelR8.Unitary.scalar F K hquad n)
local notation "N" => StandardUnitaryDeterminantQuotientR3.specialImage F K hquad n

def centerEquivKernel (hn : 3≤n) : Subgroup.center (standardSU F K hquad n) ≃*
    (RegularScalarQuotientR8.Unitary.projection F K hquad n).ker :=
  ((Subgroup.center (standardSU F K hquad n)).equivMapOfInjective
    (toGU F K hquad n) (RegularGroupConjugationR7.Unitary.inclusion_injective F K hquad n)).trans
    ((MulEquiv.subgroupCongr (RegularCenterIntersectionR8.Unitary.special_center_image F K hquad n hn)).trans
      ((MulEquiv.subgroupCongr (inf_comm C N)).trans
        ((subgroupOfInfEquiv N C).symm.trans
          (MulEquiv.subgroupCongr (RegularScalarQuotientR8.Unitary.projection_ker F K hquad n).symm))))

theorem center_card (hn : 3≤n) :
    Nat.card (Subgroup.center (standardSU F K hquad n))=Nat.gcd n (Nat.card F+1) := by
  rw [Nat.card_congr (centerEquivKernel F K hquad n hn).toEquiv]
  exact RegularScalarQuotientR8.Unitary.kernel_card F K hquad n (by omega)

theorem projection_range_normal (hn : 0<n) :
    (RegularScalarQuotientR8.Unitary.projection F K hquad n).range.Normal := by
  letI : IsCyclic (standardGU F K hquad n ⧸ N) :=
    StandardUnitaryDeterminantQuotientR3.quotient_isCyclic F K hquad n hn
  infer_instance
end Unitary
end Feit.RegularCenterKernelEquivalenceR8
