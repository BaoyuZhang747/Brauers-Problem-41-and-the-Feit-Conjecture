import Feit.SourceUnequalDualSupportR6
import Feit.SourcePacketTwoColourR6

/-! The genuine original-psi GL and GU unequal labels instantiate the
weighted row-sum result. Their literal Schur Adams product has actual
Hall--Littlewood coefficient one at the full unequal covector shape. This
is the polynomial endpoint; signed Fourier and theta-functional transport
remain separate proved consumers. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUnequalActualAdamsR6
open ActualSourceScalarLabelsR5 OrdinaryUniformRootCosetR6
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteSourceTwoColourTorusR6 FiniteDualSupportAdamsR6
open FiniteHomogeneousSymmetricR3 FiniteSchurMonomialSupportR6
open PartitionShapeEquivalenceR3 SourceUnequalNilpotentPartitionR6
open HallLittlewoodFractionR3 HallLittlewoodIntegralBasisInputR3
open HallLittlewoodSchurTriangularityR3 SchurMonomialTriangularityInputR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p)
  (lam : Lˣ) (a b : ℕ) (ha : 0<a) (hb : 0<b)

def linearLabel (hstable : Stable (scalarFrobenius F L) k lam) :
    FiniteTorusDualLabelsR3.LinearLabels F L (rank k a b) :=
  linearLabelsEquiv F L p ψ (rank k a b)
    (SourcePacketTwoColourR6.linearScalarLabel F L p ψ k h2kp lam a b ha hb hstable)

def unitaryLabel (hstable : Stable (inverseFrobenius F L) k lam) :
    FiniteTorusDualLabelsR3.UnitaryLabels F L (rank k a b) :=
  unitaryLabelsEquiv F L p ψ (rank k a b)
    (SourcePacketTwoColourR6.unitaryScalarLabel F L p ψ k h2kp lam a b ha hb hstable)

variable (n : ℕ) (hn : a≤n) (hba : b≤a)

section Linear
variable (hstable : Stable (scalarFrobenius F L) k lam)
local notation "N" => rank k a b
local notation "ξ" => linearLabel F L p ψ k h2kp lam a b ha hb hstable
local notation "w" => supportDegree (scalarFrobenius F L) (Nat.factorial N) N ξ

def linearShape (o : Support (scalarFrobenius F L) (N).factorial N ξ) :
    Shapes n ((ξ).val o.val).card :=
  SourceUnequalDualSupportR6.supportShape F L p ψ (scalarFrobenius F L)
    (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    k h2kp lam hstable a b ha hb n hn hba o

local notation "ν" => linearShape F L p ψ k h2kp lam a b ha hb n hn hba hstable

theorem linear_weightedShape_diagram :
    diagram (weightedShape w (fun o => ((ξ).val o.val).card) ν)=unequalPartition k a b :=
  SourceUnequalDualSupportR6.weightedShape_diagram F L p ψ (scalarFrobenius F L)
    (Nat.card F : ℤ) (linear_power F L) (linear_cast_zero F L)
    k h2kp lam hstable a b ha hb n hn hba

theorem linear_product_top (R : Type*) [CommRing R]
    (h : NormalizationDivisibilityInput) (hbasis : IntegralBasisInput h)
    (ht : SchurTriangularityInput h) (hm : SchurMonomialTriangularityInput)
    (f : Coeff →+* R) :
    (SpecializedHallLittlewoodBasisR3.basis h hbasis f n
      (∑o,w o*((ξ).val o.val).card)).repr
      (FiniteSchurAdamsCoordinatesR6.productVector R w (fun o => ((ξ).val o.val).card) ν)
      (weightedShape w (fun o => ((ξ).val o.val).card) ν)=1 :=
  FiniteSchurAdamsCoordinatesR6.coefficient_top R w _ ν h hbasis ht hm f
    (fun o => Nat.ne_of_gt (supportDegree_pos _ _ _ _ o))

end Linear

section Unitary
variable (hstable : Stable (inverseFrobenius F L) k lam)
local notation "N" => rank k a b
local notation "ξ" => unitaryLabel F L p ψ k h2kp lam a b ha hb hstable
local notation "w" => supportDegree (inverseFrobenius F L) (Nat.factorial N) N ξ

def unitaryShape (o : Support (inverseFrobenius F L) (N).factorial N ξ) :
    Shapes n ((ξ).val o.val).card :=
  SourceUnequalDualSupportR6.supportShape F L p ψ (inverseFrobenius F L)
    (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    k h2kp lam hstable a b ha hb n hn hba o

local notation "ν" => unitaryShape F L p ψ k h2kp lam a b ha hb n hn hba hstable

theorem unitary_weightedShape_diagram :
    diagram (weightedShape w (fun o => ((ξ).val o.val).card) ν)=unequalPartition k a b :=
  SourceUnequalDualSupportR6.weightedShape_diagram F L p ψ (inverseFrobenius F L)
    (-(Nat.card F : ℤ)) (unitary_power F L) (unitary_cast_zero F L)
    k h2kp lam hstable a b ha hb n hn hba

theorem unitary_product_top (R : Type*) [CommRing R]
    (h : NormalizationDivisibilityInput) (hbasis : IntegralBasisInput h)
    (ht : SchurTriangularityInput h) (hm : SchurMonomialTriangularityInput)
    (f : Coeff →+* R) :
    (SpecializedHallLittlewoodBasisR3.basis h hbasis f n
      (∑o,w o*((ξ).val o.val).card)).repr
      (FiniteSchurAdamsCoordinatesR6.productVector R w (fun o => ((ξ).val o.val).card) ν)
      (weightedShape w (fun o => ((ξ).val o.val).card) ν)=1 :=
  FiniteSchurAdamsCoordinatesR6.coefficient_top R w _ ν h hbasis ht hm f
    (fun o => Nat.ne_of_gt (supportDegree_pos _ _ _ _ o))

end Unitary
end Feit.SourceUnequalActualAdamsR6
