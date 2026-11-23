import Feit.GlobalBrauerResidueConvention
import Feit.FixedGlobalResidueLocalSystem
import Feit.StableReductionBrauerTrace

/-! The two precise published reduction inputs over a fixed global Brauer
convention. The quantifiers cover finite coefficient fields with the actual
prime, residue embedding and localization obtained by restricting that fixed
reduction. Serre's lattice-independence input and Navarro's stable-reduction
trace input retain their previously reviewed meanings. These are transparent
propositions, not asserted inhabitants or axioms. No basic-set, invariance,
extension, inertia, or detector conclusion occurs in either input. -/

noncomputable section
namespace Feit.GlobalBrauerResidueConvention

open NumberField NumberFieldModularSystem FixedGlobalResidueLocalSystem

variable {ℓ : ℕ} [Fact ℓ.Prime] (C : GlobalBrauerResidueConvention ℓ)

/-- Serre, Linear Representations of Finite Groups, Section 15.2, Theorem 32:
the previously reviewed exact lattice-independence proposition on the genuine
local systems obtained from this one fixed global residue convention. -/
def SerreLatticeIndependenceInput : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F],
    let P := prime F C.reduction
    letI := prime_liesOver F C.reduction ℓ
    LatticeIndependenceInput (systemOfLiesOver F P (Fact.out : ℓ.Prime))

/-- Navarro, Characters and Blocks of Finite Groups, Corollary 2.9, in the
previously reviewed explicit DVR formulation: actual stable-lattice reduction
has its ordinary trace on prime-regular elements, with the inverse of the same
fixed reduction on roots. Only that trace identity is universally supplied. -/
def NavarroStableTraceInput (G : Type) [Group G] [Finite G] : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) [NumberField F],
    let P := prime F C.reduction
    letI := prime_liesOver F C.reduction ℓ
    letI := localAlgebra F C.reduction
    letI := residueAlgebra F C.reduction
    letI := residueTower F C.reduction
    letI : CharP (residueField F P) ℓ :=
      characteristic_of_liesOver F P (Fact.out : ℓ.Prime)
    ∀ r : CompatibleResidueRootLift (localRing F P) C.field (primeRegularExponent ℓ G),
      StableReductionBrauerTraceInput (Fact.out : ℓ.Prime)
        (systemOfLiesOver F P (Fact.out : ℓ.Prime)) r

end Feit.GlobalBrauerResidueConvention
