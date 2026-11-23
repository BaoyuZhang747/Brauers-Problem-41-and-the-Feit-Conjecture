import Feit.TypeAOrderedCanonicalTorusCorrespondenceR11
import Feit.TypeAOrderedTorusFractionDataR11
import Feit.TypeAOrderedToralEvaluationR10

/-! WORK ONLY: compare the first canonical toral map with the transported
SAME old U on the actual ordered subclass. The fractional witnesses are
constructed for each actual pair of points. The two evaluation formulas
then determine the same character; equality to U is not a defining field.

The canonical-correspondence interface is still unregistered WORK data.
This theorem supplies neither its inhabitant nor a second DL map, global
source875 value, or geometric interpretation of an arbitrary fixed V. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.TypeAOrderedCanonicalComparisonR11
open Matrix PairedCyclicProductToralDomainR9

variable (F L : Type) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (D0 : ClassicalBlockRationalDLInterfaceR7.BlockDatum F L)
  (r k : ℕ) (hk : 0 < k) (sgn : Bool) (v : Equiv.Perm (Fin D0.n))
  (hv : ∀ i j, D0.weight (v i) = D0.weight (v j) ↔ D0.weight i = D0.weight j)
  (H : Index r → GeneralLinearGroup (Fin D0.n) L)
  (hH : ∀ j, H j ∈ GeneralLinearWeightCentralizerR6.centralizer
    (Fin D0.n) D0.weight L)
  (hcard : Nat.card F = p ^ (k * (r + 1))) (hzero : H 0 = 1)
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : ClassicalBlockRationalDLInterfaceR7.PublishedSource F L p psi)
  (C : TypeAOrderedCanonicalTorusCorrespondenceR11.CanonicalCorrespondence
    F L p D0 r k hk sgn v hv H hH psi)

local notation "P" => TypeAOrderedReturnIdentificationR10.ordered
  F L p D0 r k hk sgn v hv H hH
local notation "W" => PairedWordDatum.raw P

/-- The canonical fractional law and the existing old evaluation law
agree on constructed witnesses for every actual native s and t. -/
theorem dualCharacter_eq
    (hEval : ClassicalToralDualityEvaluationInterfaceR7.ToralDualityEvaluationInput
      F L p psi U)
    (lower : Bool) (T : TorusPair L p W lower)
    (s : dualTorusPoints L p W lower T) :
    TypeAOrderedCanonicalTorusCorrespondenceR11.dualCharacter
      F L p D0 r k hk sgn v hv H hH psi C lower T s =
    TypeAOrderedToralTransportR10.dualCharacter
      F L p D0 r k hk sgn v hv H hH hcard hzero psi U lower T s := by
  apply MonoidHom.ext
  intro t
  obtain ⟨h, xi, a, b, c, u, hh, hcop, hxi, hrel, hs, ht, hdet⟩ :=
    TypeAOrderedTorusFractionDataR11.exists_fraction_data
      F L p D0 r k hk sgn v hv H hH hcard hzero psi lower T s t
  have hcanonical := C.gm_evaluation lower T h xi a b c u s t
    hh hcop hxi hrel hs ht hdet
  have hold := TypeAOrderedToralEvaluationR10.dualCharacter_apply
    F L p D0 r k hk sgn v hv H hH hcard hzero psi U hEval
    lower T h xi a b c u s t hh hcop hxi hrel hs ht hdet
  apply Units.ext
  exact hcanonical.trans (congrArg (fun z : ℂˣ => (z : ℂ)) hold).symm

end Feit.TypeAOrderedCanonicalComparisonR11
