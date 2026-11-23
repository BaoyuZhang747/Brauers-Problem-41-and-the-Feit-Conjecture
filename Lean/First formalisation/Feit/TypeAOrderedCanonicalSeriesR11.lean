import Feit.TypeAOrderedCanonicalComparisonR11
import Feit.TypeAOrderedToralSeriesR10

/-! WORK ONLY: the first-map contribution to the ordered series comparison.
The character label comes from the explicit conditional canonical datum C;
the column is exactly the existing transported SAME old U column. We prove
the resulting series has the original old-U membership criterion.

This does not identify that column with intrinsic product DL induction,
construct C, register a new input, or release source875/Taylor/BDR. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAOrderedCanonicalSeriesR11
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
local notation "R" => TypeAOrderedReturnIdentificationR10.identification
  F L p D0 r k hk sgn v hv H hH hcard hzero

/-- Canonical labels with the explicit transported SAME-U columns. -/
def series (lower : Bool) (s : rationalDual L p W lower) :
    Set (Irr (rationalGroup L p W lower)) :=
  {chi | ∃ T : TorusPair L p W lower, ∃ hs : s ∈ dualTorusPoints L p W lower T,
    characterInnerProduct
      (fun g => (TypeAOrderedToralTransportR10.toralColumn
        F L p D0 r k hk sgn v hv H hH hcard hzero psi U lower T
        (TypeAOrderedCanonicalTorusCorrespondenceR11.dualCharacter
          F L p D0 r k hk sgn v hv H hH psi C lower T ⟨s, hs⟩) g : ℂ))
      (fun g => chi g) ≠ 0}

theorem series_eq
    (hEval : ClassicalToralDualityEvaluationInterfaceR7.ToralDualityEvaluationInput
      F L p psi U)
    (lower : Bool) (s : rationalDual L p W lower) :
    series F L p D0 r k hk sgn v hv H hH hcard hzero psi U C lower s =
      TypeAOrderedToralTransportR10.series
        F L p D0 r k hk sgn v hv H hH hcard hzero psi U lower s := by
  unfold series TypeAOrderedToralTransportR10.series
  simp_rw [TypeAOrderedCanonicalComparisonR11.dualCharacter_eq
    F L p D0 r k hk sgn v hv H hH hcard hzero psi U C hEval]

/-- SAME parameter and actual irreducible pullback, in both directions. -/
theorem mem_series_iff
    (hEval : ClassicalToralDualityEvaluationInterfaceR7.ToralDualityEvaluationInput
      F L p psi U)
    (lower : Bool) (s : rationalDual L p W lower)
    (beta : Irr (ClassicalBlockRationalDLInterfaceR7.rationalGroup F L D0 lower))
    (betaR : Irr (rationalGroup L p W lower))
    (hbeta : ∀ g, betaR g = beta ((ReturnIdentification.primalEquiv R) lower g)) :
    betaR ∈ series F L p D0 r k hk sgn v hv H hH hcard hzero psi U C lower s ↔
      beta ∈ ClassicalBlockRationalDLInterfaceR7.series p psi U D0 lower
        ((ReturnIdentification.dualEquiv R) lower s) := by
  rw [series_eq F L p D0 r k hk sgn v hv H hH hcard hzero psi U C hEval lower s]
  exact TypeAOrderedToralSeriesR10.mem_series_iff
    F L p D0 r k hk sgn v hv H hH hcard hzero psi U lower s beta betaR hbeta

end Feit.TypeAOrderedCanonicalSeriesR11
