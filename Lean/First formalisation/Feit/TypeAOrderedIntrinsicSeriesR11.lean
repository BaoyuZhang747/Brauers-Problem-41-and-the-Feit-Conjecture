import Feit.TypeAOrderedIntrinsicToralInputR11
import Feit.TypeAOrderedCanonicalSeriesR11

/-! WORK ONLY: series formed from the independently specified intrinsic
column K and canonical torus correspondence C. The explicit Taylor input
identifies columns; the already proved label and series comparisons then
give both directions with the same parameter and irreducible pullback.
No canonical witness, intrinsic function, or source input is manufactured.
The full classical interpretation and all-geometric coverage remain separate. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAOrderedIntrinsicSeriesR11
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
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (C : TypeAOrderedCanonicalTorusCorrespondenceR11.CanonicalCorrespondence
    F L p D0 r k hk sgn v hv H hH psi)
  (K : TypeAOrderedIntrinsicToralInputR11.ToralColumn
    F L p D0 r k hk sgn v hv H hH)

local notation "P" => TypeAOrderedReturnIdentificationR10.ordered
  F L p D0 r k hk sgn v hv H hH
local notation "W" => PairedWordDatum.raw P

/-- The actual native-witness series uses K directly, without old U. -/
def series (lower : Bool) (s : rationalDual L p W lower) :
    Set (Irr (rationalGroup L p W lower)) :=
  {chi | ∃ T : TorusPair L p W lower, ∃ hs : s ∈ dualTorusPoints L p W lower T,
    characterInnerProduct
      (fun g => (K lower T
        (TypeAOrderedCanonicalTorusCorrespondenceR11.dualCharacter
          F L p D0 r k hk sgn v hv H hH psi C lower T ⟨s, hs⟩) g : ℂ))
      (fun g => chi g) ≠ 0}

variable (hcard : Nat.card F = p ^ (k * (r + 1))) (hzero : H 0 = 1)
  (U : ClassicalBlockRationalDLInterfaceR7.PublishedSource F L p psi)
  (hProjection : TypeAOrderedIntrinsicToralInputR11.TaylorColumnProjectionStatement
    F L p D0 r k hk sgn v hv H hH hcard hzero psi U K)

local notation "R" => TypeAOrderedReturnIdentificationR10.identification
  F L p D0 r k hk sgn v hv H hH hcard hzero

include hProjection in
/-- Same torus, character and point; the equality is supplied only by the
explicit, separately sourced Taylor statement for this fixed K. -/
theorem column_eq (lower : Bool) (T : TorusPair L p W lower)
    (theta : torusPoints L p W lower T →* ℂˣ)
    (g : rationalGroup L p W lower) :
    K lower T theta g = TypeAOrderedToralTransportR10.toralColumn
      F L p D0 r k hk sgn v hv H hH hcard hzero psi U lower T theta g :=
  hProjection lower T theta g

include hProjection in
theorem series_eq_canonical (lower : Bool) (s : rationalDual L p W lower) :
    series F L p D0 r k hk sgn v hv H hH psi C K lower s =
      TypeAOrderedCanonicalSeriesR11.series
        F L p D0 r k hk sgn v hv H hH hcard hzero psi U C lower s := by
  unfold series TypeAOrderedCanonicalSeriesR11.series
  simp_rw [column_eq F L p D0 r k hk sgn v hv H hH psi K hcard hzero U hProjection]

include hProjection in
/-- Literal membership equivalence with the same original dual parameter
and original irreducible pulled through the actual coordinate projection. -/
theorem mem_series_iff
    (hEval : ClassicalToralDualityEvaluationInterfaceR7.ToralDualityEvaluationInput
      F L p psi U)
    (lower : Bool) (s : rationalDual L p W lower)
    (beta : Irr (ClassicalBlockRationalDLInterfaceR7.rationalGroup F L D0 lower))
    (betaR : Irr (rationalGroup L p W lower))
    (hbeta : ∀ g, betaR g = beta ((ReturnIdentification.primalEquiv R) lower g)) :
    betaR ∈ series F L p D0 r k hk sgn v hv H hH psi C K lower s ↔
      beta ∈ ClassicalBlockRationalDLInterfaceR7.series p psi U D0 lower
        ((ReturnIdentification.dualEquiv R) lower s) := by
  rw [series_eq_canonical F L p D0 r k hk sgn v hv H hH psi C K
    hcard hzero U hProjection lower s]
  exact TypeAOrderedCanonicalSeriesR11.mem_series_iff
    F L p D0 r k hk sgn v hv H hH hcard hzero psi U C hEval lower s beta betaR hbeta

end Feit.TypeAOrderedIntrinsicSeriesR11
