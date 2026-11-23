import Feit.TypeAOrderedReturnIdentificationR10
import Feit.SignedPrimeTorusDenominatorR8
import Feit.SignedComplexRootsR4

/-! WORK ONLY: the canonical correspondence for the actual paired product
tori of ONE ordered datum. This is a proposed published-source interface,
not a kernel construction, axiom, registered input or global inhabitant.

Its intended datum is the inverse Geck--Malle 2.5.7 correspondence for the
realized tori themselves, pulled through their actual point group
equivalences. Geck--Malle 2.4.5 fixes the fractional evaluation and sign.
The tori have trivial Weyl groups. Their positive signed monomial maps and
the SAME psi fix the normalization. The one scalar constant per ambient
factor is the quotient by the diagonal Z*1, not a quotient per weight block.

There is deliberately no old U, old hEval, zero-coordinate map, prescribed
transport equality, second Deligne--Lusztig map or source875 parameter.
An equality to a transported old character must be derived separately from
the actual fractional representatives and the two evaluation theorems.
-/
noncomputable section
open scoped Classical BigOperators
namespace Feit.TypeAOrderedCanonicalTorusCorrespondenceR11
open Matrix PairedCyclicProductToralDomainR9
open ProjectiveDiagonalCentralizerR6 SignedPrimeTorusDenominatorR8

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

local notation "P" => TypeAOrderedReturnIdentificationR10.ordered
  F L p D0 r k hk sgn v hv H hH
local notation "W" => PairedWordDatum.raw P

/-- The intended canonical datum is intrinsic to these exact tori and psi.
The evaluation law is the GM lattice formula, with no old-map equality.
No value of this structure is supplied by this WORK declaration. -/
structure CanonicalCorrespondence where
  toCharacters : ∀ (lower : Bool) (T : TorusPair L p W lower),
    dualTorusPoints L p W lower T ≃* (torusPoints L p W lower T →* ℂˣ)
  gm_evaluation : ∀ (lower : Bool) (T : TorusPair L p W lower)
    (h : ℕ) (xi : Lˣ) (a b : Index r → Fin D0.n → ℤ) (c : Index r → ℤ)
    (u : Index r → Fin D0.n → Lˣ)
    (s : dualTorusPoints L p W lower T) (t : torusPoints L p W lower T),
    0 < h → h.Coprime p →
    (psi xi).val = SignedComplexRootsR4.root (h : ℤ) →
    (∀ j i,
      signedPrimePower p (MatrixData.step (WordDatum.toMatrixData W) j)
        (MatrixData.graph (WordDatum.toMatrixData W) j) *
        a (next r j) (T.permutation j i) - a j i = (h : ℤ) * b j i + c j) →
    (∀ j, s.val.val j = ProjGenLinGroup.mk
      (T.dualConjugator j * diagonalUnit L (Fin D0.n) (fun i => xi ^ a j i) *
        (T.dualConjugator j)⁻¹)) →
    (∀ j, t.val.val j = T.primalConjugator j *
      diagonalUnit L (Fin D0.n) (u j) * (T.primalConjugator j)⁻¹) →
    (∀ j, ∏ i, u j i = 1) →
    ((toCharacters lower T s t : ℂˣ) : ℂ) =
      (psi (∏ j, ∏ i, u j i ^ b j i)).val

/-- The first map only; it does not manufacture a whole published source. -/
def dualCharacter
    (C : CanonicalCorrespondence F L p D0 r k hk sgn v hv H hH psi)
    (lower : Bool) (T : TorusPair L p W lower) :
    dualTorusPoints L p W lower T →* (torusPoints L p W lower T →* ℂˣ) :=
  (C.toCharacters lower T).toMonoidHom

end Feit.TypeAOrderedCanonicalTorusCorrespondenceR11
