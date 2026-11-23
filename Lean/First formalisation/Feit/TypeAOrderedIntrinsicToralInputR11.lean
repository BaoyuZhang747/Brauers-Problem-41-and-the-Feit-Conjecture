import Feit.TypeAOrderedCanonicalTorusCorrespondenceR11
import Feit.TypeAOrderedTorusZeroEquivR10

/-! WORK ONLY: minimal source statements for ONE actual ordered domain.
No axiom, inhabitant, global source, or consumer is declared here.

CanonicalExistenceStatement concerns the inverse GM correspondence on the
realized tori themselves, with SAME psi and its intrinsic fractional law.
It does not assert an equality with old U.

ToralColumn is only a carrier type. In a proposed source registration K must
be ONE fixed genuine Deligne--Lusztig column function on the actual ordered
SL / determinant-one block-Levi model, defined independently of old U and
coordinate-zero transport. TaylorColumnProjectionStatement is the precise
Taylor 8.3 theorem for that fixed function. It is not a law for arbitrary K.

The separate source contract pins that intrinsic definition, the actual
classical models and point maps, and every primary hypothesis. This file
does not manufacture K by transporting U, interpret an arbitrary K, or
register universal source875, all-geometric coverage, or fixed-C BDR. -/
noncomputable section
open scoped Classical
namespace Feit.TypeAOrderedIntrinsicToralInputR11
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

local notation "P" => TypeAOrderedReturnIdentificationR10.ordered
  F L p D0 r k hk sgn v hv H hH
local notation "W" => PairedWordDatum.raw P

/-- Only the exact dependent function type; no function is chosen here. -/
def ToralColumn : Type :=
  ∀ (lower : Bool) (T : TorusPair L p W lower),
    (torusPoints L p W lower T →* ℂˣ) →
      rationalGroup L p W lower → cyclotomicClosure

/-- The intended witness is the U-free GM construction, not a supplied
transport equality. No witness is asserted by this transparent Prop. -/
def CanonicalExistenceStatement
    (psi : SourceFiniteFieldConventionR5.Convention L p) : Prop :=
  Nonempty (TypeAOrderedCanonicalTorusCorrespondenceR11.CanonicalCorrespondence
    F L p D0 r k hk sgn v hv H hH psi)

variable (hcard : Nat.card F = p ^ (k * (r + 1))) (hzero : H 0 = 1)
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : ClassicalBlockRationalDLInterfaceR7.PublishedSource F L p psi)

/-- Exact raw DL projection for the fixed intrinsic K specified by the
source contract and the already registered genuine old U. No hEval or
dual parameter is needed, and no sign or Tate scalar is inserted. -/
def TaylorColumnProjectionStatement
    (K : ToralColumn F L p D0 r k hk sgn v hv H hH) : Prop :=
  ∀ (lower : Bool) (T : TorusPair L p W lower)
    (theta : torusPoints L p W lower T →* ℂˣ)
    (g : rationalGroup L p W lower),
    K lower T theta g =
      U.toralColumn D0 lower
        (TypeAOrderedTorusZeroR10.torusPair
          F L p D0 r k hk sgn v hv H hH lower T hcard hzero)
        (theta.comp (TypeAOrderedTorusZeroEquivR10.primalEquiv
          F L p D0 r k hk sgn v hv H hH hcard hzero lower T).symm.toMonoidHom)
        ((ReturnIdentification.primalEquiv
          (TypeAOrderedReturnIdentificationR10.identification
            F L p D0 r k hk sgn v hv H hH hcard hzero)) lower g)

end Feit.TypeAOrderedIntrinsicToralInputR11
