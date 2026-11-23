import Feit.ClassicalBlockRationalDLInterfaceR7
import Feit.SignedGaloisOperatorFieldR7

/-! The SAME uniquely selected lower rational-series character has the
signed induction equality and the literal complex value-field containment.
Only the registered exact old signed DL bijection and SAME-R Galois
commutation are used. Source-domain instances are deliberately retained.
U must have the fixed published interpretation in root registration
resume7-classical-rational-dl-core-input-registration.json; arbitrary data
of its type is not an approved old input. Original source dual transport,
series membership and centralizer containment are separate obligations. -/

noncomputable section
namespace Feit.ClassicalDLSignedSelectionR7
open ClassicalBlockRationalDLInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)
  (hSigned : SignedSeriesBijectionInput p psi U)
  (hGalois : DLGaloisCommutationInput p psi U)

include hclosed hp hchar hSigned hGalois in
theorem exists_unique_beta_with_field (D : BlockDatum F L)
    (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (hC : fullCentralizerContained F L D s)
    (chi : Irr (rationalGroup F L D false))
    (hchi : chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s)) :
    ∃! beta : Irr (rationalGroup F L D true),
      beta∈series p psi U D true s ∧
      (∀ g,chi g=(sign p psi U D*U.induction D beta.closureValue g : ℂ)) ∧
      chi.field≤beta.field := by
  obtain ⟨beta,hbeta,hunique⟩ := (hSigned D s hs hC).2 chi hchi
  refine ⟨beta,⟨hbeta.1,hbeta.2,?_⟩,?_⟩
  · exact SignedGaloisOperatorFieldR7.field_le (U.induction D) chi beta
      (U.splitRank D true+U.splitRank D false) hbeta.2 (hGalois D beta)
  · intro beta' hbeta'
    exact hunique beta' ⟨hbeta'.1,hbeta'.2.1⟩

end Feit.ClassicalDLSignedSelectionR7
