import Feit.ClassicalBlockDLCovarianceInterfaceR7

/-! SAME-R covariance transports the signed character equality. On a
preserved actual rational series, uniqueness then identifies the stabilizers
of the SAME upper and lower characters. Registered old clauses retain their
fixed published interpretation; no selected-character covariance is assumed. -/

noncomputable section
namespace Feit.ClassicalDLSignedEquivarianceR7
open ClassicalBlockRationalDLInterfaceR7 ClassicalBlockDLEquivarianceInterfaceR7
open ClassicalBlockDLCovarianceInterfaceR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [hclosed : IsAlgClosed L]
  (p : ℕ) [hp : Fact p.Prime] [hchar : CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : PublishedSource F L p psi)
  (hCovariance : DLAutomorphismCommutationInput F L p psi U)

include hclosed hp hchar hCovariance in
theorem signed_transport (D : BlockDatum F L) (A : PairedBlockAction F L p D)
    (chi : Irr (rationalGroup F L D false))
    (beta : Irr (rationalGroup F L D true))
    (heq : ∀g,chi g=(sign p psi U D*U.induction D beta.closureValue g : ℂ)) :
    ∀g,Irr.automorphism (A.primalAction false) chi g=
      (sign p psi U D*U.induction D
        (Irr.automorphism (A.primalAction true) beta).closureValue g : ℂ) := by
  have hc : (Irr.automorphism (A.primalAction true) beta).closureValue=
      fun m => beta.closureValue ((A.primalAction true).symm m) := by
    funext m
    apply Subtype.ext
    simp only [Irr.closureValue_coe,Irr.automorphism_apply]
  intro g
  rw [hc,hCovariance D A beta g,Irr.automorphism_apply]
  exact heq _

variable (hSigned : SignedSeriesBijectionInput p psi U)

include hclosed hp hchar hCovariance hSigned in
theorem fixed_iff (D : BlockDatum F L) (A : PairedBlockAction F L p D)
    (s : rationalDual F L D true) (hs : semisimple F L D s.val)
    (hC : fullCentralizerContained F L D s)
    (chi : Irr (rationalGroup F L D false))
    (hchi : chi∈series p psi U D false (lowerToUpperDual (F:=F) (L:=L) D s))
    (beta : Irr (rationalGroup F L D true))
    (hbeta : beta∈series p psi U D true s)
    (heq : ∀g,chi g=(sign p psi U D*U.induction D beta.closureValue g : ℂ))
    (hseries : ∀gamma : Irr (rationalGroup F L D true),
      gamma∈series p psi U D true s ↔
        Irr.automorphism (A.primalAction true) gamma∈series p psi U D true s) :
    Irr.automorphism (A.primalAction false) chi=chi ↔
      Irr.automorphism (A.primalAction true) beta=beta := by
  have ht := signed_transport F L p psi U hCovariance D A chi beta heq
  constructor
  · intro hfix
    obtain ⟨beta0,hbeta0,hunique⟩ := (hSigned D s hs hC).2 chi hchi
    have hb0 : beta=beta0 := hunique beta ⟨hbeta,heq⟩
    have ha0 : Irr.automorphism (A.primalAction true) beta=beta0 := by
      apply hunique _ ⟨(hseries beta).mp hbeta,?_⟩
      intro g
      simpa only [hfix] using ht g
    exact ha0.trans hb0.symm
  · intro hfix
    ext g
    have h := ht g
    rw [hfix] at h
    exact h.trans (heq g).symm

end Feit.ClassicalDLSignedEquivarianceR7
