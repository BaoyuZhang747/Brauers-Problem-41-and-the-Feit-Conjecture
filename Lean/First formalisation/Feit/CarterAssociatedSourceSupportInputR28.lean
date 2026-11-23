import Feit.CarterArbitraryMovingThetaR15
import Feit.CarterCoefficientSupportR15

/-! Associated-cuspidal support theory, on two explicit inducing sources.

This is an independent published-background input for the actual split finite
reductive datum. Its interpretation on the original root/BN carrier remains
an external U obligation. Neither StructuralDomain nor the original eight
Carter signatures constructs an inhabitant of this predicate.

Carter 10.1.3--10.1.5 supplies the averaged maps and support basis; the
two-source line statement is the Schur/support-kernel consequence. The
additive product uses 10.2.2--10.2.5, with successive transported sources.
Supported invertibility additionally uses the nonzero reverse constant and
rank-one quadratic in 10.5.1--10.5.3, and reduced galleries in 10.7.2.
It is not asserted to follow from 10.1.3 alone. The literal averages use
1/card(U_target); support is unchanged by their nonzero normalizing scalars.

There is no field automorphism, corrected operator, opposition element,
commutation conclusion, norm, q-exponent, or whole-reflection hypothesis in
this input. Those attachments and manuscript deductions remain separate.
-/
noncomputable section
namespace Feit.CarterAssociatedSourceSupportInputR28
open Representation CoinductionSupport
open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
open CarterArbitraryMovingThetaR15

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)
  (hgeo : StandardLeviSplits C)

/-- The actual coinduced action of the displayed Levi representation. -/
abbrev induced (J : Finset I) (hJ : J ⊆ b.support) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ)) :=
  coind (C.parabolic b J).subtype (standardInflated C hgeo J hJ rho)

/-- Literal kernel support for a map between the two displayed sources.
The target parabolic is on the left; the source parabolic is on the right. -/
def SupportedBetween (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    {d e : ℕ} (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (tau : Representation ℂ (C.levi K) (Fin e → ℂ))
    (A : IntertwiningMap (induced C hgeo J hJ rho) (induced C hgeo K hK tau))
    (n : G) : Prop :=
  ∀ v x, (¬ ∃ a : C.parabolic b K, ∃ c : C.parabolic b J,
    x = (a : G) * n * (c : G)) →
    (A (supportedUnit (C.parabolic b J) (standardInflated C hgeo J hJ rho) v)).val x = 0

variable {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)

/-- Uniform established support facts. All three inducing representations,
their simple subsets, chosen lifts, and exact source transports are visible.
This records an input, not its original finite-reductive interpretation. -/
structure AssociatedSourceSupportInput : Prop where
  line : ∀ (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (d e : ℕ) (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (tau : Representation ℂ (C.levi K) (Fin e → ℂ)),
    IsIrreducible rho → Cuspidal C J rho →
    IsIrreducible tau → Cuspidal C K tau →
    ∀ (w : D.W), C.imageSimple w J = K → ∀ (n : D.N),
    QuotientGroup.mk' (D.B.subgroupOf D.N) n = w →
    ∀ A B : IntertwiningMap (induced C hgeo J hJ rho) (induced C hgeo K hK tau),
    SupportedBetween C hgeo J K hJ hK rho tau A (n : G) →
    SupportedBetween C hgeo J K hJ hK rho tau B (n : G) →
    B ≠ 0 → ∃ c : ℂ, A = c • B
  associated_equiv : ∀ (J K : Finset I) (hJ : J ⊆ b.support) (hK : K ⊆ b.support)
    (d e : ℕ) (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (tau : Representation ℂ (C.levi K) (Fin e → ℂ)),
    IsIrreducible rho → Cuspidal C J rho →
    IsIrreducible tau → Cuspidal C K tau →
    ∀ (w : D.W) (hw : C.imageSimple w J = K) (n : D.N)
      (hn : QuotientGroup.mk' (D.B.subgroupOf D.N) n = w),
    Representation.Equiv (transportedRho C J K (n : G)
      (inverse_levi_mem C hBN hroot J K w hw n hn) rho) tau →
    ∃ E : Representation.Equiv (induced C hgeo J hJ rho) (induced C hgeo K hK tau),
      SupportedBetween C hgeo J K hJ hK rho tau E.toIntertwiningMap (n : G)
  additive_support : ∀ (J K M : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support) (hM : M ⊆ b.support)
    (d e f : ℕ) (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (tau : Representation ℂ (C.levi K) (Fin e → ℂ))
    (upsilon : Representation ℂ (C.levi M) (Fin f → ℂ)),
    IsIrreducible rho → Cuspidal C J rho →
    IsIrreducible tau → Cuspidal C K tau →
    IsIrreducible upsilon → Cuspidal C M upsilon →
    ∀ (w v : D.W), C.imageSimple w K = M → C.imageSimple v J = K →
    C.coxeter.length (w * v) = C.coxeter.length w + C.coxeter.length v →
    ∀ (a b' : D.N), QuotientGroup.mk' (D.B.subgroupOf D.N) a = w →
    QuotientGroup.mk' (D.B.subgroupOf D.N) b' = v →
    ∀ (A : IntertwiningMap (induced C hgeo K hK tau) (induced C hgeo M hM upsilon))
      (B : IntertwiningMap (induced C hgeo J hJ rho) (induced C hgeo K hK tau)),
    SupportedBetween C hgeo K M hK hM tau upsilon A (a : G) →
    SupportedBetween C hgeo J K hJ hK rho tau B (b' : G) →
    SupportedBetween C hgeo J M hJ hM rho upsilon (A.comp B) ((a : G) * (b' : G))

end Feit.CarterAssociatedSourceSupportInputR28
