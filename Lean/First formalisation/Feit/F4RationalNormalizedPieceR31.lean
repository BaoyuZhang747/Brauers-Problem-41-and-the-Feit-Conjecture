import Feit.F4RationalGradedPullbackR31
import Feit.PrescribedCyclicRepresentationR14
import Feit.SemilinearCharacterTransportR22

/-! Normalize one SAME graded piece on the literal cyclic preimage A.
The original application uses A=B2, its internal normal subgroup, and the
pure outer lift gamma^b. No replacement semidirect product is chosen.
The geometric pullback and its Frobenius scalar precede beta and all responses. -/
noncomputable section
open scoped TensorProduct
namespace Feit.F4RationalNormalizedPieceR31
open CyclicQuotientActionExtension
open F4RationalGradedPullbackR31
open ScalarNormalizedBaseChangeR29

variable {A B K Ω W : Type*} [Group A] [Field K] [Field Ω] [Algebra K Ω]
  [AddCommGroup W] [Module K W]
  (N : Subgroup A) [N.Normal] (a : A) (m : ℕ)
  (hm : 0 < m) (horder : orderOf (QuotientGroup.mk' N a) = m)
  (hgen : Subgroup.zpowers (QuotientGroup.mk' N a) = ⊤) (ha : a ^ m = 1)
  (D : Geometry (B := B) (conjugationAction N a) m)
  (P : (admissible D)ᵐᵒᵖ →* Module.End K W) (mu : Kˣ)
  (hF : P (MulOpposite.op (admissibleFrobenius D)) =
    (ModularCyclicExtension.scalarUnit (V := W) mu).val)
  (beta : Ωˣ) (hbeta : beta ^ m = Units.map (algebraMap K Ω).toMonoidHom mu)

include horder ha in
theorem powerElement_eq_one : powerElement N a = 1 := by
  apply Subtype.ext
  change a ^ orderOf (QuotientGroup.mk' N a) = 1
  rw [horder]
  exact ha

include horder ha hbeta in
theorem normalized_power :
    normalized beta (inverseOperator D P mu hm hF) ^
      orderOf (QuotientGroup.mk' N a) =
        (IntegralReduction.baseChange (k := Ω) (normal D P)).asGroupHom
          (powerElement N a) := by
  rw [powerElement_eq_one N a m horder ha, map_one, horder]
  exact normalized_period beta (inverseOperator D P mu hm hF) mu m
    (inverseOperator_power D P mu hm hF) hbeta

/-- One representation is constructed before any coefficient response. -/
def representation : Representation Ω A (Ω ⊗[K] W) :=
  PrescribedCyclicRepresentationR14.representation N a
    (IntegralReduction.baseChange (k := Ω) (normal D P))
    (normalized beta (inverseOperator D P mu hm hF))
    (normalized_covariance (normal D P) (conjugationAction N a) beta
      (inverseOperator D P mu hm hF) (inverseOperator_covariance D P mu hm hF))
    hgen (normalized_power N a m hm horder ha D P mu hF beta hbeta)

theorem representation_subgroup (n : N) :
    representation N a m hm horder hgen ha D P mu hF beta hbeta (n : A) =
      (normal D P n).baseChange Ω :=
  PrescribedCyclicRepresentationR14.representation_subgroup _ _ _ _ _ _ _ n

theorem representation_generator :
    representation N a m hm horder hgen ha D P mu hF beta hbeta a =
      (normalized beta (inverseOperator D P mu hm hF)).val :=
  PrescribedCyclicRepresentationR14.representation_generator _ _ _ _ _ _ _

variable [FiniteDimensional K W]

theorem character_subgroup (n : N) :
    (representation N a m hm horder hgen ha D P mu hF beta hbeta).character (n : A) =
      algebraMap K Ω ((normal D P).character n) := by
  change LinearMap.trace Ω _
    (representation N a m hm horder hgen ha D P mu hF beta hbeta (n : A)) = _
  rw [representation_subgroup, LinearMap.trace_baseChange]
  rfl

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The prescribed line on the actual quotient extends from the pure lift. -/
theorem coefficient_return (sigma : Ω ≃ₐ[K] Ω) (nu : A ⧸ N →* Ωˣ)
    (hnu : (nu (QuotientGroup.mk' N a) : Ω) = sigma (beta : Ω) / (beta : Ω))
    (g : A) (x : Ω ⊗[K] W) :
    coefficientEquiv sigma
      (representation N a m hm horder hgen ha D P mu hF beta hbeta g x) =
      (nu (QuotientGroup.mk' N g) : Ω) •
        representation N a m hm horder hgen ha D P mu hF beta hbeta g
          (coefficientEquiv sigma x) := by
  refine PrescribedCyclicRepresentationR14.representation_semilinear_return N a
    (IntegralReduction.baseChange (k := Ω) (normal D P))
    (normalized beta (inverseOperator D P mu hm hF))
    (normalized_covariance (normal D P) (conjugationAction N a) beta
      (inverseOperator D P mu hm hF) (inverseOperator_covariance D P mu hm hF))
    hgen (normalized_power N a m hm horder ha D P mu hF beta hbeta)
    sigma.toRingEquiv (coefficientEquiv sigma) nu ?_ ?_ g x
  · intro n y
    exact coefficientEquiv_representation sigma (normal D P) n y
  · intro y
    rw [hnu]
    exact coefficientEquiv_normalized sigma beta (inverseOperator D P mu hm hF) y

theorem character_return (sigma : Ω ≃ₐ[K] Ω) (nu : A ⧸ N →* Ωˣ)
    (hnu : (nu (QuotientGroup.mk' N a) : Ω) = sigma (beta : Ω) / (beta : Ω))
    (g : A) :
    sigma ((representation N a m hm horder hgen ha D P mu hF beta hbeta).character g) =
      (nu (QuotientGroup.mk' N g) : Ω) *
        (representation N a m hm horder hgen ha D P mu hF beta hbeta).character g := by
  let R := representation N a m hm horder hgen ha D P mu hF beta hbeta
  let z : Ω := nu (QuotientGroup.mk' N g)
  have ht := SemilinearCharacterTransportR22.trace_transport sigma.toRingEquiv
    (coefficientEquiv (V := W) sigma) (R g) (z • R g)
    (coefficient_return N a m hm horder hgen ha D P mu hF beta hbeta sigma nu hnu g)
  change sigma.toRingEquiv (LinearMap.trace Ω _ (R g)) = z * LinearMap.trace Ω _ (R g)
  rw [← ht, map_smul, smul_eq_mul]

end Feit.F4RationalNormalizedPieceR31
