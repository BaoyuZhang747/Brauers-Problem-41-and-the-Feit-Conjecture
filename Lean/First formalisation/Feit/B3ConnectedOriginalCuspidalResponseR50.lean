import Feit.CyclicLeviFieldResponseR28
import Feit.OrdinaryTwistDeterminant

/-! The connected B3 residual branch retains the SAME prescribed lower
coefficient response. Rational epsilon5 twist and the literal Levi projection
preserve its scalar. The existing cyclic coinduction then transports that
prescribed line, rather than choosing a fresh return after induction. This is
an intermediate operator join; the original n=2 source and relative rank-one
projector application remain separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalCuspidalResponseR50
open Representation
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftSourceTransportR14 (lowerHom)
open ParabolicLeviProjectionR13 (inflate)
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

section Twist
variable {G H V : Type*} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
  (X : Representation ℂ G V) (j : H →* G) (epsilon : H →* ℂˣ)
  (hepsilon : ∀ h, ∃ c : ℚ, (epsilon h : ℂ)=(c : ℂ))
  (sigma : ℂ ≃ₐ[ℚ] ℂ)
local instance : RingHomInvPair sigma.toRingEquiv.toRingHom sigma.symm.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma.toRingEquiv
local instance : RingHomInvPair sigma.symm.toRingEquiv.toRingHom sigma.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma.toRingEquiv
variable (A : V ≃ₛₗ[sigma.toRingEquiv.toRingHom] V)
  (nu : G →* ℂˣ)
  (hX : ∀ g v, A (X g v)=(nu g : ℂ) • X g (A v))

def originalTwistedPullback : Representation ℂ H V :=
  WreathTensor.scalarTwist epsilon (X.comp j)

include hepsilon hX in
theorem original_twisted_pullback_return (h : H) (v : V) :
    A (originalTwistedPullback X j epsilon h v)=
      (nu (j h) : ℂ) • originalTwistedPullback X j epsilon h (A v) := by
  obtain ⟨c,hc⟩ := hepsilon h
  change A ((epsilon h : ℂ) • X (j h) v)=
    (nu (j h) : ℂ) • ((epsilon h : ℂ) • X (j h) (A v))
  rw [hc,A.map_smulₛₗ]
  change sigma (c : ℂ) • A (X (j h) v)=_
  have hs : sigma (c : ℂ)=(c : ℂ) := sigma.commutes c
  rw [hs,hX]
  exact smul_comm _ _ _
end Twist

section Induction
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  (phi : MulAut G) (P L U : Subgroup G) (hLP : L≤P) (hUP : U≤P)
  (hdis : L⊓U=⊥) (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G)=l*u)
  [(U.subgroupOf P).Normal]
  (hP : P.map phi.toMonoidHom=P) (hL : L.map phi.toMonoidHom=L)
  (hU : U.map phi.toMonoidHom=U)
  (rho : Representation ℂ L V) (Xi : Representation ℂ (carrier phi L 1) V)
  (hext : ∀ l : L, Xi (lowerHom phi L 1 l)=rho l)
  (nu : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    carrier phi L 1 ⧸ (lower phi L).subgroupOf (carrier phi L 1) →* ℂˣ)
  (gamma : ℂ ≃+* ℂ)
local instance : RingHomInvPair gamma.toRingHom gamma.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv gamma
local instance : RingHomInvPair gamma.symm.toRingHom gamma.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm gamma
variable (A : V ≃ₛₗ[gamma.toRingHom] V)
  (hXi : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    ∀ h v, A (Xi h v)=(nu (QuotientGroup.mk'
      ((lower phi L).subgroupOf (carrier phi L 1)) h) : ℂ) • Xi h (A v))

local notation "R" => inflate P L U hLP hUP hdis hfactor rho
local notation "CP" => Representation.coindV P.subtype (R)
local notation "AC" => CyclicLiftCarrierCoefficientReturnR14.coefficientEquiv
  phi L 1 hL (Subgroup.one_mem _) Xi rho hext nu gamma A hXi P U hLP hUP hdis hfactor
local notation "C" => CyclicLeviFieldInductionR28.fieldUnit
  phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext
local notation "E" => CyclicLeviFieldInductionR28.extension
  phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext
local notation "line" => transportedLine phi L 1 hL (Subgroup.one_mem _)
  (orderOf phi) rfl (map_one phi) (Subgroup.pow_mem L (Subgroup.one_mem _) (orderOf phi))

theorem original_induced_same_return (a : CyclicAutomorphismAmbient.Ambient phi) (f : CP) :
    AC (E a f)=((line) nu (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi) a) : ℂ) •
      E a (AC f) := by
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  apply CyclicAutomorphismSemilinearReturnR16.return_of_inl_generator
    phi gamma AC ((line) nu) E _ _ a f
  · intro g x
    rw [CyclicLeviFieldInductionR28.extension_inl]
    exact CyclicLiftCarrierCoefficientReturnR14.coefficientEquiv_right
      phi L 1 hL (Subgroup.one_mem _) Xi rho hext nu gamma A hXi
      P U hLP hUP hdis hfactor g x
  · intro x
    rw [CyclicLeviFieldInductionR28.extension_generator]
    apply Subtype.ext
    funext g
    change A (((C).val x).val g)=
      ((line) nu (CyclicAutomorphismAmbient.generator phi) : ℂ) •
        ((C).val (AC x)).val g
    rw [CyclicLeviFieldInductionR28.field_value,
      CyclicLeviFieldInductionR28.field_value,
      CyclicLiftQuotientR14.transportedLine_generator]
    exact CyclicLiftCarrierCoefficientReturnR14.sourceUnit_return
      phi L 1 hL (Subgroup.one_mem _) Xi nu gamma A hXi (x.val (phi.symm g))
end Induction

set_option pp.maxSteps 20000 in
#check originalTwistedPullback
set_option pp.maxSteps 20000 in
#check original_twisted_pullback_return
set_option pp.maxSteps 20000 in
#check original_induced_same_return
end Feit.B3ConnectedOriginalCuspidalResponseR50
