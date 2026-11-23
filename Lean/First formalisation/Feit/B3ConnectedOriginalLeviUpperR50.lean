import Feit.B3ConnectedOriginalCuspidalResponseR50
import Feit.CyclicLeviPrescribedRepresentationR29
import Feit.CyclicRepresentationGeneratorR18

/-! The original SO5 upper supplies the generator on the literal connected
B3 Levi. Pullback by the actual GL1 x SO5 projection and the rational epsilon5
character retain its vector space and generator. Field covariance and period
are derived, then the existing prescribed-cyclic constructor supplies the
actual Levi upper. No extension or covariance outcome is an original input. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalLeviUpperR50
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftInflatedSourceR14 (lowerAction)

variable {G H V : Type*} [Group G] [Fintype G] [Group H]
  [AddCommGroup V] [Module ℂ V]
  (phi : MulAut G) (L : Subgroup G) (hL : L.map phi.toMonoidHom=L)
  (pi : L →* H) (psi : MulAut H)
  (hpi : ∀ l, pi (lowerAction phi L 1 hL (Subgroup.one_mem _) l)=psi (pi l))
  (horder : orderOf psi=orderOf phi)
  (tau : Representation ℂ H V) (X : Representation ℂ (Ambient psi) V)
  (hX : ∀ h, X (SemidirectProduct.inl h)=tau h)
  (epsilon : L →* ℂˣ)
  (hepsilon : ∀ l, epsilon (lowerAction phi L 1 hL (Subgroup.one_mem _) l)=epsilon l)

def originalLambda : Representation ℂ L V :=
  B3ConnectedOriginalCuspidalResponseR50.originalTwistedPullback tau pi epsilon

def originalGenerator : (Module.End ℂ V)ˣ := X.asGroupHom (generatorElement psi)

include hpi hX hepsilon in
theorem original_covariance (l : L) :
    (originalGenerator psi X).val * originalLambda L pi tau epsilon l *
      (originalGenerator psi X).inv =
        originalLambda L pi tau epsilon (lowerAction phi L 1 hL (Subgroup.one_mem _) l) := by
  change (originalGenerator psi X).val * ((epsilon l : ℂ) • tau (pi l)) *
    (originalGenerator psi X).inv =
      (epsilon (lowerAction phi L 1 hL (Subgroup.one_mem _) l) : ℂ) •
        tau (pi (lowerAction phi L 1 hL (Subgroup.one_mem _) l))
  rw [hepsilon,hpi,mul_smul_comm,smul_mul_assoc]
  exact congrArg (fun T : Module.End ℂ V => (epsilon l : ℂ) • T)
    (CyclicRepresentationGeneratorR18.covariance psi tau X hX (pi l))

include horder in
theorem original_period : originalGenerator psi X ^ orderOf phi=1 := by
  rw [←horder]
  exact CyclicRepresentationGeneratorR18.period psi X

def originalLeviUpper : Representation ℂ (carrier phi L 1) V :=
  CyclicLeviPrescribedRepresentationR29.representation phi L hL
    (originalLambda L pi tau epsilon) (originalGenerator psi X)
    (original_covariance phi L hL pi psi hpi tau X hX epsilon hepsilon)
    (original_period phi psi horder X)

theorem originalLeviUpper_normal (l : L) :
    originalLeviUpper phi L hL pi psi hpi horder tau X hX epsilon hepsilon
      (lowerHom phi L 1 l)=originalLambda L pi tau epsilon l :=
  CyclicLeviPrescribedRepresentationR29.representation_lowerHom phi L hL
    (originalLambda L pi tau epsilon) (originalGenerator psi X)
    (original_covariance phi L hL pi psi hpi tau X hX epsilon hepsilon)
    (original_period phi psi horder X) l

theorem originalLeviUpper_generator :
    originalLeviUpper phi L hL pi psi hpi horder tau X hX epsilon hepsilon
      (CyclicLiftQuotientR14.generator phi L 1)=X (generatorElement psi) :=
  CyclicLeviPrescribedRepresentationR29.representation_generator phi L hL
    (originalLambda L pi tau epsilon) (originalGenerator psi X)
    (original_covariance phi L hL pi psi hpi tau X hX epsilon hepsilon)
    (original_period phi psi horder X)

set_option pp.maxSteps 20000 in
#check originalLambda
set_option pp.maxSteps 20000 in
#check originalGenerator
set_option pp.maxSteps 20000 in
#check original_covariance
set_option pp.maxSteps 20000 in
#check original_period
set_option pp.maxSteps 20000 in
#check originalLeviUpper
set_option pp.maxSteps 20000 in
#check originalLeviUpper_normal
set_option pp.maxSteps 20000 in
#check originalLeviUpper_generator
end Feit.B3ConnectedOriginalLeviUpperR50
