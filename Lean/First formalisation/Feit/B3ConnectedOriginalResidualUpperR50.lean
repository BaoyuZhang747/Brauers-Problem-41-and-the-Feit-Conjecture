import Feit.B3ConnectedOriginalCuspidalResponseR50
import Feit.MultiplicityOneTwistR6
import Feit.CyclicAutomorphismCharacters
import Feit.CyclicComplexCharacterReturnR20

/-! Select each original residual constituent once, before any coefficient
automorphism. The retained multiplicity-one projector selects an actual upper
from the literal induced Levi upper; the same prescribed quotient line passes
through the existing semilinear trace and selection theorems. No new projector
or Hecke algebra is constructed. Original residual multiplicity, rationality,
field invariance and SO5 source application remain explicit caller obligations. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalResidualUpperR50
open Representation CyclicAutomorphismAmbient MultiplicityOneSelectionR6
open CyclicLiftQuotientR14 (carrier lowerNormal transportedLine)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftSourceTransportR14 (lowerHom)
open ParabolicLeviProjectionR13 (inflate)

variable {G V : Type} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (phi : MulAut G) (P L U : Subgroup G) (hLP : L≤P) (hUP : U≤P)
  (hdis : L⊓U=⊥) (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G)=l*u)
  [(U.subgroupOf P).Normal]
  (hP : P.map phi.toMonoidHom=P) (hL : L.map phi.toMonoidHom=L)
  (hU : U.map phi.toMonoidHom=U)
  (rho : Representation ℂ L V) (Xi : Representation ℂ (carrier phi L 1) V)
  (hext : ∀ l : L, Xi (lowerHom phi L 1 l)=rho l)
  (chi : Irr G) (hinv : ∀ g, chi (phi g)=chi g)
  (hmult : characterInnerProduct (normalCharacter phi chi : normal phi → ℂ)
    ((CyclicLeviFieldInductionR28.extension phi P L U hLP hUP hdis hfactor
      hP hL hU rho Xi hext).character ∘ (normal phi).subtype)=1)

local notation "E" => CyclicLeviFieldInductionR28.extension
  phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext

def originalSelected : OrdinaryIrreducibleCharacter (Ambient phi) :=
  selected (normal phi) (normalCharacter phi chi)
    (normalCharacter_invariant phi chi hinv) E hmult

theorem originalSelected_normal (g : G) :
    (originalSelected phi P L U hLP hUP hdis hfactor hP hL hU
      rho Xi hext chi hinv hmult).character (SemidirectProduct.inl g)=chi g := by
  have h := selected_extends (normal phi) (normalCharacter phi chi)
    (normalCharacter_invariant phi chi hinv) E hmult (normalEquiv phi g)
  simpa only [originalSelected,normalCharacter_apply,MulEquiv.symm_apply_apply,normalEquiv_val] using h

variable (gamma : ℂ ≃+* ℂ)
local instance : RingHomInvPair gamma.toRingHom gamma.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv gamma
local instance : RingHomInvPair gamma.symm.toRingHom gamma.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm gamma
variable
  (nu : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    carrier phi L 1 ⧸ (lower phi L).subgroupOf (carrier phi L 1) →* ℂˣ)
  (A : V ≃ₛₗ[gamma.toRingHom] V)
  (hXi : letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    ∀ h v, A (Xi h v)=(nu (QuotientGroup.mk'
      ((lower phi L).subgroupOf (carrier phi L 1)) h) : ℂ) • Xi h (A v))
  (hchi : ∀ g, gamma (chi g)=chi g)

local notation "line" => transportedLine phi L 1 hL (Subgroup.one_mem _)
  (orderOf phi) rfl (map_one phi) (Subgroup.pow_mem L (Subgroup.one_mem _) (orderOf phi))

include hXi hchi in
theorem originalSelected_same_return (a : Ambient phi) :
    gamma ((originalSelected phi P L U hLP hUP hdis hfactor hP hL hU
      rho Xi hext chi hinv hmult).character a)=
        ((line) nu (QuotientGroup.mk' (normal phi) a) : ℂ) *
          (originalSelected phi P L U hLP hUP hdis hfactor hP hL hU
            rho Xi hext chi hinv hmult).character a := by
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  apply MultiplicityOneTwistR6.selected_return (normal phi) (normalCharacter phi chi)
    (normalCharacter_invariant phi chi hinv) E hmult gamma _ ((line) nu) _ a
  · intro n
    rw [normalCharacter_apply,hchi]
  · intro b
    exact CyclicComplexCharacterReturnR20.character_return E gamma
      (CyclicLiftCarrierCoefficientReturnR14.coefficientEquiv
        phi L 1 hL (Subgroup.one_mem _) Xi rho hext nu gamma A hXi
        P U hLP hUP hdis hfactor)
      (fun c => ((line) nu (QuotientGroup.mk' (normal phi) c) : ℂ))
      (B3ConnectedOriginalCuspidalResponseR50.original_induced_same_return
        phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext nu gamma A hXi) b

set_option pp.maxSteps 20000 in
#check originalSelected
set_option pp.maxSteps 20000 in
#check originalSelected_normal
set_option pp.maxSteps 20000 in
#check originalSelected_same_return
end Feit.B3ConnectedOriginalResidualUpperR50
