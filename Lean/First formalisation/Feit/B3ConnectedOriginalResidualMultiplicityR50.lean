import Feit.B3ConnectedOriginalCuspidalResponseR50
import Feit.CyclicAutomorphismCharacters
import Feit.VirtualFiberProductTransport

/-! The original Harish-Chandra multiplicity is the literal multiplicity
used by the cyclic ambient selection. This uses only the actual inl
restriction, finite-index induction/coinduction, and finite pairing transport.
The compatible Jordan/HC source supplies its original value, not an ambient
selection outcome or an additional multiplicity assumption. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalResidualMultiplicityR50
open Representation CyclicAutomorphismAmbient
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)
open ParabolicLeviProjectionR13 (inflate)

variable {G V : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (phi : MulAut G) (P L U : Subgroup G) (hLP : L≤P) (hUP : U≤P)
  (hdis : L⊓U=⊥) (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G)=l*u)
  [(U.subgroupOf P).Normal]
  (hP : P.map phi.toMonoidHom=P) (hL : L.map phi.toMonoidHom=L)
  (hU : U.map phi.toMonoidHom=U)
  (rho : Representation ℂ L V) (Xi : Representation ℂ (carrier phi L 1) V)
  (hext : ∀ l : L, Xi (lowerHom phi L 1 l)=rho l)

local notation "E" => CyclicLeviFieldInductionR28.extension
  phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext
local notation "rhoP" => inflate P L U hLP hUP hdis hfactor rho

theorem original_normal_multiplicity (chi : Irr G) :
    characterInnerProduct (normalCharacter phi chi : normal phi → ℂ)
      ((E).character ∘ (normal phi).subtype) =
    characterInnerProduct (chi : G → ℂ) (Representation.ind P.subtype (rhoP)).character := by
  have hnormal : (fun g : G => (normalCharacter phi chi) (normalEquiv phi g))=
      (chi : G → ℂ) := by
    funext g
    rw [normalCharacter_apply,MulEquiv.symm_apply_apply]
  have htrace : (fun g : G => (E).character ((normalEquiv phi g) : Ambient phi))=
      (Representation.coind P.subtype (rhoP)).character := by
    funext g
    rw [normalEquiv_val]
    exact congrArg (LinearMap.trace ℂ (Representation.coindV P.subtype (rhoP)))
      (CyclicLeviFieldInductionR28.extension_inl
        phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext g)
  have hp := VirtualFiberProduct.pairing_comp_equiv (normalEquiv phi)
    (normalCharacter phi chi : normal phi → ℂ) ((E).character ∘ (normal phi).subtype)
  change characterInnerProduct (fun g => normalCharacter phi chi (normalEquiv phi g))
    (fun g => (E).character ((normalEquiv phi g) : Ambient phi)) = _ at hp
  rw [hnormal,htrace] at hp
  rw [← hp]
  exact congrArg (characterInnerProduct (chi : G → ℂ))
    (Representation.char_iso (FiniteIndexInductionEquiv.equiv P (rhoP))).symm

include hext in
theorem original_normal_multiplicity_one (chi : Irr G)
    (hHC : characterInnerProduct (chi : G → ℂ)
      (Representation.ind P.subtype (rhoP)).character=1) :
    characterInnerProduct (normalCharacter phi chi : normal phi → ℂ)
      ((E).character ∘ (normal phi).subtype)=1 :=
  (original_normal_multiplicity phi P L U hLP hUP hdis hfactor hP hL hU rho Xi hext chi).trans hHC

set_option pp.maxSteps 20000 in
#check original_normal_multiplicity
set_option pp.maxSteps 20000 in
#check original_normal_multiplicity_one
end Feit.B3ConnectedOriginalResidualMultiplicityR50
