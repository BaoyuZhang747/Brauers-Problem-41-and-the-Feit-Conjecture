import Feit.B3ConnectedOriginalResidualReturnR50
import Feit.InducedRepresentation
import Feit.FiniteIndexInductionEquiv

/-! The retained n=2 upper restricts to the SAME original SO5 unipotent tau.
Its chosen realization therefore affords the literal epsilon5-twisted Levi
character, independently of the choice of upper. The actual finite induction
formula transfers the compatible Jordan/HC coefficient to the exact model
consumed by residual selection. No model-dependent HC outcome is raw input. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3ConnectedOriginalResidualHCBindingR50
open Representation CyclicAutomorphismAmbient
open ParabolicLeviProjectionR13 (projection inflate)
open B3ConnectedOriginalResidualReturnR50 (originalLambda)

variable {G H : Type} [Group G] [Fintype G] [Group H]
  (P L U : Subgroup G) (hLP : L≤P) (hUP : U≤P)
  (hdis : L⊓U=⊥) (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p:G)=l*u)
  [(U.subgroupOf P).Normal]
  (pi : L →* H) (psi : MulAut H) (Z : Irr (Ambient psi))
  (tau : Irr H) (hZn : ∀ h, Z (SemidirectProduct.inl h)=tau h)
  (epsilon : L →* ℂˣ)

include hZn in
theorem original_lambda_character (l : L) :
    (originalLambda L pi psi Z epsilon).character l=(epsilon l:ℂ)*tau (pi l) := by
  change LinearMap.trace ℂ (Fin Z.realization.dimension → ℂ)
    ((epsilon l:ℂ) • Z.realization.representation (SemidirectProduct.inl (pi l)))=_
  rw [map_smul]
  change (epsilon l:ℂ)*Z.realization.character (SemidirectProduct.inl (pi l))=_
  rw [Irr.realization_character,hZn]

include hZn in
theorem original_induced_character :
    (Representation.ind P.subtype (inflate P L U hLP hUP hdis hfactor
      (originalLambda L pi psi Z epsilon))).character=
    inducedCharacterFunction P (fun p =>
      (epsilon (projection P L U hLP hUP hdis hfactor p):ℂ)*
        tau (pi (projection P L U hLP hUP hdis hfactor p))) := by
  let rho := inflate P L U hLP hUP hdis hfactor (originalLambda L pi psi Z epsilon)
  have ht : rho.character=(fun p =>
      (epsilon (projection P L U hLP hUP hdis hfactor p):ℂ)*
        tau (pi (projection P L U hLP hUP hdis hfactor p))) := by
    funext p
    exact original_lambda_character L pi psi Z tau hZn epsilon _
  calc
    (Representation.ind P.subtype rho).character=
        (Representation.coind P.subtype rho).character :=
      Representation.char_iso (FiniteIndexInductionEquiv.equiv P rho)
    _ = inducedCharacterFunction P rho.character :=
      coind_character_eq_inducedCharacterFunction P rho
    _ = _ := congrArg (inducedCharacterFunction P) ht

include hZn in
theorem original_HC_multiplicity (chi : Irr G)
    (hHC : characterInnerProduct (chi:G→ℂ)
      (inducedCharacterFunction P (fun p =>
        (epsilon (projection P L U hLP hUP hdis hfactor p):ℂ)*
          tau (pi (projection P L U hLP hUP hdis hfactor p))))=1) :
    characterInnerProduct (chi:G→ℂ)
      (Representation.ind P.subtype (inflate P L U hLP hUP hdis hfactor
        (originalLambda L pi psi Z epsilon))).character=1 := by
  rw [original_induced_character P L U hLP hUP hdis hfactor pi psi Z tau hZn epsilon]
  exact hHC

set_option pp.maxSteps 20000 in
#check original_lambda_character
set_option pp.maxSteps 20000 in
#check original_induced_character
set_option pp.maxSteps 20000 in
#check original_HC_multiplicity
end Feit.B3ConnectedOriginalResidualHCBindingR50
