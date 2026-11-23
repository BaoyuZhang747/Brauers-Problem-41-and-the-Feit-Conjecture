import Feit.MatchedIntermediateCompositum
import Feit.MatchedInducingCharacters

/-!
# Prescribed inducing packets for the fixed pair at every intermediate group

The matrices are the literal MIC restrictions of the original common lift.
Both acting groups are explicitly identified with their subgroups in the
product ambient groups. Actual coefficient matrices supply both prescribed
cyclotomic realizations, and the original paired coefficient returns remain
literal after these identifications.
-/

noncomputable section

namespace Feit.MatchedTensorCompositum.QuotientTensorSystem

open Feit.ProjectiveCochains Feit.ProjectiveTensor

variable {Q G N ι κ : Type*} [Group Q] [Group G] [Finite G] [Monoid N]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {f : Q → Q → cyclotomicClosureˣ} {B : Q → (Matrix κ κ cyclotomicClosure)ˣ}
  {hB : HasMatrixFactor (fun q r => (f q r)⁻¹)
    (fun q => (B q : Matrix κ κ cyclotomicClosure))}

/-- A tensor packet contains actual coefficient matrices, so its prescribed
ordinary trace has a cyclotomic realization without another splitting input. -/
def cyclotomicRealisation
    (S : QuotientTensorSystem closureInclusion f B hB G N ι)
    (χ : OrdinaryIrreducibleCharacter G)
    (hχ : ∀ g, χ.character g = (S.tensorTrace g : ℂ)) :
    CyclotomicCharacterRealisation χ := by
  let R := tensorRepresentationOfUnits
    (fun g h => f (S.quotient g) (S.quotient h)) S.projective
    (fun g => B (S.quotient g)) S.factor
    (matrixFactor_comap S.quotient (fun q r => (f q r)⁻¹)
      (fun q => (B q : Matrix κ κ cyclotomicClosure)) hB)
  apply CyclotomicCharacterRealisation.ofTrace χ R
  intro g
  rw [hχ, tensorRepresentationOfUnits_character]
  rfl

end Feit.MatchedTensorCompositum.QuotientTensorSystem

namespace Feit.MatchedTensorCompositum.PairedReturn

open Feit.ProjectiveCochains

variable {K Q G G' H H' N M ι ν κ : Type*} [Field K] [Group Q]
  [Group G] [Finite G] [Group G'] [Finite G'] [Group H] [Finite H] [Group H'] [Finite H']
  [Monoid N] [Monoid M] [Fintype ι] [DecidableEq ι]
  [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
  {τ : K →+* ℂ} {f : Q → Q → Kˣ} {B : Q → (Matrix κ κ K)ˣ}
  {hB : HasMatrixFactor (fun q r => (f q r)⁻¹) (fun q => (B q : Matrix κ κ K))}
  {S : QuotientTensorSystem τ f B hB G N ι} {T : QuotientTensorSystem τ f B hB H M ν}
  {σ : K ≃+* K}

/-- Transport both acting groups while retaining the one coefficient cochain. -/
def pullbackBoth (R : PairedReturn S T σ) (eG : G' ≃* G) (eH : H' ≃* H) :
    PairedReturn (S.pullbackEquiv eG) (T.pullbackEquiv eH) σ where
  cochain := R.cochain
  cochain_one := R.cochain_one
  upperConjugator := R.upperConjugator
  lowerConjugator := R.lowerConjugator
  upper_return g := R.upper_return (eG g)
  lower_return h := R.lower_return (eH h)

end Feit.MatchedTensorCompositum.PairedReturn

namespace Feit.MatchedIntermediateInducingCharacters

open Feit.ProjectiveCochains Feit.MatchedTensorCompositum Feit.MatchedTensorFixedness
open Feit.NormalBaseConjugation

variable {G Ω : Type} [Group G] [Finite G] [Group Ω] [Finite Ω]
  (V Z : Subgroup G)
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : MatchedPullbackData.ConjugationCompatible e c) (J : Subgroup V) (hNJ : N' ≤ J)

local notation "U" => MatchedPullbackData.lowerSubgroup P c
local notation "UJ" => (J ⊓ U : Subgroup V)
local notation "Jₐ" => Subgroup.map V.subtype J
local notation "UJₐ" => Subgroup.map V.subtype (J ⊓ MatchedPullbackData.lowerSubgroup P c)
local notation "AJ" => (Jₐ ⊔ Z : Subgroup G)
local notation "DJ" => (UJₐ ⊔ Z : Subgroup G)
local notation "Jᴬ" => Subgroup.subgroupOf Jₐ AJ
local notation "UJᴰ" => Subgroup.subgroupOf UJₐ DJ

def upperProductCharacter (χ : OrdinaryIrreducibleCharacter J) :
    OrdinaryIrreducibleCharacter Jᴬ := χ.pullbackOfEquiv (subgroupInProductEquiv V J Z)

def lowerProductCharacter (ψ : OrdinaryIrreducibleCharacter UJ) :
    OrdinaryIrreducibleCharacter UJᴰ := ψ.pullbackOfEquiv (subgroupInProductEquiv V UJ Z)

variable {κ : Type} [Fintype κ] [DecidableEq κ]
  (B : J ⧸ N'.subgroupOf J → (Matrix κ κ cyclotomicClosure)ˣ)
  (hB : HasMatrixFactor (fun q r => (MatchedIntermediateCharacters.factor P e c hc J q r)⁻¹)
    (fun q => (B q : Matrix κ κ cyclotomicClosure)))
  (hirr : MatchedIntermediateCharacters.ParameterIrreducible J B)

def upperSystem : QuotientTensorSystem closureInclusion
    (MatchedIntermediateCharacters.factor P e c hc J) B hB Jᴬ N' (Fin P.upperDimension) :=
  (MatchedIntermediateCharacters.upperSystem P e c hc J hNJ B hB hirr).pullbackEquiv
    (subgroupInProductEquiv V J Z)

def lowerSystem : QuotientTensorSystem closureInclusion
    (MatchedIntermediateCharacters.factor P e c hc J) B hB UJᴰ
      (N' ⊓ U : Subgroup V) (Fin P.lowerDimension) :=
  (MatchedIntermediateCharacters.lowerSystem P e c hc J hNJ B hB hirr).pullbackEquiv
    (subgroupInProductEquiv V UJ Z)

variable (χ : OrdinaryIrreducibleCharacter J)
  (ψ : OrdinaryIrreducibleCharacter (J ⊓ MatchedPullbackData.lowerSubgroup P c : Subgroup V))
  (hχ : χ.character = (MatchedIntermediateCharacters.upperRepresentation P e c hc J B hB).character)
  (hψ : ψ.character = (MatchedIntermediateCharacters.lowerRepresentation P e c hc J B hB).character)

include hχ in
theorem upper_affords (j : Jᴬ) :
    (upperProductCharacter V Z J χ).character j =
      ((upperSystem V Z P e c hc J hNJ B hB hirr).tensorTrace j : ℂ) :=
  (congrFun hχ (subgroupInProductEquiv V J Z j)).trans
    (mappedTensorRepresentation_character _ _ _ _ _ _ _)

include hψ in
theorem lower_affords (j : UJᴰ) :
    (lowerProductCharacter V Z P c J ψ).character j =
      ((lowerSystem V Z P e c hc J hNJ B hB hirr).tensorTrace j : ℂ) :=
  (congrFun hψ (subgroupInProductEquiv V UJ Z j)).trans
    (mappedTensorRepresentation_character _ _ _ _ _ _ _)

def inducingCharacters : NormalBaseCompositum.InducingCharacters
    (upperSystem V Z P e c hc J hNJ B hB hirr)
    (lowerSystem V Z P e c hc J hNJ B hB hirr) where
  upper := upperProductCharacter V Z J χ
  lower := lowerProductCharacter V Z P c J ψ
  normal := MatchedTensorSystems.lowerCharacter P e c hc
  upper_realisation := (upperSystem V Z P e c hc J hNJ B hB hirr).cyclotomicRealisation _
    (upper_affords V Z P e c hc J hNJ B hB hirr χ hχ)
  lower_realisation := (lowerSystem V Z P e c hc J hNJ B hB hirr).cyclotomicRealisation _
    (lower_affords V Z P e c hc J hNJ B hB hirr ψ hψ)
  upper_affords := upper_affords V Z P e c hc J hNJ B hB hirr χ hχ
  lower_affords := lower_affords V Z P e c hc J hNJ B hB hirr ψ hψ
  normal_affords m := congrFun (MatchedTensorNormal.lowerNormalForLift_character P
    (MatchedPullbackData.data P e c hc) _) m

theorem normal_field :
    (inducingCharacters V Z P e c hc J hNJ B hB hirr χ ψ hχ hψ).normal.field = P.alpha.field :=
  MatchedTensorSystems.lowerCharacter_field P e c hc

def coefficientReturn (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure P.alpha.field σ) :
    PairedReturn (upperSystem V Z P e c hc J hNJ B hB hirr)
      (lowerSystem V Z P e c hc J hNJ B hB hirr) σ.toRingEquiv :=
  (MatchedIntermediateCharacters.pairedReturn P e c hc J hNJ B hB hirr σ hσ).pullbackBoth
    (subgroupInProductEquiv V J Z) (subgroupInProductEquiv V UJ Z)

end Feit.MatchedIntermediateInducingCharacters
