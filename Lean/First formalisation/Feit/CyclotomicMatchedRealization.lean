import Feit.ComponentSourceCondition
import Feit.CyclotomicMatchedCharacterTransport
import Feit.CyclotomicMatchedRestrictionImage

/-!
# Identifying a constructed matched pair with the prescribed source data

The original coefficient representations are retained. Actual normal-group
transport, equality of the ordinary trace and the exact transported action
image produce the witnessed source-data interface.
-/

noncomputable section
namespace Feit.CyclotomicMatchedPairData

universe u
variable {Ω T : Type u} [Group Ω] [Finite Ω] [Group T]
  {N H : Subgroup Ω} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N} {A : Subgroup (MulAut N)}
  (P : CyclotomicMatchedPairData N H θ A)

/-- An actual normal trace and action-image identification yield precisely
the prescribed matched-pair realization, without changing any matrices. -/
def realizationOfUpperTrace (ψ : OrdinaryIrreducibleCharacter T)
    (C : Subgroup (MulAut T)) (e : N ≃* T)
    (htrace : ∀ x : N, (P.upper.character (x : Ω) : ℂ) = ψ.character (e x))
    (haction : A.map (MulAut.congr e).toMonoidHom = C) :
    CyclotomicMatchedPairRealization T ψ C where
  ambient := Ω
  normal := N
  lower := H
  normalEquiv := e
  actionGroup := A
  pair := P.withPrescribedNormal ψ e htrace
  action_image := haction

@[simp] theorem realizationOfUpperTrace_upper (ψ : OrdinaryIrreducibleCharacter T)
    (C : Subgroup (MulAut T)) (e : N ≃* T)
    (htrace : ∀ x : N, (P.upper.character (x : Ω) : ℂ) = ψ.character (e x))
    (haction : A.map (MulAut.congr e).toMonoidHom = C) :
    (P.realizationOfUpperTrace ψ C e htrace haction).pair.upper = P.upper := rfl

@[simp] theorem realizationOfUpperTrace_lower (ψ : OrdinaryIrreducibleCharacter T)
    (C : Subgroup (MulAut T)) (e : N ≃* T)
    (htrace : ∀ x : N, (P.upper.character (x : Ω) : ℂ) = ψ.character (e x))
    (haction : A.map (MulAut.congr e).toMonoidHom = C) :
    (P.realizationOfUpperTrace ψ C e htrace haction).pair.lower = P.lower := rfl

@[simp] theorem realizationOfUpperTrace_alpha_field (ψ : OrdinaryIrreducibleCharacter T)
    (C : Subgroup (MulAut T)) (e : N ≃* T)
    (htrace : ∀ x : N, (P.upper.character (x : Ω) : ℂ) = ψ.character (e x))
    (haction : A.map (MulAut.congr e).toMonoidHom = C) :
    (P.realizationOfUpperTrace ψ C e htrace haction).pair.alpha.field = P.alpha.field := rfl

/-- The restricted pair realizes the original prescribed character over
the exact image of the restricted original action. -/
def restrictionRealization (E : Subgroup Ω) (hNE : N ≤ E) :
    CyclotomicMatchedPairRealization N θ ((P.action.comp E.subtype).range.map A.subtype) where
  ambient := E
  normal := N.subgroupOf E
  lower := H.subgroupOf E
  normalEquiv := Subgroup.subgroupOfEquivOfLe hNE
  actionGroup := conjugationImage (N.subgroupOf E)
  pair := P.restrict E hNE
  action_image := P.restriction_action_image E hNE

/-- Full preimage restriction realizes the specified subgroup of the
original action group, as an actual subgroup of `Aut(N)`. -/
def preimageRealization (B : Subgroup A)
    (hinner : ∀ x : N, P.action (x : Ω) ∈ B) :
    CyclotomicMatchedPairRealization N θ (B.map A.subtype) where
  ambient := B.comap P.action
  normal := N.subgroupOf (B.comap P.action)
  lower := H.subgroupOf (B.comap P.action)
  normalEquiv := Subgroup.subgroupOfEquivOfLe (P.normal_le_action_preimage B hinner)
  actionGroup := conjugationImage (N.subgroupOf (B.comap P.action))
  pair := P.restrict (B.comap P.action) (P.normal_le_action_preimage B hinner)
  action_image := P.restriction_preimage_action_image B hinner

end Feit.CyclotomicMatchedPairData
