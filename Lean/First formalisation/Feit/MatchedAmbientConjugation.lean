import Feit.MatchedTensorSystems
import Feit.NormalBaseCompositum

/-!
# Ambient centralizers and the actual common-lift domain returns

Conjugation by an ambient element centralizing the normal group fixes that
normal group pointwise. Its action on the matched action image is therefore
unchanged. The lower action preimage is preserved, and the common-lift
construction supplies both matrix returns with one literal quotient cochain.
-/

noncomputable section

namespace Feit.CommonLift

variable {V Ω : Type*} [Group V] [Group Ω]
  {N U : Subgroup V} [N.Normal] {H : Subgroup Ω}

/-- Pointwise fixedness of the normal group already implies preservation of
the actual conjugation action; this is not an additional action hypothesis. -/
theorem action_eq_of_fixes_normal (D : Data N U H) (a : MulAut V)
    (ha : ∀ n : N, a (n : V) = (n : V)) (v : V) :
    D.actionV (a v) = D.actionV v := by
  ext n
  rw [D.conjugationV]
  calc
    a v * (n : V) * (a v)⁻¹ = a (v * (n : V) * v⁻¹) := by
      simp only [map_mul, map_inv, ha]
    _ = a (D.actionV v n : V) := congrArg a (D.conjugationV v n).symm
    _ = (D.actionV v n : V) := ha (D.actionV v n)

end Feit.CommonLift

namespace Feit.MatchedAmbientConjugation

open Feit.NormalInductionCriterion Feit.MatchedTensorSystems
open Feit.MatchedTensorCompositum Feit.MixedTensorFixedness Feit.ProjectiveCochains

section Ambient

variable {A : Type*} [Group A] (V : Subgroup A) [V.Normal] (N : Subgroup V)

/-- Ambient conjugation by a centralizer element fixes the embedded normal
subgroup, with the source convention `z⁻¹ v z`. -/
theorem normalConjugation_fixes (z : A)
    (hz : z ∈ Subgroup.centralizer (N.map V.subtype : Set A)) (n : N) :
    normalConjugation V z (n : V) = (n : V) := by
  apply Subtype.ext
  have hn : ((n : V) : A) ∈ N.map V.subtype := ⟨(n : V), n.property, rfl⟩
  have hcomm := Subgroup.mem_centralizer_iff.mp hz _ hn
  change z⁻¹ * ((n : V) : A) * z = ((n : V) : A)
  calc
    z⁻¹ * ((n : V) : A) * z = z⁻¹ * (((n : V) : A) * z) := mul_assoc _ _ _
    _ = z⁻¹ * (z * ((n : V) : A)) := congrArg (z⁻¹ * ·) hcomm
    _ = ((n : V) : A) := by simp

end Ambient

section Pullback

universe u
variable {Ω V : Type u} [Group Ω] [Finite Ω] [Group V] [Finite V]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : MatchedPullbackData.ConjugationCompatible e c)

local notation "D" => MatchedPullbackData.data P e c hc
local notation "U" => MatchedPullbackData.lowerSubgroup P c

include P e hc in
omit [Finite V] in
theorem actionImage_eq (a : MulAut V) (ha : ∀ n : N', a (n : V) = (n : V))
    (v : V) : c (a v) = c v := by
  apply MatchedPullbackData.transportAction_injective e
  exact CommonLift.action_eq_of_fixes_normal D a ha v

/-- Restrict the actual automorphism to the lower action preimage. -/
def lowerAutomorphism (a : MulAut V) (ha : ∀ n : N', a (n : V) = (n : V)) :
    MulAut U where
  toFun u := ⟨a (u : V), by
    change c (a (u : V)) ∈ H.map P.action
    rw [actionImage_eq P e c hc a ha]
    exact u.property⟩
  invFun u := ⟨a.symm (u : V), by
    change c (a.symm (u : V)) ∈ H.map P.action
    have heq := actionImage_eq P e c hc a ha (a.symm (u : V))
    rw [a.apply_symm_apply] at heq
    rw [← heq]
    exact u.property⟩
  left_inv u := by ext; exact a.symm_apply_apply (u : V)
  right_inv u := by ext; exact a.apply_symm_apply (u : V)
  map_mul' u v := by ext; exact a.map_mul (u : V) (v : V)

omit [Finite V] in
@[simp] theorem lowerAutomorphism_coe (a : MulAut V)
    (ha : ∀ n : N', a (n : V) = (n : V)) (u : U) :
    (lowerAutomorphism P e c hc a ha u : V) = a (u : V) := rfl

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  (B : V ⧸ N' → (Matrix κ κ cyclotomicClosure)ˣ)
  (hB : HasMatrixFactor (fun q r => (factor P e c hc q r)⁻¹)
    (fun q => (B q : Matrix κ κ cyclotomicClosure)))

/-- Domain returns for the literal matched tensor systems. Only pointwise
normal fixedness is needed: action compatibility and lower preservation
are conclusions proved above. -/
def domainReturn
    (hupper : Representation.IsIrreducible (upperRepresentation P e c hc B hB))
    (hlower : Representation.IsIrreducible (lowerRepresentation P e c hc B hB))
    (a : MulAut V) (ha : ∀ n : N', a (n : V) = (n : V)) :
    PairedDomainReturn (upperSystem P e c hc B hB hupper)
      (lowerSystem P e c hc B hB hlower) := by
  letI := MatchedTensorNormal.upper_dimension_nonempty P
  exact pairedDomainReturnOfCommonLift D
    (MatchedPullbackData.upperScalarRepresentation P e c hc)
    (MatchedPullbackData.lowerScalarRepresentation P e c hc)
    closureInclusion (factor P e c hc) B hB
    (upperSystem P e c hc B hB hupper) (lowerSystem P e c hc B hB hlower)
    rfl rfl rfl rfl (fun n => n.property) (fun n => n.property.1)
    a (CommonLift.action_eq_of_fixes_normal D a ha) ha
    (lowerAutomorphism P e c hc a ha) (fun _ => rfl)

@[simp] theorem domainReturn_upperDomain
    (hupper : Representation.IsIrreducible (upperRepresentation P e c hc B hB))
    (hlower : Representation.IsIrreducible (lowerRepresentation P e c hc B hB))
    (a : MulAut V) (ha : ∀ n : N', a (n : V) = (n : V)) :
    (domainReturn P e c hc B hB hupper hlower a ha).upperDomain = a := rfl

@[simp] theorem domainReturn_lowerDomain
    (hupper : Representation.IsIrreducible (upperRepresentation P e c hc B hB))
    (hlower : Representation.IsIrreducible (lowerRepresentation P e c hc B hB))
    (a : MulAut V) (ha : ∀ n : N', a (n : V) = (n : V)) :
    (domainReturn P e c hc B hB hupper hlower a ha).lowerDomain =
      lowerAutomorphism P e c hc a ha := rfl

end Pullback

end Feit.MatchedAmbientConjugation
