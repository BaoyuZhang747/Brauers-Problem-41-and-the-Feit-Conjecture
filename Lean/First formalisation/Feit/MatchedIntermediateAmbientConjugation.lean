import Feit.MatchedIntermediateCharacters
import Feit.MatchedAmbientConjugation

/-!
# Domain returns for every intermediate subgroup of the fixed matched pair

An automorphism of the original group that fixes the normal group pointwise
and preserves J restricts to J and J ∩ U. Both matrix returns use the original
common lift, with its single cochain composed with J/N → V/N. In particular,
neither a lift nor the lower tensor character is reselected at J.
-/

noncomputable section
namespace Feit.MatchedIntermediateAmbientConjugation

open Feit.ProjectiveCochains Feit.MatchedTensorCompositum Feit.MixedTensorFixedness

section Restriction

variable {V : Type*} [Group V] (J : Subgroup V) (a : MulAut V)
  (hJ : ∀ v : V, a v ∈ J ↔ v ∈ J)

/-- The literal restriction of a subgroup-preserving automorphism. -/
def restrictAutomorphism : MulAut J where
  toFun j := ⟨a (j : V), (hJ _).mpr j.property⟩
  invFun j := ⟨a.symm (j : V), (hJ _).mp (by simp [j.property])⟩
  left_inv j := by ext; exact a.symm_apply_apply (j : V)
  right_inv j := by ext; exact a.apply_symm_apply (j : V)
  map_mul' j k := by ext; exact a.map_mul (j : V) (k : V)

@[simp] theorem restrictAutomorphism_coe (j : J) :
    (restrictAutomorphism J a hJ j : V) = a (j : V) := rfl

end Restriction

universe u
variable {Ω V : Type u} [Group Ω] [Finite Ω] [Group V] [Finite V]
  {N H : Subgroup Ω} [N.Normal] {theta : OrdinaryIrreducibleCharacter N}
  {A : Subgroup (MulAut N)} {N' : Subgroup V} [N'.Normal]
  (P : CyclotomicMatchedPairData N H theta A) (e : N' ≃* N) (c : V →* A)
  (hc : MatchedPullbackData.ConjugationCompatible e c) (J : Subgroup V)
  (a : MulAut V) (ha : ∀ n : N', a (n : V) = (n : V))
  (hJ : ∀ v : V, a v ∈ J ↔ v ∈ J)

local notation "D" => MatchedPullbackData.data P e c hc
local notation "U" => MatchedPullbackData.lowerSubgroup P c
local notation "R" => MatchedPullbackData.upperScalarRepresentation P e c hc
local notation "S" => MatchedPullbackData.lowerScalarRepresentation P e c hc

include P e hc ha hJ in
omit [Finite V] in
theorem lower_intersection_preserved (v : V) :
    a v ∈ (J ⊓ U : Subgroup V) ↔ v ∈ (J ⊓ U : Subgroup V) := by
  change (a v ∈ J ∧ c (a v) ∈ H.map P.action) ↔
    (v ∈ J ∧ c v ∈ H.map P.action)
  rw [hJ, MatchedAmbientConjugation.actionImage_eq P e c hc a ha]

/-- Restriction to the exact lower intersection J ∩ U. -/
def lowerAutomorphism : MulAut (J ⊓ U : Subgroup V) :=
  restrictAutomorphism (J ⊓ U) a
    (lower_intersection_preserved P e c hc J a ha hJ)

omit [Finite V] in
@[simp] theorem lowerAutomorphism_coe (j : (J ⊓ U : Subgroup V)) :
    (lowerAutomorphism P e c hc J a ha hJ j : V) = a (j : V) := rfl

/-- The actual induced action on J/N, rather than a separately supplied action. -/
def quotientAction : J ⧸ N'.subgroupOf J →* J ⧸ N'.subgroupOf J :=
  QuotientGroup.map (N'.subgroupOf J) (N'.subgroupOf J)
    (restrictAutomorphism J a hJ).toMonoidHom (by
      intro j hj
      change a (j : V) ∈ N'
      rw [ha ⟨(j : V), hj⟩]
      exact hj)

omit [Finite V] in
@[simp] theorem quotientAction_mk (j : J) :
    quotientAction J a ha hJ (QuotientGroup.mk' (N'.subgroupOf J) j) =
      QuotientGroup.mk' (N'.subgroupOf J) (restrictAutomorphism J a hJ j) := rfl

local instance upperNonempty : Nonempty (Fin P.upperDimension) :=
  MatchedTensorNormal.upper_dimension_nonempty P

/-- The original common-lift cochain, restricted along the genuine quotient
inclusion. This definition performs no new common-lift construction. -/
def cochain : J ⧸ N'.subgroupOf J → cyclotomicClosureˣ :=
  AssociatedIntermediate.cochain J (CommonLiftConjugation.cochain D R a
    (CommonLift.action_eq_of_fixes_normal D a ha))

omit [Finite V] in
theorem cochain_one : cochain P e c hc J a ha 1 = 1 :=
  AssociatedIntermediate.cochain_one J _
    (CommonLiftConjugation.cochain_one D R a
      (CommonLift.action_eq_of_fixes_normal D a ha))

omit [Finite V] in
@[simp] theorem cochain_mk (j : J) :
    cochain P e c hc J a ha (QuotientGroup.mk' (N'.subgroupOf J) j) =
      CommonLiftConjugation.cochain D R a
        (CommonLift.action_eq_of_fixes_normal D a ha)
        (QuotientGroup.mk' N' (j : V)) := rfl

omit [Finite V] in
theorem upper_return (j : J) :
    (AssociatedIntermediate.upper D R J (restrictAutomorphism J a hJ j) :
        Matrix (Fin P.upperDimension) (Fin P.upperDimension) cyclotomicClosure) =
      (cochain P e c hc J a ha (QuotientGroup.mk' (N'.subgroupOf J) j) :
        cyclotomicClosure) • (AssociatedIntermediate.upper D R J j :
          Matrix (Fin P.upperDimension) (Fin P.upperDimension) cyclotomicClosure) :=
  CommonLiftConjugation.projective_conjugation D R a
    (CommonLift.action_eq_of_fixes_normal D a ha) ha (j : V)

omit [Finite V] in
theorem lower_return (j : (J ⊓ U : Subgroup V)) :
    (AssociatedIntermediate.lower D R S J (lowerAutomorphism P e c hc J a ha hJ j) :
        Matrix (Fin P.lowerDimension) (Fin P.lowerDimension) cyclotomicClosure) =
      (cochain P e c hc J a ha (AssociatedIntermediate.lowerQuotient (N := N') J j) :
        cyclotomicClosure) • (AssociatedIntermediate.lower D R S J j :
          Matrix (Fin P.lowerDimension) (Fin P.lowerDimension) cyclotomicClosure) :=
  CommonLiftConjugation.lower_projective_conjugation D R S a
    (CommonLift.action_eq_of_fixes_normal D a ha) ha
    (MatchedAmbientConjugation.lowerAutomorphism P e c hc a ha) (fun _ => rfl)
    ⟨(j : V), j.property.2⟩

variable (hNJ : N' ≤ J) {κ : Type*} [Fintype κ] [DecidableEq κ]
  (B : J ⧸ N'.subgroupOf J → (Matrix κ κ cyclotomicClosure)ˣ)
  (hB : HasMatrixFactor (fun q r => (MatchedIntermediateCharacters.factor P e c hc J q r)⁻¹)
    (fun q => (B q : Matrix κ κ cyclotomicClosure)))
  (hirr : MatchedIntermediateCharacters.ParameterIrreducible J B)

/-- The exact MIC systems have a common domain return. The matrices, factor,
parameter B and lower character are the already fixed intermediate objects. -/
def domainReturn :
    PairedDomainReturn (MatchedIntermediateCharacters.upperSystem P e c hc J hNJ B hB hirr)
      (MatchedIntermediateCharacters.lowerSystem P e c hc J hNJ B hB hirr) where
  quotientAction := quotientAction J a ha hJ
  cochain := cochain P e c hc J a ha
  cochain_one := cochain_one P e c hc J a ha
  upperDomain := restrictAutomorphism J a hJ
  lowerDomain := lowerAutomorphism P e c hc J a ha hJ
  upper_quotient _ := rfl
  lower_quotient _ := rfl
  upper_normal n := by apply Subtype.ext; exact ha n
  lower_normal n := by apply Subtype.ext; exact ha ⟨(n : V), n.property.1⟩
  upper_return := upper_return P e c hc J a ha hJ
  lower_return := lower_return P e c hc J a ha hJ

@[simp] theorem domainReturn_upperDomain (j : J) :
    ((domainReturn P e c hc J a ha hJ hNJ B hB hirr).upperDomain j : V) =
      a (j : V) := rfl

@[simp] theorem domainReturn_lowerDomain (j : (J ⊓ U : Subgroup V)) :
    ((domainReturn P e c hc J a ha hJ hNJ B hB hirr).lowerDomain j : V) =
      a (j : V) := rfl

theorem domainReturn_cochain (q : J ⧸ N'.subgroupOf J) :
    (domainReturn P e c hc J a ha hJ hNJ B hB hirr).cochain q =
      CommonLiftConjugation.cochain D R a (CommonLift.action_eq_of_fixes_normal D a ha)
        (CliffordHom.quotientInclusionAt N' J q) := rfl

end Feit.MatchedIntermediateAmbientConjugation
