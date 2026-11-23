import Feit.ComponentKernelIdentification
import Feit.CyclotomicMatchedQuotient
import Feit.ComponentRealizationAssembly

/-!
# Matched-pair construction for the original component group

The constructed source pair is tensored, divided by the actual normalized
covering kernel, and restricted to the full inverse image of the original
automorphism group. The normal subgroup, its prescribed character, and its
action image are identified with the original data by proved maps.
-/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Feit.ComponentMatchedAssembly.Preparation

open PermutationWreathProduct

variable {S T N : Type} [Group S] [Finite S] [IsSimpleGroup S]
  [Group T] [Finite T] [Group N] {n : ℕ}
  {C : UniversalPerfectCentralCover T S} {hna : ∃ x y : S, x * y ≠ y * x}
  {φ : N →* (Fin n → S)} {hc : φ.ker ≤ Subgroup.center N}
  {A : Subgroup (MulAut N)} {θ : OrdinaryIrreducibleCharacter N} {i₀ : Fin n}
  (D : Preparation C hna φ hc A θ i₀)
  (hθ : ∀ a : A, ∀ x, θ.character ((a : MulAut N) x) = θ.character x)
  (hfaithful : Function.Injective θ.centralCharacter)

local instance componentSourceNormalPerfect : Group.IsPerfect D.sourcePair.normal := by
  let : Group.IsPerfect T := C.perfect
  exact Group.IsPerfect.ofSurjective (f := D.sourcePair.normalEquiv.symm.toMonoidHom)
    D.sourcePair.normalEquiv.symm.surjective

local instance componentNormalBasePerfect : Group.IsPerfect D.normalBase :=
  wreathBaseSubgroup_isPerfect (MonoidHom.id (Equiv.Perm (Fin n))) D.sourcePair.normal

/-- The full actual tensor-wreath pair, before dividing by the cover kernel. -/
def prequotientPair :=
  CyclotomicWreathMatchedPair.matchedPair D.sourcePair.pair n
    (Nat.lt_of_le_of_lt (Nat.zero_le i₀.val) i₀.isLt)

section Quotient

variable [D.embeddedKernel.Normal]

local instance componentQuotientNormal :
    (D.normalBase.map (QuotientGroup.mk' D.embeddedKernel)).Normal :=
  D.normalBase_normal.map _ (QuotientGroup.mk'_surjective D.embeddedKernel)

/-- Every quotient premise is discharged by the constructed embedded kernel. -/
def quotientPair :=
  CyclotomicMatchedQuotient.matchedPair D.prequotientPair D.embeddedKernel
    D.embeddedKernel_le_base (D.embeddedKernel_le_lower hθ hfaithful)
    (D.embeddedKernel_le_centralizer hθ hfaithful)
    (D.embeddedKernel_le_upper_kernel hθ hfaithful)
    (D.embeddedKernel_le_lower_kernel hθ hfaithful)

include hθ hfaithful in
/-- The descended normal trace is the prescribed original character under
the actual normal-image isomorphism. -/
theorem quotient_upper_trace
    (x : D.normalBase.map (QuotientGroup.mk' D.embeddedKernel)) :
    ((D.quotientPair hθ hfaithful).upper.character (x : D.Ambient ⧸ D.embeddedKernel) : ℂ) =
      θ.character (D.originalNormalEquiv x) := by
  obtain ⟨b, rfl⟩ := (QuotientGroup.mk' D.embeddedKernel).subgroupMap_surjective D.normalBase x
  rw [D.originalNormalEquiv_mk]
  rw [(D.quotientPair hθ hfaithful).upper_affords]
  change (CyclotomicQuotientData.theta D.prequotientPair D.embeddedKernel
    (D.embeddedKernel_le_upper_kernel hθ hfaithful)).character
      ((QuotientGroup.mk' D.embeddedKernel).subgroupMap D.normalBase b) = _
  rw [CyclotomicQuotientData.theta_character_image]
  change (CyclotomicWreathMatchedPair.theta
    (θ := D.baseCharacter.pullbackOfEquiv D.sourcePair.normalEquiv) n).character b = _
  rw [CyclotomicWreathMatchedPair.theta, WreathMatchedCharacters.upper_character]
  exact (D.normalCover_trace hθ
    ((baseSubgroupEquiv (MonoidHom.id (Equiv.Perm (Fin n))) D.sourcePair.normal).symm b)).symm

end Quotient

/-- The final matched pair realizes the original group, character and exact
automorphism group. All quotient and action-image premises were derived. -/
def matchedPair (hA : ∀ x : N, MulAut.conj x ∈ A) :
    CyclotomicMatchedPairRealization N θ A := by
  letI componentKernelNormal : D.embeddedKernel.Normal := D.embeddedKernel_normal hθ hfaithful
  exact (D.quotientPair hθ hfaithful).realizationOnCoveredActions θ D.originalNormalEquiv A
    (D.quotient_upper_trace hθ hfaithful) D.original_action_le_actual_quotient_image hA

end Feit.ComponentMatchedAssembly.Preparation

namespace Feit.ComponentMatchedAssembly

section CenterQuotient

variable {S N : Type} [Group S] [Group N] {n : ℕ}

/-- The literal central quotient followed by the given product isomorphism. -/
def centerQuotientProjection (e : N ⧸ Subgroup.center N ≃* (Fin n → S)) : N →* (Fin n → S) :=
  e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center N))

theorem centerQuotientProjection_surjective (e : N ⧸ Subgroup.center N ≃* (Fin n → S)) :
    Function.Surjective (centerQuotientProjection e) :=
  e.surjective.comp (QuotientGroup.mk'_surjective (Subgroup.center N))

theorem centerQuotientProjection_central (e : N ⧸ Subgroup.center N ≃* (Fin n → S)) :
    (centerQuotientProjection e).ker ≤ Subgroup.center N := by
  intro x hx
  change e (QuotientGroup.mk' (Subgroup.center N) x) = 1 at hx
  exact (QuotientGroup.eq_one_iff x).mp (e.injective (hx.trans (map_one e).symm))

end CenterQuotient

/-- The component reduction, for a specified finite universal cover and
an actual central simple-product quotient. The basepoint supplies the
positive component count needed by the tensor and properness arguments. -/
theorem exists_matchedPair
    {S T N : Type} [Group S] [Finite S] [IsSimpleGroup S]
    [Group T] [Finite T] [Group N] [Group.IsPerfect N] {n : ℕ}
    (C : UniversalPerfectCentralCover T S) (hna : ∃ x y : S, x * y ≠ y * x)
    (φ : N →* (Fin n → S)) (hφ : Function.Surjective φ)
    (hc : φ.ker ≤ Subgroup.center N)
    (A : Subgroup (MulAut N)) (hA : ∀ x : N, MulAut.conj x ∈ A)
    [Group.IsNilpotent (A ⧸ ComponentWreathEmbedding.innerSubgroup A)]
    (θ : OrdinaryIrreducibleCharacter N)
    (hθ : ∀ a : A, ∀ x, θ.character ((a : MulAut N) x) = θ.character x)
    (hfaithful : Function.Injective θ.centralCharacter)
    (i₀ : Fin n)
    (htrans : ∀ i, ∃ a : A, quotientPermutation hna φ hc A hφ a i₀ = i)
    (hsource : CyclotomicSourceConditionOnCover C) :
    Nonempty (CyclotomicMatchedPairRealization N θ A) :=
  ⟨(prepare C hna φ hc A θ i₀ hφ hA hθ htrans hsource).matchedPair hθ hfaithful hA⟩

/-- Manuscript form of the component reduction, starting from the stated
center-quotient isomorphism. The central surjection is constructed internally. -/
theorem exists_matchedPair_of_center_quotient
    {S T N : Type} [Group S] [Finite S] [IsSimpleGroup S]
    [Group T] [Finite T] [Group N] [Finite N] [Group.IsPerfect N] {n : ℕ}
    (C : UniversalPerfectCentralCover T S) (hna : ∃ x y : S, x * y ≠ y * x)
    (e : N ⧸ Subgroup.center N ≃* (Fin n → S))
    (A : Subgroup (MulAut N)) (hA : ∀ x : N, MulAut.conj x ∈ A)
    [Group.IsNilpotent (A ⧸ ComponentWreathEmbedding.innerSubgroup A)]
    (θ : OrdinaryIrreducibleCharacter N)
    (hθ : ∀ a : A, ∀ x, θ.character ((a : MulAut N) x) = θ.character x)
    (hfaithful : Function.Injective θ.centralCharacter)
    (i₀ : Fin n)
    (htrans : ∀ i, ∃ a : A,
      quotientPermutation hna (centerQuotientProjection e) (centerQuotientProjection_central e)
        A (centerQuotientProjection_surjective e) a i₀ = i)
    (hsource : CyclotomicSourceConditionOnCover C) :
    Nonempty (CyclotomicMatchedPairRealization N θ A) :=
  exists_matchedPair C hna (centerQuotientProjection e) (centerQuotientProjection_surjective e)
    (centerQuotientProjection_central e) A hA θ hθ hfaithful i₀ htrans hsource

end Feit.ComponentMatchedAssembly
