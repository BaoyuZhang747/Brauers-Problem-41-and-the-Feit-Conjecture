import Feit.ConductorWidthSign

/-! The actual local involutions form the extremal binary configuration.
Every binary detecting family extends to complex characters of the original
Galois group and hence would yield an equally short conductor-recovering tuple. -/

noncomputable section
namespace Feit.ConductorWidthTrace
open ConductorWidth
open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)

local instance characterFieldFinite : FiniteDimensional ℚ χ.field :=
  field_finiteDimensional χ.hasCyclotomicConductor
local instance characterFieldAbelian : IsAbelianGalois ℚ χ.field :=
  field_isAbelianGalois χ.hasCyclotomicConductor

/-- The binary vector space is the two-torsion of the actual character-field Galois group. -/
abbrev CharacterTwoTorsionSpace := TwoTorsionSpace (χ.field ≃ₐ[ℚ] χ.field)

variable {k : ℕ} (hk : 2 ≤ k)
  (hcount : (characterConductor χ.character).primeFactors.card ≤ 2 ^ k - 1)
  (hw : width χ.character = k)

def localInvolutionVector
    (p : {p : ℕ // p ∈ (characterConductor χ.character).primeFactors}) :
    CharacterTwoTorsionSpace χ :=
  Additive.ofMul ⟨(actual_local_unique_involution χ hk hcount hw p.property).choose,
    (actual_local_unique_involution χ hk hcount hw p.property).choose_spec.1.2.2⟩

theorem localInvolutionVector_mem
    (p : {p : ℕ // p ∈ (characterConductor χ.character).primeFactors}) :
    ((localInvolutionVector χ hk hcount hw p).toMul : χ.field ≃ₐ[ℚ] χ.field) ∈
      localGroup χ.field p.val :=
  (actual_local_unique_involution χ hk hcount hw p.property).choose_spec.1.1

theorem localInvolutionVector_ne_zero
    (p : {p : ℕ // p ∈ (characterConductor χ.character).primeFactors}) :
    localInvolutionVector χ hk hcount hw p ≠ 0 := by
  intro h
  exact (actual_local_unique_involution χ hk hcount hw p.property).choose_spec.1.2.1
    (congrArg (fun x : CharacterTwoTorsionSpace χ => (x.toMul : χ.field ≃ₐ[ℚ] χ.field)) h)

def localInvolutionVectors : Finset (CharacterTwoTorsionSpace χ) := by
  classical
  exact (characterConductor χ.character).primeFactors.attach.image
    (localInvolutionVector χ hk hcount hw)

theorem mem_localInvolutionVectors
    (p : {p : ℕ // p ∈ (characterConductor χ.character).primeFactors}) :
    localInvolutionVector χ hk hcount hw p ∈ localInvolutionVectors χ hk hcount hw := by
  classical
  exact Finset.mem_image.mpr ⟨p, Finset.mem_attach _ _, rfl⟩

theorem zero_not_mem_localInvolutionVectors :
    0 ∉ localInvolutionVectors χ hk hcount hw := by
  classical
  intro h
  obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp h
  exact localInvolutionVector_ne_zero χ hk hcount hw p heq

theorem localInvolutionVectors_card_le :
    (localInvolutionVectors χ hk hcount hw).card ≤
      (characterConductor χ.character).primeFactors.card := by
  classical
  exact (Finset.card_image_le).trans_eq Finset.card_attach

theorem localInvolutionVectors_undetected :
    Code.UndetectedBelow (localInvolutionVectors χ hk hcount hw) k := by
  classical
  intro n hn f hdetect
  choose η hη using fun i => exists_complex_character_of_full_binary_form (f i)
  have hcover : ∀ p ∈ (characterConductor χ.character).primeFactors,
      ∃ i : Fin n, ∃ σ ∈ localGroup χ.field p, η i σ ≠ 1 := by
    intro p hp
    let v := localInvolutionVector χ hk hcount hw ⟨p, hp⟩
    obtain ⟨i, hi⟩ := hdetect v (mem_localInvolutionVectors χ hk hcount hw ⟨p, hp⟩)
    refine ⟨i, v.toMul, localInvolutionVector_mem χ hk hcount hw ⟨p, hp⟩, ?_⟩
    rw [hη i v, binarySign_ne_one_iff]
    exact hi
  obtain ⟨g, hg⟩ := exists_tuple_of_dual_cover χ η hcover
  have hle := width_le_of_recovers χ.character g hg
  omega

/-- The local involutions are exactly the nonzero vectors of a dimension `k` subspace. -/
theorem actual_local_involution_subspace :
    ∃ U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ),
      (∀ v, v ∈ U ↔ v ∈ localInvolutionVectors χ hk hcount hw ∨ v = 0) ∧
      Module.finrank (ZMod 2) U = k := by
  exact Code.threshold_subspace (localInvolutionVectors χ hk hcount hw)
    (zero_not_mem_localInvolutionVectors χ hk hcount hw) k
    ((localInvolutionVectors_card_le χ hk hcount hw).trans hcount)
    (localInvolutionVectors_undetected χ hk hcount hw)

theorem localInvolutionVectors_card :
    (localInvolutionVectors χ hk hcount hw).card = 2 ^ k - 1 := by
  exact Code.threshold_card (localInvolutionVectors χ hk hcount hw)
    (zero_not_mem_localInvolutionVectors χ hk hcount hw) k
    ((localInvolutionVectors_card_le χ hk hcount hw).trans hcount)
    (localInvolutionVectors_undetected χ hk hcount hw)

include hk hcount hw in
/-- Equality forces the conductor to have exactly the threshold number of primes. -/
theorem actual_threshold_prime_count :
    (characterConductor χ.character).primeFactors.card = 2 ^ k - 1 := by
  have hle := localInvolutionVectors_card_le χ hk hcount hw
  have heq := localInvolutionVectors_card χ hk hcount hw
  omega

theorem localInvolutionVector_injective :
    Function.Injective (localInvolutionVector χ hk hcount hw) := by
  classical
  have hc : ((characterConductor χ.character).primeFactors.attach.image
      (localInvolutionVector χ hk hcount hw)).card =
      (characterConductor χ.character).primeFactors.attach.card := by
    change (localInvolutionVectors χ hk hcount hw).card = _
    rw [Finset.card_attach, localInvolutionVectors_card χ hk hcount hw,
      actual_threshold_prime_count χ hk hcount hw]
  exact fun p q hpq => Finset.injOn_of_card_image_eq hc
    (Finset.mem_attach _ p) (Finset.mem_attach _ q) hpq

theorem localInvolutionVector_unique
    (p : {p : ℕ // p ∈ (characterConductor χ.character).primeFactors})
    {z : χ.field ≃ₐ[ℚ] χ.field} (hz : z ∈ localGroup χ.field p.val)
    (hz1 : z ≠ 1) (hz2 : z ^ 2 = 1) :
    z = ((localInvolutionVector χ hk hcount hw p).toMul : χ.field ≃ₐ[ℚ] χ.field) :=
  (actual_local_unique_involution χ hk hcount hw p.property).choose_spec.2 z ⟨hz, hz1, hz2⟩

end Feit.ConductorWidthTrace
