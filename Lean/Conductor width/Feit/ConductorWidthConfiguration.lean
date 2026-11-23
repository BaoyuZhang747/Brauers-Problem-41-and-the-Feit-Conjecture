import Feit.ConductorWidthLocalOrder
import Mathlib.Data.Nat.Log

/-! Exact prime-to-line equivalence and the cyclic-width specialization of
the same actual threshold configuration. -/

noncomputable section
namespace Feit.ConductorWidthTrace
open ConductorWidth
open scoped IsMulCommutative

variable {G : Type*} [Group G] [Finite G] (χ : OrdinaryIrreducibleCharacter G)
attribute [local instance] characterFieldFinite characterFieldAbelian

variable {k : ℕ} (hk : 2 ≤ k)
  (hcount : (characterConductor χ.character).primeFactors.card ≤ 2 ^ k - 1)
  (hw : width χ.character = k)

def primeVectorMap (U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ))
    (hU : ∀ v, v ∈ U ↔ v ∈ localInvolutionVectors χ hk hcount hw ∨ v = 0)
    (p : {p : ℕ // p ∈ (characterConductor χ.character).primeFactors}) :
    {v : U // v ≠ 0} :=
  ⟨⟨localInvolutionVector χ hk hcount hw p,
    (hU _).mpr (Or.inl (mem_localInvolutionVectors χ hk hcount hw p))⟩,
    fun h => localInvolutionVector_ne_zero χ hk hcount hw p (congrArg Subtype.val h)⟩

theorem primeVectorMap_bijective (U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ))
    (hU : ∀ v, v ∈ U ↔ v ∈ localInvolutionVectors χ hk hcount hw ∨ v = 0) :
    Function.Bijective (primeVectorMap χ hk hcount hw U hU) := by
  classical
  constructor
  · intro p q heq
    exact localInvolutionVector_injective χ hk hcount hw
      (congrArg (fun v : {v : U // v ≠ 0} => v.val.val) heq)
  · intro v
    have hv0 : v.val.val ≠ 0 := fun h => v.property (Subtype.ext h)
    have hvm := ((hU v.val.val).mp v.val.property).resolve_right hv0
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hvm
    exact ⟨p, Subtype.ext (Subtype.ext heq)⟩

/-- The literal bijection from conductor primes to the nonzero vectors of U. -/
def primeVectorEquiv (U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ))
    (hU : ∀ v, v ∈ U ↔ v ∈ localInvolutionVectors χ hk hcount hw ∨ v = 0) :
    {p : ℕ // p ∈ (characterConductor χ.character).primeFactors} ≃ {v : U // v ≠ 0} :=
  Equiv.ofBijective (primeVectorMap χ hk hcount hw U hU)
    (primeVectorMap_bijective χ hk hcount hw U hU)

theorem localGroup_eq_zpowers_primeVectorEquiv
    (U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ))
    (hU : ∀ v, v ∈ U ↔ v ∈ localInvolutionVectors χ hk hcount hw ∨ v = 0)
    (p : {p : ℕ // p ∈ (characterConductor χ.character).primeFactors}) :
    localGroup χ.field p.val = Subgroup.zpowers
      (spaceInclusion U (Multiplicative.ofAdd (primeVectorEquiv χ hk hcount hw U hU p).val)) :=
  actual_local_eq_zpowers_vector χ hk hcount hw p

include hk hcount hw in
theorem actual_local_binary_configuration_equiv :
    ∃ U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ),
      Module.finrank (ZMod 2) U = k ∧
      ∃ e : {p : ℕ // p ∈ (characterConductor χ.character).primeFactors} ≃ {v : U // v ≠ 0},
        ∀ p, localGroup χ.field p.val = Subgroup.zpowers
          (spaceInclusion U (Multiplicative.ofAdd (e p).val)) := by
  obtain ⟨U, hU, hdim⟩ := actual_local_involution_subspace χ hk hcount hw
  exact ⟨U, hdim, primeVectorEquiv χ hk hcount hw U hU,
    localGroup_eq_zpowers_primeVectorEquiv χ hk hcount hw U hU⟩

include hcount in
theorem width_le_of_prime_count : width χ.character ≤ k := by
  have hpow : (characterConductor χ.character).primeFactors.card + 1 ≤ 2 ^ k := by
    have hp : 0 < 2 ^ k := pow_pos (by decide) _
    omega
  have hlog : Nat.log2 ((characterConductor χ.character).primeFactors.card + 1) ≤ k := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right hpow).trans_eq (Nat.log_pow (by decide : 1 < 2) k)
  exact (width_le_log2 χ).trans hlog

include hcount in
theorem width_eq_of_cyclicWidth (hcw : cyclicWidth χ.character = k) :
    width χ.character = k := by
  have hlo := cyclicWidth_le_width χ.character χ.hasCyclotomicConductor
  have hup := width_le_of_prime_count χ hcount
  omega

include hk hcount in
theorem actual_local_card_two_of_cyclicWidth (hcw : cyclicWidth χ.character = k)
    {p : ℕ} (hp : p ∈ (characterConductor χ.character).primeFactors) :
    Nat.card (localGroup χ.field p) = 2 :=
  actual_local_card_two χ hk hcount (width_eq_of_cyclicWidth χ hcount hcw) hp

include hk hcount in
/-- Cyclic width at the threshold yields the same exact prime-to-line configuration. -/
theorem actual_local_binary_configuration_of_cyclicWidth
    (hcw : cyclicWidth χ.character = k) :
    ∃ U : Submodule (ZMod 2) (CharacterTwoTorsionSpace χ),
      Module.finrank (ZMod 2) U = k ∧
      ∃ e : {p : ℕ // p ∈ (characterConductor χ.character).primeFactors} ≃ {v : U // v ≠ 0},
        ∀ p, localGroup χ.field p.val = Subgroup.zpowers
          (spaceInclusion U (Multiplicative.ofAdd (e p).val)) :=
  actual_local_binary_configuration_equiv χ hk hcount (width_eq_of_cyclicWidth χ hcount hcw)

end Feit.ConductorWidthTrace
