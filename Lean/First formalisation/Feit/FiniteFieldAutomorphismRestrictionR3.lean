import Feit.FiniteFieldFixedMatricesR3

/-! Every actual automorphism of an extension field preserves its embedded
finite base field. The restriction is constructed from the roots of X^q-X;
compatibility with the prime field is proved by uniqueness of ZMod maps. -/

noncomputable section
namespace Feit.FiniteFieldAutomorphismRestrictionR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (τ : K ≃+* K)

theorem image_mem_base (a : F) : τ (algebraMap F K a) ∈ Set.range (algebraMap F K) := by
  apply (FiniteFieldFixedMatricesR3.pow_card_eq_iff_range (algebraMap F K) _).mp
  rw [← τ.map_pow]
  have ha := (FiniteFieldFixedMatricesR3.pow_card_eq_iff_range
    (algebraMap F K) (algebraMap F K a)).mpr ⟨a, rfl⟩
  rw [ha]

def baseValue (a : F) : F := Classical.choose (image_mem_base F K τ a)

@[simp] theorem algebraMap_baseValue (a : F) :
    algebraMap F K (baseValue F K τ a) = τ (algebraMap F K a) :=
  Classical.choose_spec (image_mem_base F K τ a)

def baseHom : F →+* F where
  toFun := baseValue F K τ
  map_one' := by
    apply (algebraMap F K).injective
    rw [algebraMap_baseValue, map_one, map_one]
  map_zero' := by
    apply (algebraMap F K).injective
    rw [algebraMap_baseValue, map_zero, map_zero]
  map_add' a b := by
    apply (algebraMap F K).injective
    rw [algebraMap_baseValue, map_add, map_add, map_add,
      algebraMap_baseValue, algebraMap_baseValue]
  map_mul' a b := by
    apply (algebraMap F K).injective
    rw [algebraMap_baseValue, map_mul, map_mul, map_mul,
      algebraMap_baseValue, algebraMap_baseValue]

def baseEquiv : F ≃+* F := RingEquiv.ofBijective (baseHom F K τ)
  ⟨(baseHom F K τ).injective, Finite.surjective_of_injective (baseHom F K τ).injective⟩

@[simp] theorem algebraMap_baseEquiv (a : F) :
    algebraMap F K (baseEquiv F K τ a) = τ (algebraMap F K a) :=
  algebraMap_baseValue F K τ a

variable (p : ℕ) [Algebra (ZMod p) F]

/-- The actual restriction fixes the prime-field algebra map, without a
supplied scalar-compatibility premise. -/
def baseAlgEquiv : F ≃ₐ[ZMod p] F where
  __ := baseEquiv F K τ
  commutes' a := by
    have he : (baseEquiv F K τ).toRingHom.comp (algebraMap (ZMod p) F) =
        algebraMap (ZMod p) F := Subsingleton.elim _ _
    exact congrArg (fun f : ZMod p →+* F => f a) he

theorem compatible (a : F) :
    τ (algebraMap F K a) = algebraMap F K (baseAlgEquiv F K τ p a) :=
  (algebraMap_baseEquiv F K τ a).symm

end Feit.FiniteFieldAutomorphismRestrictionR3

