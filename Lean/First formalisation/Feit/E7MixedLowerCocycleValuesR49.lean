import Feit.E7MixedQuotientCocycleR48

/-! Discharge the elementary factor values for the original mixed lower
carrier. B has trivial field coordinate and h has field coordinate one
and trivial diagonal coordinate. No projective-factor law is assumed. -/
noncomputable section
namespace Feit.E7MixedLowerCocycleValuesR49
open E7MixedQuotientCocycleR48

variable {A Z : Type*} [Group A] [CommGroup Z]
  (N : Subgroup A) [N.Normal] (f : ℕ) (hf : 2 ∣ f)
  (model : (A ⧸ N) ≃* C2 × Cf f) (s : Z) (hs : s^2=1)

def originalSign : A →* Z :=
  ((signHom s hs).comp (diagonal f model)).comp (QuotientGroup.mk' N)

variable (B : Subgroup A) (h : A)
  (hB : ∀ b : B, (model (QuotientGroup.mk' N b.val)).2 = 1)
  (hhfield : (model (QuotientGroup.mk' N h)).2 = Multiplicative.ofAdd (1 : ZMod f))
  (hhdiagonal : (model (QuotientGroup.mk' N h)).1 = 1)

include hB in
theorem left_base (b : B) (a : A) :
    originalCocycle f hf model s hs (QuotientGroup.mk' N b.val) (QuotientGroup.mk' N a) = 1 := by
  have hp : fieldParity f hf model (QuotientGroup.mk' N b.val) = 1 := by
    apply fieldParity_coordinates f hf model (QuotientGroup.mk' N b.val) 0
    simpa using hB b
  change ((signHom s hs).comp (diagonal f model) (QuotientGroup.mk' N a)) ^
    (fieldParity f hf model (QuotientGroup.mk' N b.val)).toAdd.val = 1
  rw [hp]
  simp

include hhfield in
theorem left_generator (a : A) :
    originalCocycle f hf model s hs (QuotientGroup.mk' N h) (QuotientGroup.mk' N a) =
      originalSign N f model s hs a := by
  rw [original_factor_value f hf model s hs _ _ 1 (by simpa only [Nat.cast_one] using hhfield),pow_one]
  rfl

include hhdiagonal in
theorem sign_generator : originalSign N f model s hs h = 1 := by
  change signHom s hs ((model (QuotientGroup.mk' N h)).1) = 1
  rw [hhdiagonal,map_one]

include hhdiagonal in
theorem right_generator (a : A) :
    originalCocycle f hf model s hs (QuotientGroup.mk' N a) (QuotientGroup.mk' N h) = 1 := by
  change (originalSign N f model s hs h) ^
    (fieldParity f hf model (QuotientGroup.mk' N a)).toAdd.val = 1
  rw [sign_generator N f model s hs h hhdiagonal,one_pow]

theorem sign_square (a : A) : originalSign N f model s hs a ^ 2 = 1 := by
  change (s ^ (model (QuotientGroup.mk' N a)).1.toAdd.val)^2=1
  rw [←pow_mul,Nat.mul_comm,pow_mul,hs,one_pow]

#check originalSign
#check left_base
#check left_generator
#check sign_generator
#check right_generator
#check sign_square
end Feit.E7MixedLowerCocycleValuesR49
