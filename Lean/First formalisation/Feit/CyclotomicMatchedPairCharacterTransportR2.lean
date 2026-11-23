import Feit.CyclotomicMatchedPairs

/-! A matched pair depends on the prescribed normal character through its
actual complex trace. Replacing an ordinary realization by another one with
the same trace retains both fixed coefficient models, all scalar data and
all common coefficient returns. No new realization is chosen.
-/

noncomputable section
namespace Feit.CyclotomicMatchedPairData

variable {Ω : Type*} [Group Ω] [Finite Ω]
  {N H : Subgroup Ω} [N.Normal] {A : Subgroup (MulAut N)}
  {θ : OrdinaryIrreducibleCharacter N}

def withNormalCharacter (P : CyclotomicMatchedPairData N H θ A)
    (θ' : OrdinaryIrreducibleCharacter N) (h : θ.character = θ'.character) :
    CyclotomicMatchedPairData N H θ' A where
  __ := P
  theta_invariant := by simpa only [← h] using P.theta_invariant
  upper_affords n := (P.upper_affords n).trans (congrFun h n)
  field_inclusion := by
    change characterField θ'.character ≤ P.alpha.field
    rw [← h]
    exact P.field_inclusion

@[simp] theorem withNormalCharacter_alpha (P : CyclotomicMatchedPairData N H θ A)
    (θ' : OrdinaryIrreducibleCharacter N) (h : θ.character = θ'.character) :
    (P.withNormalCharacter θ' h).alpha = P.alpha := rfl

@[simp] theorem withNormalCharacter_upper (P : CyclotomicMatchedPairData N H θ A)
    (θ' : OrdinaryIrreducibleCharacter N) (h : θ.character = θ'.character) :
    (P.withNormalCharacter θ' h).upper = P.upper := rfl

@[simp] theorem withNormalCharacter_lower (P : CyclotomicMatchedPairData N H θ A)
    (θ' : OrdinaryIrreducibleCharacter N) (h : θ.character = θ'.character) :
    (P.withNormalCharacter θ' h).lower = P.lower := rfl

end Feit.CyclotomicMatchedPairData
