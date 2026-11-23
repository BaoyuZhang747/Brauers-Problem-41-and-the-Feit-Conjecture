import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Every finite-field automorphism extends to the same algebraically closed
ambient field along the given embedding. The extension is an actual absolute
Frobenius power, so no arbitrary extension or embedding-compatibility premise
is needed in the canonical field-automorphism character formulas. -/

noncomputable section
namespace Feit.FiniteFieldAutomorphismExtensionR6

variable (E : Type*) [Field E] [Finite E]

theorem exists_frobenius_power (p : ℕ) [Fact p.Prime] [CharP E p] (tau : E ≃+* E) :
    ∃ i : ℕ, ∀ x : E, tau x=x^(p^i) := by
  let : Algebra (ZMod p) E := ZMod.algebra E p
  let t : E ≃ₐ[ZMod p] E :=
    { tau with
      commutes' := fun z => RingHom.congr_fun
        (Subsingleton.elim (tau.toRingHom.comp (algebraMap (ZMod p) E))
          (algebraMap (ZMod p) E)) z }
  obtain ⟨i,hi⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod p) p E t
  refine ⟨i,?_⟩
  intro x
  have ht : t x=tau x := rfl
  have hx := hi x
  rw [ht] at hx
  simpa only [Nat.card_eq_fintype_card,ZMod.card] using hx

variable (L : Type*) [Field L] [IsAlgClosed L]

theorem exists_extension_prime (p : ℕ) [Fact p.Prime] [CharP E p]
    (j : E →+* L) (tau : E ≃+* E) :
    ∃ sigma : L ≃+* L, ∀ x : E, sigma (j x)=j (tau x) := by
  let : CharP L p := charP_of_injective_ringHom j.injective p
  obtain ⟨i,hi⟩ := exists_frobenius_power E p tau
  refine ⟨iterateFrobeniusEquiv L p i,?_⟩
  intro x
  rw [iterateFrobeniusEquiv_def,hi,map_pow]

theorem exists_extension (j : E →+* L) (tau : E ≃+* E) :
    ∃ sigma : L ≃+* L, ∀ x : E, sigma (j x)=j (tau x) := by
  let : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E (ringChar E)⟩
  exact exists_extension_prime E L (ringChar E) j tau

end Feit.FiniteFieldAutomorphismExtensionR6
