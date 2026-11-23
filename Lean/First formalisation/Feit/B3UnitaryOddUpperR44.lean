import Feit.OddDualityTheorem
import Feit.LowerFieldUnramifiedR2

/-! The original odd-field-order upper step of b3:unitary. The actual
duality automorphism and cyclic odd quotient select one extension of the
prescribed rho with exactly the same value field. The prior degree and
ramification facts then give CF8p for that same extension. No X, upper
field bound or field equality is assumed. Actual odd quotient, duality
and base-field source applications remain explicit. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3UnitaryOddUpperR44
open NumberField CharacterExtensions

theorem exists_same_field_upper
    {A : Type*} [Group A] [Finite A]
    (N : Subgroup A) [N.Normal] [IsCyclic (A ⧸ N)]
    (hodd : Odd (Nat.card (A ⧸ N)))
    (rho : OrdinaryIrreducibleCharacter N)
    (hA : BrauerRealisationInput A)
    (hinv : ∀ a : A, ∀ n : N,
      rho.character (conjugationAction N a n) = rho.character n)
    (j : MulAut A) (hj : N.map j.toMonoidHom = N)
    (hdual : ∀ n : N, rho.character (subgroupAut N j hj n) = star (rho.character n))
    (hquot : ∀ a : A, QuotientGroup.mk' N (j a) = QuotientGroup.mk' N a)
    (p : ℕ) (hp : p.Prime)
    (hdegree : Module.finrank ℚ rho.field ≤ 2)
    (hbase : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ¬ ell ∣ p →
      (Ideal.span {(ell : ℤ)}).ramificationIdxIn (𝓞 rho.field) = 1) :
    ∃ X : CharacterExtensions N (Irr.ofOrdinary rho),
      X.val.field = rho.field ∧ X.val.field ≤ cyclotomicField (8 * p) ∧
      (∀ a : A, X (j a) = star (X a)) := by
  obtain ⟨X,hdualX,hfield,hunique⟩ := odd_duality N (Irr.ofOrdinary rho)
    hodd hA hinv j hj hdual hquot
  have hC : HasCyclotomicConductor rho.field := rho.hasCyclotomicConductor
  have hbound := (LowerFieldUnramifiedR2.quadratic_field_and_conductor
    rho.field hC hdegree hp.pos hbase).1
  have hXbound : X.val.field ≤ cyclotomicField (8 * p) := by rw [hfield]; exact hbound
  exact ⟨X,hfield,hXbound,hdualX⟩

end Feit.B3UnitaryOddUpperR44
