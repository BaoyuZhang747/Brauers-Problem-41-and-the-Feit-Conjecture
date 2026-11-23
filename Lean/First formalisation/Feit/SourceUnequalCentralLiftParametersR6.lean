import Feit.SourceUnequalCentralLiftR6
import Feit.SourceUniformScalarValueR6

/-!
The actual degree-one scalar changing a normalized semisimple lift has a
derived finite root exponent. Its new normalized parameter is explicit,
and the resulting source central exponent changes by a multiple of the
actual rank. This is the parameter form of unequal_staircases.tex410-411;
the intrinsic central-weight invariance is proved separately in CentralLift.
-/

noncomputable section
namespace Feit.SourceUnequalCentralLiftParametersR6
open ScalarRootJoinCongruenceR3 SourceUniformEigenvalueProductR6
open SourceUnequalCentralExponentR6 SourceUnequalCentralLiftR6
open FiniteTorusCharacterFourierR3 FiniteSourceTwoColourTorusR6

theorem chosenRoot_scalar (k N : ℕ) [NeZero k] [NeZero N]
    (ε t s : ℤ) (hε : ε=1 ∨ ε= -1) :
    primitiveUnit N ^ s * chosenRoot k N ε t =
      chosenRoot k N ε (t+ε*(k:ℤ)*s) := by
  unfold chosenRoot
  rw [← primitiveUnit_mul_pow k N, ← zpow_natCast, ← zpow_mul, ← zpow_add]
  congr 1
  rcases hε with rfl | rfl <;> ring

variable (L : Type*) [Field L] (p : ℕ) [Fact p.Prime] [CharP L p]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀ x, φ x=x^Q)

include hφ in
theorem normalized_scalar_lift (k N : ℕ) [NeZero k] [NeZero N]
    (a b : ℕ) (ε t : ℤ) (hε : ε=1 ∨ ε= -1)
    (hQN : Q-1=ε*(N:ℤ)) (lam : Lˣ)
    (hnormalized : (ψ lam).val=chosenRoot k N ε t) (z : fixedTorus φ 1) :
    ∃ s : ℕ, s<N ∧
      (ψ (z.val*lam)).val=chosenRoot k N ε (t+ε*(k:ℤ)*(s:ℤ)) ∧
      centralExponent N k a b ε (t+ε*(k:ℤ)*(s:ℤ))=
        centralExponent N k a b ε t+ε*(rank k a b:ℕ)*(s:ℤ) := by
  have hp := SourceUniformScalarValueR6.fixed_scalar_pow L p ψ φ Q hφ N ε hε hQN z
  obtain ⟨s, hs, hval⟩ :=
    (primitiveUnit_primitive (NeZero.pos N)).eq_pow_of_mem_rootsOfUnity hp
  refine ⟨s, hs, ?_, centralExponent_shift N k a b ε t s hε⟩
  calc
    (ψ (z.val*lam)).val = (ψ z.val).val*(ψ lam).val := by simp
    _ = primitiveUnit N^(s:ℤ)*chosenRoot k N ε t := by
      rw [← hval, hnormalized]
      simp only [zpow_natCast]
    _ = chosenRoot k N ε (t+ε*(k:ℤ)*(s:ℤ)) := chosenRoot_scalar k N ε t s hε

end Feit.SourceUnequalCentralLiftParametersR6
