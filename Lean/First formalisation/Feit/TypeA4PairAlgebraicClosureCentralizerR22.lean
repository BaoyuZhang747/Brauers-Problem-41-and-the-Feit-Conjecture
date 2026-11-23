import Feit.TypeA4PairFinitePointCentralizerR22
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! An actual primitive fifth root in the algebraic closure of the original
prime field supplies the matrix point in the finite centralizer conclusion.
Only the original prime and its order-four residue modulo five are supplied.
No primitive-root, finite-group recognition or centralizer hypothesis is added. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairAlgebraicClosureCentralizerR22
open TypeA4PairFinitePointCentralizerR22

variable (p : ℕ) [Fact p.Prime]

theorem exists_primitive_fifth_root (hp : orderOf (p : ZMod 5) = 4) :
    ∃ ζ : (AlgebraicClosure (ZMod p))ˣ, IsPrimitiveRoot ζ 5 := by
  have hp5 : p ≠ 5 := by
    intro heq
    have hm := ModFiveOrderFourR21.mod_eq_two_or_three p hp
    norm_num [heq] at hm
  have hne : (5 : ZMod p) ≠ 0 := by
    intro hz
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (by decide)).mp
      ((ZMod.natCast_eq_zero_iff 5 p).mp hz))
  letI : NeZero (5 : ZMod p) := ⟨hne⟩
  obtain ⟨z, hz⟩ :=
    HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure (ZMod p)) 5
  exact ⟨(hz.isUnit (by decide)).unit, hz.isUnit_unit (by decide)⟩

theorem exists_finite_orderFive_centralizer (hp : orderOf (p : ZMod 5) = 4) :
    ∃ ζ : (AlgebraicClosure (ZMod p))ˣ, ∃ hζ : IsPrimitiveRoot ζ 5,
      FiniteCentralizerConclusion (AlgebraicClosure (ZMod p)) p hζ := by
  obtain ⟨ζ, hζ⟩ := exists_primitive_fifth_root p hp
  exact ⟨ζ, hζ, finiteCentralizerConclusion (AlgebraicClosure (ZMod p)) p hζ hp⟩

end Feit.TypeA4PairAlgebraicClosureCentralizerR22
