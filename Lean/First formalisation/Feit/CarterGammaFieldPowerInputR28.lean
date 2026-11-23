import Feit.CarterGammaReflectionParameterR25
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-! The published positive q-power input and its unique exponent dictionary.

Geck--Malle 3.2.5 (p. 227), with 3.1.28--3.1.29 (pp. 223--224), supplies
this input for the SAME normalized wall parameters of the actual cuspidal
Harish-Chandra datum. The source assumes a connected reductive group and
connected algebraic centre OR a unipotent cuspidal source. Its interpretation
on the original root/BN datum, the actual finite field q = card(k), and the
oriented rank-one degree ratios remains an explicit external U obligation.
An arbitrary StructuralDomain and the original eight Carter signatures do
not construct an inhabitant. Carter 10.5.5 alone gives p-powers, not q-powers.

The deduction only chooses these same exponents and transfers the already
proved parameter equalities. It supplies no scalar, norm, or character label.
-/
noncomputable section
namespace Feit.CarterGammaFieldPowerInputR28

/-- Exact positive integral powers for the prescribed parameter family.
The published source scope and the original-carrier interpretation are
separate from this generalized predicate; no inhabitant is asserted. -/
def PositiveIntegralFieldPowers {T : Type*} (q : ℕ) (param : T → ℚ) : Prop :=
  ∀ i, ∃ a : ℕ, 0 < a ∧ param i = (q : ℚ) ^ a

/-- For the SAME normalized family, exponent uniqueness preserves odd-braid
and reflection-conjugacy equality. The actual parameter equalities are
derived upstream from the original supported operators. -/
theorem exists_same_exponents {T W : Type*} [Group W]
    {M : CoxeterMatrix T} (cs : CoxeterSystem M W)
    (q : ℕ) (hq : 1 < q) (param : T → ℚ)
    (hpower : PositiveIntegralFieldPowers q param)
    (hodd : ∀ i j, ¬Even (M i j) → param i = param j) :
    ∃ a : T → ℕ,
      (∀ i, 0 < a i) ∧
      (∀ i, param i = (q : ℚ) ^ a i) ∧
      (∀ i j, ¬Even (M i j) → a i = a j) ∧
      (∀ i j, IsConj (cs.simple i) (cs.simple j) → a i = a j) := by
  classical
  choose a ha hparam using hpower
  have hqQ : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have hinj := (pow_right_strictMono₀ hqQ).injective
  refine ⟨a, ha, hparam, ?_, ?_⟩
  · intro i j hij
    exact hinj ((hparam i).symm.trans ((hodd i j hij).trans (hparam j)))
  · intro i j hij
    have he := CarterGammaReflectionParameterR25.parameter_eq_of_isConj
      cs param hodd i j hij
    exact hinj ((hparam i).symm.trans (he.trans (hparam j)))

end Feit.CarterGammaFieldPowerInputR28
