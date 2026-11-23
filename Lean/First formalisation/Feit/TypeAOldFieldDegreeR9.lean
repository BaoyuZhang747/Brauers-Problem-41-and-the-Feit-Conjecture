import Feit.TypeAOldTorusLatticePointsR9
import Mathlib.FieldTheory.Finite.Basic

/-! The positive prime-power exponent of the actual finite base field is
derived through its literal embedding into L. This supplies the arithmetic
data used by the native old-torus consumers without a matching assumption. -/
noncomputable section
namespace Feit.TypeAOldFieldDegreeR9
theorem exists_positive_degree (F L : Type) [Field F] [Finite F] [Field L]
    [Algebra F L] (p : ℕ) [CharP L p] : ∃n : ℕ+,Nat.card F=p^(n:ℕ) := by
  letI : CharP F p := (algebraMap F L).charP (algebraMap F L).injective p
  letI : Fintype F := Fintype.ofFinite F
  obtain ⟨n,_,hn⟩ := FiniteField.card F p
  exact ⟨n,by simpa only [Nat.card_eq_fintype_card] using hn⟩

variable (F L : Type) [Field F] [Finite F] [Field L] [Algebra F L]
  (p : ℕ) [CharP L p]

def degree : ℕ+ := (exists_positive_degree F L p).choose

theorem degree_card : Nat.card F=p^((degree F L p):ℕ) :=
  (exists_positive_degree F L p).choose_spec

end Feit.TypeAOldFieldDegreeR9
