import Feit.ConductorWidthThielGroup
import Feit.ConductorWidthFieldsDual
import Feit.OrdinaryAbelianQuotientTwistSumR12

/-! The actual sign dual of the square-one unit subgroup.
Every complex linear character has square-one values, so retained finite
abelian orthogonality applies to exactly Thiel's sign-indexed sums. -/

noncomputable section
open scoped Classical BigOperators IsMulCommutative
namespace Feit.ConductorWidth.Thiel
open Monomial

variable (m : ℕ) [NeZero m]

def signComplexEquiv : Sign m ≃ (Index m →* ℂˣ) where
  toFun ε := (rootsOfUnity 2 ℂ).subtype.comp ε
  invFun η :=
    { toFun := fun a => ⟨η a, by
        change η a ^ 2 = 1
        rw [← map_pow]
        have ha : a ^ 2 = 1 := Subtype.ext a.property
        rw [ha, map_one]⟩
      map_one' := Subtype.ext η.map_one
      map_mul' a b := Subtype.ext (η.map_mul a b) }
  left_inv ε := by ext a; rfl
  right_inv η := by ext a; rfl

instance signFinite : Finite (Sign m) := by
  letI := complexDual_finite (A := Index m)
  exact Finite.of_equiv _ (signComplexEquiv m).symm

local instance signFintype : Fintype (Sign m) := Fintype.ofFinite _

/-- Orthogonality over the actual full sign family. -/
theorem sum_signs (a : Index m) :
    (∑ ε : Sign m, ((ε a : ℂˣ) : ℂ)) =
      if a = 1 then (Nat.card (Index m) : ℂ) else 0 := by
  letI := complexDual_finite (A := Index m)
  letI : Fintype (Index m →* ℂˣ) := Fintype.ofFinite _
  have he : (∑ ε : Sign m, ((ε a : ℂˣ) : ℂ)) =
      ∑ η : Index m →* ℂˣ, (η a : ℂ) :=
    Equiv.sum_comp (signComplexEquiv m) (fun η => (η a : ℂ))
  rw [he]
  convert OrdinaryAbelianQuotientTwistSumR12.sum_lines a using 1
  split_ifs <;> rfl

end Feit.ConductorWidth.Thiel
