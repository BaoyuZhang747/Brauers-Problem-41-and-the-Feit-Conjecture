import Feit.EvenDOriginalRootSupportR49
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Group.Subgroup.Finite

/-! Original D8 finite properness. The SAME eigenlabels give a missing
positive type-D root, hence a strictly smaller positive-root count. The
precise published order formulas for the actual rational Levi and ambient
group then give unequal 2-parts and prove the finite Levi is proper.
The original rational/F-stable realization and order-formula application
remain explicit; algebraic properness is not substituted for finite
properness. No small-factor perfectness or simplicity is used. -/
noncomputable section
open scoped Classical
set_option Elab.async false
namespace Feit.EvenDOriginalFiniteLeviProperR49

abbrev PositiveRoot (I : Type*) [LT I] := {ij : I × I // ij.1 < ij.2} × Bool

def rootValue {K I : Type*} [Field K] [LT I] (value : I → Kˣ)
    (a : PositiveRoot I) : Kˣ :=
  if a.2 then value a.1.val.1*value a.1.val.2 else value a.1.val.1/value a.1.val.2

def twoPart (n : ℕ) : ℕ := 2 ^ n.factorization 2

theorem original_missing_positive_root
    {K Y I : Type*} [Field K] [CharP K 2] [Fintype Y] [DecidableEq Y]
    [LinearOrder I] [Nontrivial I]
    (eigenvalue : Y → Kˣ) (hinj : Function.Injective eigenvalue)
    (pi : Equiv.Perm Y) (hinverse : ∀ y, eigenvalue (pi y)=(eigenvalue y)⁻¹)
    (hnontrivial : ∃ y, eigenvalue y≠1) (coordinate : I → Y)
    (hsupport : ∀ y, ∃ i, coordinate i=y ∨ coordinate i=pi y) :
    ∃ a : PositiveRoot I, rootValue (eigenvalue ∘ coordinate) a≠1 := by
  obtain ⟨w,hminus,hplus,i,j,hij,hproper⟩ :=
    EvenDOriginalRootSupportR49.original_proper_zero_root_weights
      eigenvalue hinj pi hinverse hnontrivial coordinate hsupport
  have ordered : ∃ i j, i<j ∧ (w i-w j≠0 ∨ w i+w j≠0) := by
    by_cases hlt : i<j
    · exact ⟨i,j,hlt,hproper⟩
    · have hji : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hij)
      refine ⟨j,i,hji,?_⟩
      rcases hproper with hm | hp
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
  obtain ⟨i,j,hij,hproper⟩ := ordered
  rcases hproper with hm | hp
  · refine ⟨(⟨(i,j),hij⟩,false),?_⟩
    intro hv
    apply hm
    apply (hminus i j).mpr
    simpa only [rootValue,Bool.false_eq_true,if_false,Function.comp_apply,div_eq_one] using hv
  · refine ⟨(⟨(i,j),hij⟩,true),?_⟩
    intro hv
    apply hp
    apply (hplus i j).mpr
    simpa only [rootValue,if_true,Function.comp_apply] using hv

theorem original_positive_root_count_lt
    {K Y I : Type*} [Field K] [CharP K 2] [Fintype Y] [DecidableEq Y]
    [Fintype I] [LinearOrder I] [Nontrivial I]
    (eigenvalue : Y → Kˣ) (hinj : Function.Injective eigenvalue)
    (pi : Equiv.Perm Y) (hinverse : ∀ y, eigenvalue (pi y)=(eigenvalue y)⁻¹)
    (hnontrivial : ∃ y, eigenvalue y≠1) (coordinate : I → Y)
    (hsupport : ∀ y, ∃ i, coordinate i=y ∨ coordinate i=pi y) :
    Nat.card {a : PositiveRoot I // rootValue (eigenvalue ∘ coordinate) a=1}<
      Nat.card (PositiveRoot I) := by
  classical
  obtain ⟨a,ha⟩ := original_missing_positive_root
    eigenvalue hinj pi hinverse hnontrivial coordinate hsupport
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_subtype_lt
    (p := fun a : PositiveRoot I => rootValue (eigenvalue ∘ coordinate) a=1) (x := a) ha

theorem original_finite_rational_Levi_proper
    {K Y I S : Type*} [Field K] [CharP K 2] [Fintype Y] [DecidableEq Y]
    [Fintype I] [LinearOrder I] [Nontrivial I] [Group S] [Finite S]
    (eigenvalue : Y → Kˣ) (hinj : Function.Injective eigenvalue)
    (pi : Equiv.Perm Y) (hinverse : ∀ y, eigenvalue (pi y)=(eigenvalue y)⁻¹)
    (hnontrivial : ∃ y, eigenvalue y≠1) (coordinate : I → Y)
    (hsupport : ∀ y, ∃ i, coordinate i=y ∨ coordinate i=pi y)
    (M : Subgroup S) (q : ℕ) (hq : 1<q)
    (hambient : twoPart (Nat.card S)=q^Nat.card (PositiveRoot I))
    (hLevi : twoPart (Nat.card M)=
      q^Nat.card {a : PositiveRoot I // rootValue (eigenvalue ∘ coordinate) a=1}) :
    twoPart (Nat.card M)<twoPart (Nat.card S) ∧ M≠⊤ := by
  have hcount := original_positive_root_count_lt
    eigenvalue hinj pi hinverse hnontrivial coordinate hsupport
  have hlt : twoPart (Nat.card M)<twoPart (Nat.card S) := by
    rw [hLevi,hambient]
    exact pow_lt_pow_right₀ hq hcount
  refine ⟨hlt,?_⟩
  intro htop
  rw [htop,Subgroup.card_top] at hlt
  exact (lt_irrefl _ hlt)

#check original_missing_positive_root
#check original_positive_root_count_lt
#check original_finite_rational_Levi_proper
end Feit.EvenDOriginalFiniteLeviProperR49
