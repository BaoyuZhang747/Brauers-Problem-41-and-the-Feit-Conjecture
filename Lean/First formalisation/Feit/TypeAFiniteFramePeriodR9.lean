import Feit.TypeATorusForwardConjugationR8
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Finiteness.Cardinality

/-! A finite family of actual matrix frames over an algebraic extension of a
finite field is fixed by one positive prime-power coefficient map. The same
identity holds after base change to every commutative coefficient algebra.
No inverse coefficient Frobenius on a test algebra is used. -/
noncomputable section
namespace Feit.TypeAFiniteFramePeriodR9
open Matrix
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

include F in
/-- Adjoin the finite set of entries and use its actual finite-field cardinality. -/
theorem exists_entries_period (J : Type) [Finite J] (a : J → L) :
    ∃ d : ℕ, 0<d ∧ ∀ j, a j ^ (p^d)=a j := by
  let S : Set L := Set.range a
  letI : Finite S := (Set.finite_range a).to_subtype
  let E := IntermediateField.adjoin F S
  letI : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R:=F) x).isIntegral)
  letI : Finite E := Module.finite_of_finite F
  letI : Fintype E := Fintype.ofFinite E
  letI : CharP E p := (algebraMap E L).charP (algebraMap E L).injective p
  obtain ⟨d,_,hd⟩ := FiniteField.card E p
  refine ⟨d,d.pos,?_⟩
  intro j
  let x : E := ⟨a j,IntermediateField.subset_adjoin F S (Set.mem_range_self j)⟩
  have hx : x^(p^(d:ℕ))=x := by
    rw [←hd]
    exact FiniteField.pow_card x
  exact congrArg (fun y : E => (y:L)) hx

include F in
/-- One exponent fixes the entire given finite GL family. -/
theorem exists_frame_period (J I : Type) [Finite J] [Fintype I] [DecidableEq I]
    (H : J → GeneralLinearGroup I L) :
    ∃ d : ℕ, 0<d ∧ ∀ j i l, (H j).val i l ^ (p^d)=(H j).val i l := by
  obtain ⟨d,hd,ha⟩ := exists_entries_period F L p (J×I×I)
    (fun x => (H x.1).val x.2.1 x.2.2)
  exact ⟨d,hd,fun j i l => ha (j,i,l)⟩

/-- The literal frame equality extends to every coefficient algebra. -/
theorem base_frame_fixed (J I : Type) [Fintype I] [DecidableEq I]
    (H : J → GeneralLinearGroup I L) (d : ℕ)
    (hH : ∀ j i l, (H j).val i l ^ (p^d)=(H j).val i l)
    (A : Type) [CommRing A] [Algebra L A] (j : J) :
    GeneralLinearGroup.map (SpecialLinearPolynomialActionsR8.scalarPower L p d A)
      (GeneralLinearGroup.map (algebraMap L A) (H j)) =
    GeneralLinearGroup.map (algebraMap L A) (H j) := by
  apply Units.ext
  ext i l
  change (algebraMap L A ((H j).val i l))^(p^d)=algebraMap L A ((H j).val i l)
  rw [←map_pow,hH]

include F in
/-- A common positive period is chosen before the test algebra. -/
theorem exists_all_algebra_frame_period (J I : Type) [Finite J] [Fintype I] [DecidableEq I]
    (H : J → GeneralLinearGroup I L) :
    ∃ d : ℕ, 0<d ∧ ∀ (A : Type) [CommRing A] [Algebra L A], ∀ j,
      GeneralLinearGroup.map (SpecialLinearPolynomialActionsR8.scalarPower L p d A)
        (GeneralLinearGroup.map (algebraMap L A) (H j)) =
      GeneralLinearGroup.map (algebraMap L A) (H j) := by
  obtain ⟨d,hd,hH⟩ := exists_frame_period F L p J I H
  exact ⟨d,hd,fun A _ _ j => base_frame_fixed L p J I H d hH A j⟩

end Feit.TypeAFiniteFramePeriodR9
