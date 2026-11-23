import Feit.E7A1D6LatticeR39
import Feit.E8OriginalToralParityR49

/-! The literal A1 x D6 matrix in the retained node-one subsystem order.
Only finite matrix applicability is new: the isolated A1 node excludes E7,
and rank seven excludes E8. The generic simply-laced parity theorem is reused.
Applications must identify the SAME actual HC generator matrix with these
coordinates; neither a rational group classification nor that identification
is asserted by this module. -/
set_option Elab.async false
namespace Feit.E7A1D6CoxeterApplicabilityR55
open HeckePrescribedSplittingInputR28

/-- The order is exactly the retained subsystemCartan order, with node zero A1. -/
def subsystemCoxeter : CoxeterMatrix (Fin 7) where
  M := !![1,2,2,2,2,2,2;
          2,1,3,2,2,2,2;
          2,3,1,3,2,2,2;
          2,2,3,1,3,2,2;
          2,2,2,3,1,3,3;
          2,2,2,2,3,1,2;
          2,2,2,2,3,2,1]
  off_diagonal i j hij := by
    fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num

/-- Exact alignment with the already proved root-pairing matrix, without
repeating the root-pairing proof. -/
theorem subsystem_cartan_alignment (i j : Fin 7) :
    E7A1D6LatticeR39.subsystemCartan i j =
      if i = j then 2 else if subsystemCoxeter i j = 3 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> decide

theorem subsystem_off_diagonal :
    ∀ i j : Fin 7, i ≠ j → subsystemCoxeter i j = 2 ∨ subsystemCoxeter i j = 3 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [subsystemCoxeter]

private theorem isolated_zero :
    ∀ j : Fin 7, j ≠ 0 → subsystemCoxeter 0 j = 2 := by
  decide

private theorem e7_has_neighbor :
    ∀ i : Fin 7, ∃ j : Fin 7, CoxeterMatrix.E₇ i j = 3 := by
  intro i
  fin_cases i
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨4, by decide⟩
  · exact ⟨5, by decide⟩

/-- Exclude exceptional components on the actual matrix, using only its
explicit identification with these seven original generator coordinates. -/
theorem original_no_exceptional_components {S : Type*}
    (M : CoxeterMatrix S) (e : S ≃ Fin 7)
    (hM : ∀ i j, M i j = subsystemCoxeter (e i) (e j)) :
    NoExceptionalComponents M := by
  constructor
  · rintro ⟨i, hi⟩
    let j : Fin 7 → Fin 7 := fun a => e (i a)
    have hj : Function.Injective j := e.injective.comp i.injective
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective hj 0
    obtain ⟨b, hb⟩ := e7_has_neighbor a
    have hab : a ≠ b := by
      intro h
      subst b
      have h13 : (1 : ℕ) = 3 := by simpa using hb
      omega
    have hjb : j b ≠ 0 := by
      intro h
      exact hab (hj (ha.trans h.symm))
    have h3 : subsystemCoxeter (j a) (j b) = 3 :=
      (hM (i a) (i b)).symm.trans ((hi.1 a b).trans hb)
    rw [ha, isolated_zero (j b) hjb] at h3
    omega
  · rintro ⟨i, _⟩
    have hcard := Fintype.card_le_of_injective (fun a : Fin 8 => e (i a))
      (e.injective.comp i.injective)
    norm_num at hcard

/-- Same exponents and same actual matrix; the generic retained simply-laced
parity theorem supplies the result without a new parity argument. -/
theorem original_parameter_parity {S : Type*}
    (M : CoxeterMatrix S) (a : S → ℕ) (e : S ≃ Fin 7)
    (hM : ∀ i j, M i j = subsystemCoxeter (e i) (e j)) :
    G2ParameterParity M a := by
  apply E8OriginalToralParityR49.simply_laced_parameter_parity M a
  intro i j hij
  rw [hM]
  exact subsystem_off_diagonal (e i) (e j) (fun h => hij (e.injective h))

end Feit.E7A1D6CoxeterApplicabilityR55
