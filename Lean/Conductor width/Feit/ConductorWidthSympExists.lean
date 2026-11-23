import Feit.ConductorWidthWeilSymplectic
import Feit.ConductorWidthWeilExists

/-! A genuine Weil representation of the full actual finite symplectic
group. All extension hypotheses are discharged by the actual Heisenberg
character. Its later determinant normalization is a separate construction. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary FiniteAdditiveCharacterFieldR2
variable (q : ℕ) [Fact q.Prime]

local instance : Fintype (Space q) := Fintype.ofFinite _

theorem heisenbergCharacter_symp (hq : Admissible q) (g : Symp q) (a : Heisenberg q) :
    heisenbergCharacter q hq (sympAction q g a) = heisenbergCharacter q hq a := by
  by_cases ha : a ∈ central q
  · rw [heisenbergCharacter_on_central q hq
      ⟨sympAction q g a, (sympAction_mem_central q g a).mpr ha⟩,
      heisenbergCharacter_on_central q hq ⟨a, ha⟩]
    rfl
  · rw [heisenbergCharacter_off_central q hq a ha,
      heisenbergCharacter_off_central q hq _ ((sympAction_mem_central q g a).not.mpr ha)]

theorem symp_space_card : Fintype.card (Space q) = (q ^ 3) ^ 2 := by
  calc
    Fintype.card (Space q) = q ^ 6 := by
      simpa only [Nat.card_eq_fintype_card] using space_card q
    _ = (q ^ 3) ^ 2 := by ring

theorem symp_right_nondegenerate : ∀ w : Space q, w ≠ 0 → ∃ v, symplectic q v w ≠ 0 := by
  intro w hw
  obtain ⟨v, hv⟩ := symplectic_pair_one q w hw
  refine ⟨v, ?_⟩
  rw [symplectic_neg_swap, hv]
  exact neg_ne_zero.mpr one_ne_zero

theorem primeCharacter_nontrivial : primeCharacter q ≠ 1 := by
  intro he
  have h := congrArg (fun ψ : AddChar (ZMod q) ℂ => ψ 1) he
  rw [primeCharacter_one, AddChar.one_apply] at h
  exact (root_primitive q).ne_one (Fact.out : q.Prime).one_lt h

theorem admissible_two_ne_zero (hq : Admissible q) : (2 : ZMod q) ≠ 0 := by
  intro h
  apply two_ne_zero q hq
  simpa only [map_ofNat, map_zero] using
    congrArg (algebraMap (ZMod q) (QuadraticField q)) h

theorem exists_symp_linear_action (hq : Admissible q) :
    ∃ R : Representation ℂ (Symp q) (RepresentationSpace q hq),
      ∀ g h, R g * heisenbergRepresentation q hq h =
        heisenbergRepresentation q hq (sympAction q g h) * R g := by
  letI : Nonempty (Fin (heisenbergCharacter q hq).realization.dimension) :=
    ⟨⟨0, (heisenbergCharacter q hq).realization.degree_pos⟩⟩
  letI : Representation.IsIrreducible (heisenbergRepresentation q hq) :=
    (heisenbergCharacter q hq).realization.irreducible
  apply exists_heisenberg_linear_action (heisenbergRepresentation q hq) (sympAction q)
    ?_ (symplectic q) (symplectic_alternating q) (symp_right_nondegenerate q)
    (primeCharacter q) (primeCharacter_nontrivial q) (admissible_two_ne_zero q hq)
    (lift q) rfl (heisenbergRepresentation_lift_mul q hq)
    (q ^ 3) (pow_pos (Fact.out : q.Prime).pos 3) (symp_space_card q) ?_
    (sympVector q) (sympAction_lift q)
  · intro g h
    change (heisenbergCharacter q hq).realization.character (sympAction q g h) =
      (heisenbergCharacter q hq).realization.character h
    rw [Irr.realization_character]
    exact heisenbergCharacter_symp q hq g h
  · intro v
    simpa only [Representation.character, Nat.cast_pow] using
      heisenbergRepresentation_lift_trace q hq v

def sympLinearRepresentation (hq : Admissible q) :
    Representation ℂ (Symp q) (RepresentationSpace q hq) :=
  Classical.choose (exists_symp_linear_action q hq)

theorem sympLinearRepresentation_covariance (hq : Admissible q) (g : Symp q) (h : Heisenberg q) :
    sympLinearRepresentation q hq g * heisenbergRepresentation q hq h =
      heisenbergRepresentation q hq (sympAction q g h) * sympLinearRepresentation q hq g :=
  Classical.choose_spec (exists_symp_linear_action q hq) g h

def actualParity (hq : Admissible q) : Module.End ℂ (RepresentationSpace q hq) :=
  heisenbergParity (q ^ 3) (fun v => heisenbergRepresentation q hq (lift q v))

theorem actualParity_square (hq : Admissible q) : actualParity q hq * actualParity q hq = 1 := by
  apply heisenbergParity_sq (symplectic q) (symplectic_alternating q)
    (symp_right_nondegenerate q) (primeCharacter q) (primeCharacter_nontrivial q)
    (admissible_two_ne_zero q hq) _ ?_ (heisenbergRepresentation_lift_mul q hq)
    (q ^ 3) (pow_pos (Fact.out : q.Prime).pos 3) (symp_space_card q)
  exact map_one _

theorem actualParity_trace (hq : Admissible q) : LinearMap.trace ℂ _ (actualParity q hq) = 1 := by
  apply heisenbergParity_trace (q ^ 3) (pow_pos (Fact.out : q.Prime).pos 3)
  intro v
  simpa only [Nat.cast_pow] using heisenbergRepresentation_lift_trace q hq v

theorem sympLinearRepresentation_commute (hq : Admissible q) (g : Symp q) :
    Commute (actualParity q hq) (sympLinearRepresentation q hq g) := by
  apply heisenbergParity_commute (q ^ 3) _ _ (sympVector q g)
  intro v
  simpa only [sympAction_lift] using sympLinearRepresentation_covariance q hq g (lift q v)

end Feit.ConductorWidthWeil
