import Feit.ConductorWidthWeilCharacter
import Feit.ConductorWidthWeilLinear

/-! Existence of a genuine degree-q-cubed representation of the ORIGINAL
GU3(q) implementing its action on the actual symplectic Heisenberg group.
This proves linearization, not identification with the normalized unitary
Weil trace. No character-table, Brauer-induction or extension input is used. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary FiniteAdditiveCharacterFieldR2

variable (q : ℕ) [Fact q.Prime]

theorem exists_unitary_linear_action (hq : Admissible q) :
    ∃ R : Representation ℂ (GU3 q) (RepresentationSpace q hq),
      ∀ g h, R g * heisenbergRepresentation q hq h =
        heisenbergRepresentation q hq (unitaryAction q g h) * R g := by
  letI : Fintype (Space q) := Fintype.ofFinite (Space q)
  letI : Nonempty (Fin (heisenbergCharacter q hq).realization.dimension) :=
    ⟨⟨0, (heisenbergCharacter q hq).realization.degree_pos⟩⟩
  letI : Representation.IsIrreducible (heisenbergRepresentation q hq) :=
    (heisenbergCharacter q hq).realization.irreducible
  have hnd : ∀ w : Space q, w ≠ 0 → ∃ v, symplectic q v w ≠ 0 := by
    intro w hw
    obtain ⟨v, hv⟩ := symplectic_pair_one q w hw
    refine ⟨v, ?_⟩
    rw [symplectic_neg_swap, hv]
    exact neg_ne_zero.mpr one_ne_zero
  have hψ : primeCharacter q ≠ 1 := by
    intro he
    have h := congrArg (fun ψ : AddChar (ZMod q) ℂ => ψ 1) he
    rw [primeCharacter_one, AddChar.one_apply] at h
    exact (root_primitive q).ne_one (Fact.out : q.Prime).one_lt h
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    apply two_ne_zero q hq
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod q) (QuadraticField q)) h
  have hcard : Fintype.card (Space q) = (q ^ 3) ^ 2 := by
    calc
      Fintype.card (Space q) = q ^ 6 := by simpa only [Nat.card_eq_fintype_card] using space_card q
      _ = (q ^ 3) ^ 2 := by ring
  apply exists_heisenberg_linear_action (heisenbergRepresentation q hq) (unitaryAction q)
    ?_ (symplectic q) (symplectic_alternating q) hnd (primeCharacter q) hψ h2
    (lift q) rfl (heisenbergRepresentation_lift_mul q hq)
    (q ^ 3) (pow_pos (Fact.out : q.Prime).pos 3) hcard ?_
    (fun g => (unitaryVector q g).toEquiv) (unitaryAction_lift q)
  · intro g h
    change (heisenbergCharacter q hq).realization.character (unitaryAction q g h) =
      (heisenbergCharacter q hq).realization.character h
    rw [Irr.realization_character]
    exact heisenbergCharacter_unitary q hq g h
  · intro v
    simpa only [Representation.character, Nat.cast_pow] using
      heisenbergRepresentation_lift_trace q hq v

/-- A fixed genuine linearization. Its unitary trace normalization is not
asserted; later calculations must establish it or explicitly twist it. -/
def unitaryLinearRepresentation (hq : Admissible q) :
    Representation ℂ (GU3 q) (RepresentationSpace q hq) :=
  Classical.choose (exists_unitary_linear_action q hq)

theorem unitaryLinearRepresentation_covariance (hq : Admissible q)
    (g : GU3 q) (h : Heisenberg q) :
    unitaryLinearRepresentation q hq g * heisenbergRepresentation q hq h =
      heisenbergRepresentation q hq (unitaryAction q g h) * unitaryLinearRepresentation q hq g :=
  Classical.choose_spec (exists_unitary_linear_action q hq) g h

theorem representation_space_dimension (hq : Admissible q) :
    Module.finrank ℂ (RepresentationSpace q hq) = q ^ 3 := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact heisenbergCharacter_degree q hq

end Feit.ConductorWidthWeil
