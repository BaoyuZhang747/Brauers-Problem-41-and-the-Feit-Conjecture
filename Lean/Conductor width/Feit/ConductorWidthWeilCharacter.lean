import Feit.ConductorWidthWeilAction

/-! The genuine degree-q-cubed irreducible of the literal symplectic
Heisenberg group, constructed from its prime-field central character. -/

noncomputable section
open scoped Classical commutatorElement
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary FiniteAdditiveCharacterFieldR2

variable (q : ℕ) [Fact q.Prime]

def theta : central q →* ℂˣ :=
  (linearCharacter q (LinearMap.id : ZMod q →ₗ[ZMod q] ZMod q)).comp
    (centreEquiv q).toMonoidHom

theorem theta_apply (c : central q) : (theta q c : ℂ) = primeCharacter q c.val.scalar := by
  simp [theta, linearCharacter_apply, character_apply, centreEquiv]

theorem primeCharacter_eq_one (z : ZMod q) : primeCharacter q z = 1 ↔ z = 0 := by
  constructor
  · intro hz
    have hd : q ∣ z.val := (root_primitive q).pow_eq_one_iff_dvd z.val |>.mp hz
    have hv : z.val = 0 := Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt z)
    exact ZMod.val_injective q (by simpa using hv)
  · rintro rfl
    exact (primeCharacter q).map_zero_eq_one

theorem theta_injective : Function.Injective (theta q) := by
  apply (theta q).ker_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro c hc
  have he := congrArg (fun z : ℂˣ => (z : ℂ)) hc
  rw [theta_apply] at he
  have hz : c.val.scalar = 0 := (primeCharacter_eq_one q _).mp he
  change c = 1
  apply Subtype.ext
  exact Heisenberg.ext c.property hz

theorem theta_invariant (a : Heisenberg q) (c : central q) :
    theta q (conjugationAction (central q) a c) = theta q c := by
  have hc : conjugationAction (central q) a c = c := by
    apply Subtype.ext
    change a * (c : Heisenberg q) * a⁻¹ = c
    rw [central_commutes, mul_assoc, mul_inv_cancel, mul_one]
  rw [hc]

theorem theta_radical (hq : Admissible q) (a : Heisenberg q) (ha : a ∉ central q) :
    ∃ b : Heisenberg q, theta q ⟨⁅a, b⁆, commutator_mem q a b⟩ ≠ 1 := by
  obtain ⟨v, hv⟩ := symplectic_pair_one q a.vector ha
  refine ⟨lift q v, ?_⟩
  intro h
  have hc := congrArg (fun z : ℂˣ => (z : ℂ)) h
  rw [theta_apply] at hc
  change primeCharacter q (⁅a, lift q v⁆).scalar = 1 at hc
  rw [commutator_formula q hq] at hc
  change primeCharacter q (symplectic q a.vector v) = 1 at hc
  rw [hv, primeCharacter_one] at hc
  exact (root_primitive q).ne_one (Fact.out : q.Prime).one_lt hc

def heisenbergCharacter (hq : Admissible q) : Irr (Heisenberg q) :=
  FiniteHeisenbergCharacterR2.character (central q) (theta q) (theta_invariant q)
    (commutator_mem q) (theta_radical q hq)

theorem heisenbergCharacter_degree (hq : Admissible q) :
    (heisenbergCharacter q hq).degree = q ^ 3 := by
  have h := FiniteHeisenbergCharacterR2.character_degree_sq (central q) (theta q)
    (theta_invariant q) (commutator_mem q) (theta_radical q hq)
  change (heisenbergCharacter q hq).degree ^ 2 = (central q).index at h
  rw [central_index] at h
  have hp : (q ^ 3) ^ 2 = q ^ 6 := by ring
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) (h.trans hp.symm)

theorem heisenbergCharacter_on_central (hq : Admissible q) (c : central q) :
    heisenbergCharacter q hq c = (q ^ 3 : ℂ) * primeCharacter q c.val.scalar := by
  have h := FiniteHeisenbergCharacterR2.character_on_normal (central q) (theta q)
    (theta_invariant q) (commutator_mem q) (theta_radical q hq) c
  change heisenbergCharacter q hq c = ((heisenbergCharacter q hq).degree : ℂ) * _ at h
  simpa only [heisenbergCharacter_degree, Nat.cast_pow, theta_apply] using h

theorem heisenbergCharacter_off_central (hq : Admissible q) (a : Heisenberg q)
    (ha : a ∉ central q) : heisenbergCharacter q hq a = 0 :=
  FiniteHeisenbergCharacterR2.character_off_normal (central q) (theta q)
    (theta_invariant q) (commutator_mem q) (theta_radical q hq) a ha

theorem heisenbergCharacter_unitary (hq : Admissible q) (g : GU3 q) (a : Heisenberg q) :
    heisenbergCharacter q hq (unitaryAction q g a) = heisenbergCharacter q hq a := by
  by_cases ha : a ∈ central q
  · rw [heisenbergCharacter_on_central q hq
      ⟨unitaryAction q g a, (unitaryAction_mem_central q g a).mpr ha⟩,
      heisenbergCharacter_on_central q hq ⟨a, ha⟩]
    rfl
  · rw [heisenbergCharacter_off_central q hq a ha,
      heisenbergCharacter_off_central q hq _ ((unitaryAction_mem_central q g a).not.mpr ha)]

abbrev RepresentationSpace (hq : Admissible q) :=
  Fin (heisenbergCharacter q hq).realization.dimension → ℂ

abbrev heisenbergRepresentation (hq : Admissible q) :
    Representation ℂ (Heisenberg q) (RepresentationSpace q hq) :=
  (heisenbergCharacter q hq).realization.representation

theorem heisenbergRepresentation_centre (hq : Admissible q) (z : ZMod q) :
    heisenbergRepresentation q hq (centre q (Multiplicative.ofAdd z)) =
      primeCharacter q z • (1 : Module.End ℂ (RepresentationSpace q hq)) := by
  let χ := heisenbergCharacter q hq
  letI : Representation.IsIrreducible χ.realization.representation := χ.realization.irreducible
  have hχ := (FiniteHeisenbergCharacterR2.liesAbove_iff (central q) (theta q) χ).mp
    (FiniteHeisenbergCharacterR2.character_liesAbove (central q) (theta q)
      (theta_invariant q) (commutator_mem q) (theta_radical q hq))
  have h := InvariantLinearConstituentR2.scalar_of_above (central q) (theta q)
    χ.realization.representation (theta_invariant q) hχ
    ⟨centre q (Multiplicative.ofAdd z), rfl⟩
  simpa only [theta_apply, centre, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] using h

theorem heisenbergRepresentation_lift_mul (hq : Admissible q) (v w : Space q) :
    heisenbergRepresentation q hq (lift q v) * heisenbergRepresentation q hq (lift q w) =
      primeCharacter q ((2 : ZMod q)⁻¹ * symplectic q v w) •
        heisenbergRepresentation q hq (lift q (v + w)) := by
  rw [← map_mul, lift_mul, map_mul, heisenbergRepresentation_centre]
  simp only [smul_mul_assoc, one_mul, div_eq_mul_inv, mul_comm]

theorem heisenbergRepresentation_lift_trace (hq : Admissible q) (v : Space q) :
    LinearMap.trace ℂ (RepresentationSpace q hq) (heisenbergRepresentation q hq (lift q v)) =
      if v = 0 then (q ^ 3 : ℂ) else 0 := by
  change (heisenbergCharacter q hq).realization.character (lift q v) = _
  rw [Irr.realization_character]
  by_cases hv : v = 0
  · subst v
    rw [if_pos rfl, heisenbergCharacter_on_central q hq ⟨lift q 0, rfl⟩]
    simp [lift]
  · rw [if_neg hv]
    exact heisenbergCharacter_off_central q hq _ hv

end Feit.ConductorWidthWeil
