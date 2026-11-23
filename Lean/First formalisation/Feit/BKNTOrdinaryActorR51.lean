import Feit.BKNTInductiveCondition
import Feit.ComponentSourceCondition

/-! The actual ordinary actor in `red:bknt-implies-source`.
The character stabilizer is not replaced by the Galois-orbit stabilizer.
Intravariance supplies the inner factor, and the second factor fixes the
same upper and lower characters by the certificate's joint-stabilizer law.
No matched-pair or source-condition conclusion is assumed here. -/

noncomputable section
namespace Feit.BKNTOrdinaryActorR51
open BKNT

universe u
variable {X : Type u} [Group X] [Finite X]

theorem autJointFix_one_iff (χ : OrdinaryIrreducibleCharacter X) (a : MulAut X) :
    AutJointFix χ a 1 ↔ a ∈ χ.automorphismStabilizer := by
  constructor
  · intro h x
    exact congrArg (fun z : cyclotomicClosure => (z : ℂ)) (h x)
  · intro h x
    apply Subtype.ext
    exact h x

def ordinaryAutomorphisms (χ : OrdinaryIrreducibleCharacter X) (U : Subgroup X) :
    Subgroup (MulAut X) := subgroupAutomorphisms U ⊓ χ.automorphismStabilizer

theorem ordinary_le_orbit (χ : OrdinaryIrreducibleCharacter X) (U : Subgroup X) :
    ordinaryAutomorphisms χ U ≤ orbitAutomorphisms χ U := by
  intro a ha
  exact ⟨ha.1, 1, (autJointFix_one_iff χ a).mpr ha.2⟩

/-- Intravariance is used at its original geometric scope. -/
theorem subgroup_factor (χ : OrdinaryIrreducibleCharacter X)
    (C : InductiveCharacterCertificate χ) (a : MulAut X) :
    ∃ x : X, ∃ b : subgroupAutomorphisms C.subgroup, a = MulAut.conj x * b.val := by
  obtain ⟨x, hx⟩ := C.intravariant a
  let b : MulAut X := (MulAut.conj x)⁻¹ * a
  have hb : b ∈ subgroupAutomorphisms C.subgroup := by
    intro y
    have he : a y ∈ C.subgroup.map a.toMonoidHom ↔
        a y ∈ C.subgroup.map (MulAut.conj x).toMonoidHom := by rw [hx]
    simp only [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply] at he
    exact he.symm
  refine ⟨x, ⟨b, hb⟩, ?_⟩
  dsimp [b]
  rw [mul_inv_cancel_left]

/-- The inner correction preserves the upper character, so the remaining
factor belongs to the ordinary stabilizer, not merely its Galois orbit. -/
theorem ordinary_factor (χ : OrdinaryIrreducibleCharacter X)
    (C : InductiveCharacterCertificate χ) (a : χ.automorphismStabilizer) :
    ∃ x : X, ∃ b : ordinaryAutomorphisms χ C.subgroup,
      a.val = MulAut.conj x * b.val := by
  obtain ⟨x, b, he⟩ := subgroup_factor χ C a.val
  have hb : b.val ∈ χ.automorphismStabilizer := by
    intro y
    have h := a.property y
    rw [he] at h
    change χ.character (x * b.val y * x⁻¹) = χ.character y at h
    rw [χ.character_conj] at h
    exact h
  exact ⟨x, ⟨b.val, b.property, hb⟩, he⟩

/-- This same ordinary factor fixes the prescribed certificate character. -/
theorem ordinary_fixes_lower (χ : OrdinaryIrreducibleCharacter X)
    (C : InductiveCharacterCertificate χ)
    (b : ordinaryAutomorphisms χ C.subgroup) :
    restrictedAutomorphism C.subgroup ⟨b.val, b.property.1⟩ ∈
      C.character.automorphismStabilizer := by
  apply (autJointFix_one_iff C.character _).mp
  apply (C.stabilizers ⟨b.val, b.property.1⟩ 1).mp
  exact (autJointFix_one_iff χ b.val).mpr b.property.2

/-- Equality of the two literal coefficient fixers follows directly from
the identity-automorphism instance of the original joint stabilizers. -/
theorem fixes_fields_iff (χ : OrdinaryIrreducibleCharacter X)
    (C : InductiveCharacterCertificate χ) (σ : Galois) :
    FixesFieldInCyclotomicClosure χ.field σ ↔
      FixesFieldInCyclotomicClosure C.character.field σ := by
  rw [χ.fixes_field_iff_fixes_closureCharacter,
    C.character.fixes_field_iff_fixes_closureCharacter]
  exact C.stabilizers 1 σ

end Feit.BKNTOrdinaryActorR51

run_cmd do
  for n in [``Feit.BKNTOrdinaryActorR51.autJointFix_one_iff,
      ``Feit.BKNTOrdinaryActorR51.ordinary_le_orbit,
      ``Feit.BKNTOrdinaryActorR51.subgroup_factor,
      ``Feit.BKNTOrdinaryActorR51.ordinary_factor,
      ``Feit.BKNTOrdinaryActorR51.ordinary_fixes_lower,
      ``Feit.BKNTOrdinaryActorR51.fixes_fields_iff] do
    match ← Lean.getConstInfo n with
    | .thmInfo _ => Lean.logInfo m!"FEIT_EXPORT {n}"
    | _ => throwError "Not a theorem: {n}"
