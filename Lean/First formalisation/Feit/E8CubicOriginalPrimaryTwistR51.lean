import Feit.E8CubicPrimaryCorrectionR51
import Feit.CanonicalCyclicExtension
import Feit.CyclicNormExtensionReturns

/-! Original cubic normalization on the actual character-extension fibre.
The prime-to-three unit witnesses are derived from number-field root
exclusion. The single chosen correction is an actual quotient-line twist
of the prescribed extension. Its values on the power subgroup are then
proved to lie in the original field, without dividing character values. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped IsMulCommutative
namespace Feit.E8CubicOriginalPrimaryTwistR51

variable {A : Type*} [Group A] [Finite A]
    (N : Subgroup A) [N.Normal] (theta : Irr N)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hK : K ≤ cyclotomicClosure) (htheta : theta.field ≤ K)
    (hA : BrauerRealisationInput A)

theorem exists_original_primary_twist [IsCyclic (A ⧸ N)]
    (X : CharacterExtensions N theta)
    (hexclude : ∀ p : ℕ, p.Prime → p ∣ Nat.card (A ⧸ N) → p ≠ 3 →
      ∀ z : ℂ, IsPrimitiveRoot z p → z ∉ K) :
    ∃ l : A ⧸ N →* ℂˣ,
      ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
        CyclicNormExtensionReturns.returnLine N theta (l⁻¹ • X) K hK htheta hA sigma ^
          (3 ^ (Nat.card (A ⧸ N)).factorization 3) = 1 := by
  letI : Nonempty (CharacterExtensions N theta) := ⟨X⟩
  letI : CommGroup (A ⧸ N) := IsCyclic.commGroup
  letI : IsMulCommutative (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :=
    cyclotomicClosure_isAbelianGalois.toIsMulCommutative
  letI : CommGroup (IntermediateField.restrict hK).fixingSubgroup :=
    { toGroup := inferInstance
      mul_comm sigma tau := Subtype.ext
        (@mul_comm' (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) _
          cyclotomicClosure_isAbelianGalois.toIsMulCommutative sigma.val tau.val) }
  have hz := CanonicalCyclicExtension.primitiveRoot_isPrimitive (Nat.card (A ⧸ N))
  have hunit : ∀ p : (Nat.card (A ⧸ N)).primeFactors, (p : ℕ) ≠ 3 →
      ∃ tau : (IntermediateField.restrict hK).fixingSubgroup,
        IsUnit (ScalarCocycle.primaryReduction (Nat.card (A ⧸ N)) p
          (CyclotomicPrimaryAction.action (IntermediateField.restrict hK) hz tau :
            ZMod (Nat.card (A ⧸ N))) - 1) := by
    intro p hp3
    have hp := Nat.prime_of_mem_primeFactors p.property
    have hpd := Nat.dvd_of_mem_primeFactors p.property
    have hr := hp.factorization_pos_of_dvd Nat.card_pos.ne' hpd
    obtain ⟨tau, htau⟩ := CyclotomicClosureRootExclusion.exists_unit_reduction_of_conductor
      Nat.card_pos hp hr (Nat.ordProj_dvd (Nat.card (A ⧸ N)) p)
      K (hasCyclotomicConductor_of_finiteDimensional K hK) hz (hexclude p hp hpd hp3)
    exact ⟨tau, htau⟩
  exact E8CubicPrimaryCorrectionR51.exists_three_primary_twist Nat.card_pos.ne'
    (ExtensionGaloisCocycleAction.lineAction N K hK)
    (ExtensionGaloisCocycleAction.extensionAction N theta K hK htheta hA)
    CyclicLineCoordinates.coordinates
    (CyclotomicPrimaryAction.action (IntermediateField.restrict hK) hz)
    (by
      intro sigma l Y
      exact ExtensionGaloisCocycleAction.compatible N theta K hK htheta hA sigma l Y)
    (by
      intro sigma l
      change (CyclicLineCoordinates.coordinates
        (LinearCharacterGalois.coefficient sigma.val l)).toAdd =
        (hz.autToPow ℚ sigma.val : ZMod (Nat.card (A ⧸ N))) *
          (CyclicLineCoordinates.coordinates l).toAdd
      exact CyclicLineCoordinates.coordinates_coefficient hz sigma.val l)
    hunit X

/-- The actual return bound gives the literal value-field input needed by
the phase proof on the same subgroup N<g^M>. -/
theorem values_on_power_subgroup_of_return
    (X : CharacterExtensions N theta) (M : ℕ) (g : A)
    (hreturn : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
      CyclicNormExtensionReturns.returnLine N theta X K hK htheta hA sigma ^ M = 1) :
    ∀ b : (N ⊔ Subgroup.zpowers (g ^ M) : Subgroup A), X (b : A) ∈ K := by
  let B : Subgroup A := N ⊔ Subgroup.zpowers (g ^ M)
  have hf (b : B) : X (b : A) ∈ cyclotomicClosure := by
    rw [← Irr.closureValue_coe X.val (b : A)]
    exact (X.val.closureValue (b : A)).property
  have hfield : characterField (fun b : B => X (b : A)) ≤ K := by
    apply (CanonicalExtensionField.characterField_le_iff_numberField_values_fixed
      (fun b : B => X (b : A)) hf K hK).mpr
    intro sigma b
    let line := CyclicNormExtensionReturns.returnLine N theta X K hK htheta hA sigma
    have hker : B ≤ (line.comp (QuotientGroup.mk' N)).ker := by
      apply sup_le
      · intro a ha
        change line (QuotientGroup.mk' N a) = 1
        have hqa : QuotientGroup.mk' N a = 1 := (QuotientGroup.eq_one_iff _).mpr ha
        rw [hqa, map_one]
      · apply Subgroup.zpowers_le.mpr
        change line (QuotientGroup.mk' N (g ^ M)) = 1
        rw [map_pow, map_pow]
        exact DFunLike.congr_fun (hreturn sigma) (QuotientGroup.mk' N g)
    have hline : line (QuotientGroup.mk' N (b : A)) = 1 := hker b.property
    have he := congrArg (fun Y : CharacterExtensions N theta => Y (b : A))
      (CyclicNormExtensionReturns.returnLine_smul N theta X K hK htheta hA sigma)
    rw [CharacterExtensions.smul_apply, CharacterExtensions.galois_apply] at he
    change (line (QuotientGroup.mk' N (b : A)) : ℂ) * X (b : A) =
      (sigma.val (X.val.closureValue (b : A)) : ℂ) at he
    rw [hline, Units.val_one, one_mul] at he
    have hc : (⟨X (b : A), hf b⟩ : cyclotomicClosure) =
        X.val.closureValue (b : A) := by
      apply Subtype.ext
      exact (Irr.closureValue_coe X.val (b : A)).symm
    rw [hc]
    apply Subtype.ext
    simpa only [Irr.closureValue_coe] using he.symm
  intro b
  exact hfield (mem_characterField (fun b : B => X (b : A)) b)

end Feit.E8CubicOriginalPrimaryTwistR51
