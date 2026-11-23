import Feit.TensorCentralInvariance
import Feit.CyclicLiftGeometryR14
import Feit.E6TwistedAntiLowerFieldR54
import Feit.FaithfulCyclicCharacterExtensionR12

/-! The literal faithful E6 odd-order lower line. Invariance of the SAME
character and faithfulness of its central character force the field actor
to fix the centre. Existing cyclic-carrier extension then constructs the
line with generator value one. No lower line or field outcome is assumed.
Actual centre order, faithful central character and actor invariance remain
internal original data; the later odd-duality upper is a separate join. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6FaithfulOddLowerR54
open CyclicAutomorphismAmbient CyclicNormCarrier

variable {N : Type*} [Group N] [Finite N]
  (phi : MulAut N) (rho : OrdinaryIrreducibleCharacter N)

/-- The actor fixes the actual centre, derived from the same faithful scalar. -/
theorem center_fixed (hfaithful : Function.Injective rho.centralCharacter)
    (hinv : ∀ n, rho.character (phi n) = rho.character n)
    (z : Subgroup.center N) : phi (z : N) = z := by
  exact congrArg Subtype.val (hfaithful
    (rho.centralCharacter_invariant_of_character_invariant phi hinv z))

abbrev embeddedCenter : Subgroup (Ambient phi) :=
  CyclicLiftGeometryR14.lower phi (Subgroup.center N)

def centerEquiv : Subgroup.center N ≃* embeddedCenter phi :=
  CyclicLiftGeometryR14.lowerEquiv phi (Subgroup.center N)

def centralLine : embeddedCenter phi →* ℂˣ :=
  rho.centralCharacter.comp (centerEquiv phi).symm.toMonoidHom

theorem centralLine_value (z : Subgroup.center N) :
    centralLine phi rho (centerEquiv phi z) = rho.centralCharacter z := by
  exact congrArg rho.centralCharacter ((centerEquiv phi).symm_apply_apply z)

theorem generator_centralizes
    (hfaithful : Function.Injective rho.centralCharacter)
    (hinv : ∀ n, rho.character (phi n) = rho.character n) :
    (SemidirectProduct.inr (generatorAut phi) : Ambient phi) ∈
      Subgroup.centralizer (embeddedCenter phi : Set (Ambient phi)) := by
  apply Subgroup.mem_centralizer_iff.mpr
  rintro x ⟨z,hz,rfl⟩
  apply SemidirectProduct.ext
  · change z * 1 = 1 * phi z
    rw [mul_one, one_mul, center_fixed phi rho hfaithful hinv ⟨z,hz⟩]
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl,
      SemidirectProduct.right_inr, one_mul, mul_one]

theorem centralLine_field [IsCyclic (Subgroup.center N)]
    (hfaithful : Function.Injective rho.centralCharacter)
    (hcard : Nat.card (Subgroup.center N) = 3) :
    characterField (fun z => (centralLine phi rho z : ℂ)) = cyclotomicField 3 := by
  letI : CommGroup (Subgroup.center N) :=
    { (inferInstance : Group (Subgroup.center N)) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property (a : N)) }
  have he : (fun z => (centralLine phi rho z : ℂ)) =
      (fun z => (rho.centralCharacter z : ℂ)) ∘ (centerEquiv phi).symm := rfl
  rw [he, characterField_comp_eq_of_surjective _ _ (centerEquiv phi).symm.surjective,
    FaithfulCyclicCharacterExtensionR12.faithful_field rho.centralCharacter hfaithful, hcard]

include rho in
/-- The same central line extends to the literal subgroup Z times the actor,
with generator value one and exactly the original cubic value field. -/
theorem exists_central_lower [IsCyclic (Subgroup.center N)]
    (hfaithful : Function.Injective rho.centralCharacter)
    (hinv : ∀ n, rho.character (phi n) = rho.character n)
    (hcard : Nat.card (Subgroup.center N) = 3) :
    let g : Ambient phi := SemidirectProduct.inr (generatorAut phi)
    carrier (embeddedCenter phi) g ⊓ normal phi = embeddedCenter phi ∧
    ∃ Y : carrier (embeddedCenter phi) g →* ℂˣ,
      (∀ z : embeddedCenter phi, Y (Subgroup.inclusion
        (le_carrier (embeddedCenter phi) g) z) = centralLine phi rho z) ∧
      Y (generator (embeddedCenter phi) g) = 1 ∧
      characterField (fun x => (Y x : ℂ)) = cyclotomicField 3 := by
  let g : Ambient phi := SemidirectProduct.inr (generatorAut phi)
  have hc := generator_centralizes phi rho hfaithful hinv
  have hn : g ∈ Subgroup.normalizer (embeddedCenter phi : Set (Ambient phi)) :=
    Subgroup.centralizer_le_normalizer _ hc
  have hp : g ^ period (normal phi) g = 1 := by
    change (SemidirectProduct.inr (generatorAut phi) : Ambient phi) ^
      orderOf (CyclicAutomorphismAmbient.generator phi) = 1
    rw [generator_order, ← map_pow]
    have ha : generatorAut phi ^ orderOf phi = 1 := by
      apply Subtype.ext
      exact pow_orderOf_eq_one phi
    rw [ha, map_one]
  have hpM : g ^ period (normal phi) g ∈ embeddedCenter phi := by
    rw [hp]; exact (embeddedCenter phi).one_mem
  have hi : ∀ z : embeddedCenter phi, ∀ hz : g * (z : Ambient phi) * g⁻¹ ∈ embeddedCenter phi,
      centralLine phi rho ⟨g * (z : Ambient phi) * g⁻¹,hz⟩ = centralLine phi rho z := by
    intro z hz
    apply congrArg (centralLine phi rho)
    apply Subtype.ext
    change g * (z : Ambient phi) * g⁻¹ = (z : Ambient phi)
    have hcomm := Subgroup.mem_centralizer_iff.mp hc (z : Ambient phi) z.property
    rw [← hcomm, mul_assoc, mul_inv_cancel, mul_one]
  have hunit : (⟨g ^ period (normal phi) g,hpM⟩ : embeddedCenter phi) = 1 :=
    Subtype.ext hp
  obtain ⟨hinter,Y,hM,hg⟩ := E7DiagonalNormalizedCarrierLineR38.exists_line
    (normal phi) (embeddedCenter phi) g
    (CyclicLiftGeometryR14.lower_le_normal phi (Subgroup.center N)) hn hpM
    (centralLine phi rho) 1 hi (by rw [one_pow,hunit,map_one])
  exact ⟨hinter,Y,hM,hg,
    (E6TwistedAntiLowerFieldR54.carrier_line_field (embeddedCenter phi) g hn
      (centralLine phi rho) Y hM hg).trans (centralLine_field phi rho hfaithful hcard)⟩

end Feit.E6FaithfulOddLowerR54
