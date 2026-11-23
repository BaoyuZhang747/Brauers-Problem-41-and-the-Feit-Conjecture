import Feit.OddAffineTorsor
import Feit.UniqueSelectedIrrR2
import Feit.E6FaithfulOddLowerR54

/-! Original EF23 constituent-torsor consequences. The actual regular C3
orbit and its domain/coefficient transport maps are explicit original data.
Existing odd-torsor selection proves the unique duality point; translation
covariance extends its fixedness to EVERY constituent. Existing Brauer
fixed-field descent and the actual faithful cubic central character then
give the same characters' exact fields. No field bound or field-generator
invariance outcome is an input. Actual Jordan/orbit population is separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6FaithfulOrbitFieldsR54

variable {D T : Type*} [CommGroup D] [Finite D] [Torsor D T]

/-- The commuting operation fixes the selected inversion point and then
every translate in the SAME actual three-element torsor. -/
theorem commuting_map_identity (hcard : Nat.card D = 3)
    (iota : T → T) (hiota : OddAffineTorsor.IsAffineInversion (G := D) iota)
    (s : T → T) (hs : Function.Commute iota s)
    (htranslate : ∀ (d : D) t, s (d • t) = d • s t) : ∀ t, s t = t := by
  have hodd : Odd (Nat.card D) := by rw [hcard]; decide
  obtain ⟨t0,ht0,_⟩ := OddAffineTorsor.exists_unique_fixed hodd iota hiota
  have hs0 := OddAffineTorsor.commuting_map_fixes hodd iota hiota t0 ht0 s hs
  intro t
  have ht : (t /ₛ t0) • t0 = t := sdiv_smul t t0
  rw [← ht, htranslate, hs0]

variable {N : Type*} [Group N] [Finite N]
  (rho : T → OrdinaryIrreducibleCharacter N)

theorem domain_values_fixed (hcard : Nat.card D = 3)
    (iota : T → T) (hiota : OddAffineTorsor.IsAffineInversion (G := D) iota)
    (phi : MulAut N) (s : T → T) (hs : Function.Commute iota s)
    (htranslate : ∀ (d : D) t, s (d • t) = d • s t)
    (htrace : ∀ t n, (rho (s t)).character n = (rho t).character (phi n)) :
    ∀ t n, (rho t).character (phi n) = (rho t).character n := by
  intro t n
  rw [← htrace, commuting_map_identity hcard iota hiota s hs htranslate t]

/-- Select the original gamma/complex-conjugation duality point. The raw
trace equation identifies iota with the actual combined operation. -/
theorem exists_unique_duality (hcard : Nat.card D = 3)
    (iota : T → T) (hiota : OddAffineTorsor.IsAffineInversion (G := D) iota)
    (gamma : MulAut N)
    (htrace : ∀ t n, (rho (iota t)).character (gamma n) = star ((rho t).character n)) :
    ∃! t, iota t = t ∧
      ∀ n, (rho t).character (gamma n) = star ((rho t).character n) := by
  have hodd : Odd (Nat.card D) := by rw [hcard]; decide
  obtain ⟨t,ht,hu⟩ := OddAffineTorsor.exists_unique_fixed hodd iota hiota
  refine ⟨t,⟨ht,?_⟩,?_⟩
  · intro n
    simpa only [ht] using htrace t n
  · intro y hy
    exact hu y hy.1

/-- Exact cubic value field of EVERY actual constituent, using only raw
coefficient transport and the same faithful centre character. -/
theorem fields_eq_cubic [IsCyclic (Subgroup.center N)]
    (hcard : Nat.card D = 3) (hcenter : Nat.card (Subgroup.center N) = 3)
    (hfaithful : ∀ t, Function.Injective (rho t).centralCharacter)
    (iota : T → T) (hiota : OddAffineTorsor.IsAffineInversion (G := D) iota)
    (hB : BrauerRealisationInput N)
    (hK : cyclotomicField 3 ≤ cyclotomicClosure)
    (s : (IntermediateField.restrict hK).fixingSubgroup → T → T)
    (hcommute : ∀ sigma, Function.Commute iota (s sigma))
    (htranslate : ∀ sigma (d : D) t, s sigma (d • t) = d • s sigma t)
    (htrace : ∀ sigma t, Irr.galoisConjugate hB sigma.val (Irr.ofOrdinary (rho t)) =
      Irr.ofOrdinary (rho (s sigma t))) :
    ∀ t, (rho t).field = cyclotomicField 3 := by
  letI : FiniteDimensional ℚ (cyclotomicField 3) := cyclotomicField_finiteDimensional 3
  letI : CommGroup (Subgroup.center N) :=
    { (inferInstance : Group (Subgroup.center N)) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property (a : N)) }
  intro t
  apply le_antisymm
  · apply (Irr.field_le_iff_galois_fixed_numberField_r2 hB
      (Irr.ofOrdinary (rho t)) (cyclotomicField 3) hK).mpr
    intro sigma
    rw [htrace, commuting_map_identity hcard iota hiota (s sigma)
      (hcommute sigma) (htranslate sigma) t]
  · have hcentral : characterField (fun z : Subgroup.center N =>
        ((rho t).centralCharacter z : ℂ)) ≤ (rho t).field :=
      characterField_le_iff.mpr ((rho t).centralCharacter_mem_field)
    rw [FaithfulCyclicCharacterExtensionR12.faithful_field
      (rho t).centralCharacter (hfaithful t), hcenter] at hcentral
    exact hcentral

end Feit.E6FaithfulOrbitFieldsR54
