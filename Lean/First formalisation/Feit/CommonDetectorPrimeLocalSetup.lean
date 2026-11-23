import Feit.CommonDetectorCoefficientField
import Feit.PrimeLocalSplittingExistence
import Feit.StableIntegralLattice

/-! Construct the actual local coefficient data for a common-field detector.
Only the maximal prime and its arithmetic properties are stored. The residue
closure, its compatible root inverse, and the stable lattice of the same
ambient representation are constructed from that prime and the common field.
No basic-set, inertia, coefficient or unramifiedness conclusion is stored. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Feit.CommonDetectorCoefficientField

open NumberField NumberFieldModularSystem

variable {A N I : Type} [Group A] [Finite A] [Group N] [Finite N] [Fintype I]
  {X : Irr A} {χ : I → Irr N} (D : CommonDetectorCoefficientField X χ)
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- A chosen actual maximal prime of the common field above the given rational
prime. This record contains arithmetic coefficient data only. -/
structure PrimeLocalSetup where
  prime : Ideal (𝓞 D.normalFamily.field)
  maximal : prime.IsMaximal
  liesOver : prime.LiesOver (Ideal.span {(ℓ : ℤ)})

namespace PrimeLocalSetup

variable {D ℓ} (Q : PrimeLocalSetup D ℓ)

instance prime_isMaximal : Q.prime.IsMaximal := Q.maximal
instance prime_liesOver : Q.prime.LiesOver (Ideal.span {(ℓ : ℤ)}) := Q.liesOver

/-- The actual algebraic closure of the residue field of the chosen prime. -/
abbrev splittingField := splittingResidueField Q.prime

instance residue_finite : Finite (residueField D.normalFamily.field Q.prime) :=
  finite_of_liesOver D.normalFamily.field Q.prime (Fact.out : ℓ.Prime)

instance residue_characteristic : CharP (residueField D.normalFamily.field Q.prime) ℓ :=
  characteristic_of_liesOver D.normalFamily.field Q.prime (Fact.out : ℓ.Prime)

instance splitting_characteristic : CharP Q.splittingField ℓ :=
  splittingResidue_characteristic Q.prime (Fact.out : ℓ.Prime)

omit [Finite A] [Finite N] [Fintype I] in
/-- The actual localization and residue field form a DVR modular system. -/
theorem system : DVRModularSystem (localRing D.normalFamily.field Q.prime)
    D.normalFamily.field (residueField D.normalFamily.field Q.prime) :=
  systemOfLiesOver D.normalFamily.field Q.prime (Fact.out : ℓ.Prime)

omit [Finite A] [Fintype I] in
/-- The inverse of actual reduction on the normal group's regular roots.
The common-field index contains its cardinality by construction. -/
theorem normalRootLift : CompatibleResidueRootLift
    (localRing D.normalFamily.field Q.prime) Q.splittingField
    (primeRegularExponent ℓ N) := by
  let : NeZero D.normalFamily.index := ⟨D.normalFamily.index_pos.ne'⟩
  exact compatiblePrimeRegularRootLift (m := D.normalFamily.index)
    Q.prime N (Fact.out : ℓ.Prime) D.normal_card_dvd

omit [Finite N] [Fintype I] in
/-- The same coefficient field also supplies the ambient regular-root inverse. -/
theorem ambientRootLift : CompatibleResidueRootLift
    (localRing D.normalFamily.field Q.prime) Q.splittingField
    (primeRegularExponent ℓ A) := by
  let : NeZero D.normalFamily.index := ⟨D.normalFamily.index_pos.ne'⟩
  exact compatiblePrimeRegularRootLift (m := D.normalFamily.index)
    Q.prime A (Fact.out : ℓ.Prime) D.ambient_card_dvd

/-- The finite orbit span of a basis is a stable integral lattice of the
same common-field representation affording the prescribed X. -/
def ambientLattice : StableIntegralLattice
    (localRing D.normalFamily.field Q.prime) D.ambientRepresentation :=
  stableIntegralLattice (localRing D.normalFamily.field Q.prime)
    D.ambientRepresentation

end PrimeLocalSetup

omit [Finite A] [Finite N] [Fintype I] in
theorem primeLocalSetup_nonempty : Nonempty (PrimeLocalSetup D ℓ) := by
  obtain ⟨P, hP, hPo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 D.normalFamily.field) (Ideal.span {(ℓ : ℤ)})
  exact ⟨⟨P, hP, hPo⟩⟩

/-- Select the arithmetic coefficient data from its proved existence. -/
def primeLocalSetup : PrimeLocalSetup D ℓ :=
  Classical.choice (primeLocalSetup_nonempty D ℓ)

/-- Starting with the actual prescribed character and normal family, the
published realization input constructs the common field and its local data. -/
def choosePrimeLocalSetup (X : Irr A) (χ : I → Irr N)
    (hA : BrauerRealisationInput A) (hN : BrauerRealisationInput N) :
    PrimeLocalSetup (choose X χ hA hN) ℓ :=
  primeLocalSetup (choose X χ hA hN) ℓ

end Feit.CommonDetectorCoefficientField
