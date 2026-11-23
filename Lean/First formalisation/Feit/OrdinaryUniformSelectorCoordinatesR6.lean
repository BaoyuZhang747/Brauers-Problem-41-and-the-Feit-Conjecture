import Feit.OrdinarySelectorCoordinateTransportR6
import Feit.OrdinaryUniformTorusLabelR6
import Feit.StandardLinearCharacterCoordinatesR3

/-! The literal uniform strings k*a,...,k have exactly the rank of the
uniform scalar-coset label. Their actual U1, eta and normalizer-character
stabilizer are transported to the same standard SL/SU group as the canonical
character. The beta below is selected directly inside that very character.
Only its original eta restriction multiplicity one is assumed. Properness,
center containment, normalized central restriction and the general selected
field bounds are derived; no matched-pair or individual upper field is assumed.
Source: uniform_staircases.tex 128--143, with field bounds at 146--151. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.OrdinaryUniformSelectorCoordinatesR6
open CenteredUnipotentCharacterValuesR2 OrdinaryUniformTorusLabelR6
open SelectorStabilizerGeometryR2 OrdinaryUniformSelectorGeometryR6

theorem sum_lengths_rank (k a : ℕ) :
    (∑ i, uniformLengths k a i) = rank k a := by
  rw [rank, StaircaseInductionRestrictionR3.staircase_card,
    StaircaseInductionRestrictionR3.dimension, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [uniformLengths, one_mul]

section Linear
variable (K : Type) [Field K] [Finite K] (k a : ℕ)

def linearEquiv : SourceLinearStaircaseIsotypicR3.Ambient K (uniformLengths k a) ≃*
    Matrix.SpecialLinearGroup (Fin (rank k a)) K :=
  StandardLinearCharacterCoordinatesR3.specialEquiv K (uniformLengths k a)
    (rank k a) (sum_lengths_rank k a)

def linearUpper : Subgroup (Matrix.SpecialLinearGroup (Fin (rank k a)) K) :=
  OrdinarySelectorCoordinateTransportR6.upper (linearEquiv K k a)
    (SourceLinearStaircaseIsotypicR3.upper K (uniformLengths k a))

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def linearEta : Irr (linearUpper K k a) :=
  OrdinarySelectorCoordinateTransportR6.eta (linearEquiv K k a)
    (SourceLinearStaircaseIsotypicR3.upper K (uniformLengths k a))
    (SourceLinearStaircaseIsotypicR3.eta K (uniformLengths k a) p)

abbrev linearLower := originalLower (linearUpper K k a) (linearEta K k a p)

theorem linear_eta_field (hk : 2 ≤ k) (ha : 1 ≤ a) :
    (linearEta K k a p).field = cyclotomicField p := by
  exact (OrdinarySelectorCoordinateTransportR6.eta_field (linearEquiv K k a) _ _).trans
    (SourceLinearStaircaseIsotypicR3.eta_field K (uniformLengths k a) p
      (uniform_nontrivial k a hk ha))

theorem linear_geometry (hk : 2 ≤ k) (ha : 1 ≤ a) :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a)) K) ≤
        linearLower K k a p ∧ linearLower K k a p < ⊤ :=
  ⟨center_le_originalLower _ _,
    OrdinarySelectorCoordinateTransportR6.lower_lt_top (linearEquiv K k a) _ _
      (linear_uniform_geometry k a hk ha K p).2⟩

variable (χ : Irr (Matrix.SpecialLinearGroup (Fin (rank k a)) K))

theorem linear_restriction_pairing :
    characterInnerProduct
      (SourceLinearStaircaseIsotypicR3.eta K (uniformLengths k a) p :
        SourceLinearStaircaseIsotypicR3.upper K (uniformLengths k a) → ℂ)
      (fun u => VirtualFiberProduct.pullbackIrr (linearEquiv K k a) χ u.val) =
    characterInnerProduct (linearEta K k a p : linearUpper K k a → ℂ)
      ((χ : _ → ℂ) ∘ (linearUpper K k a).subtype) :=
  OrdinarySelectorCoordinateTransportR6.restriction_pairing (linearEquiv K k a) _ _ χ

variable (hmult : characterInnerProduct (linearEta K k a p : linearUpper K k a → ℂ)
  ((χ : _ → ℂ) ∘ (linearUpper K k a).subtype) = 1)

include hmult in
theorem linear_realization_multiplicity :
    characterInnerProduct (linearEta K k a p : linearUpper K k a → ℂ)
      (χ.realization.representation.character ∘ (linearUpper K k a).subtype) = 1 := by
  have hχ : χ.realization.representation.character = (χ : _ → ℂ) := χ.realization_character
  rw [hχ]
  exact hmult

def linearBeta : Irr (linearLower K k a p) :=
  SourceSelectorCoverR2.beta χ.realization.representation (linearUpper K k a)
    (linearEta K k a p) (linear_realization_multiplicity K k a p χ hmult)

theorem linear_selected_geometry (hk : 2 ≤ k) (ha : 1 ≤ a) :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a)) K) ≤
        linearLower K k a p ∧ linearLower K k a p < ⊤ ∧
      ∀ z : Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a)) K),
        linearBeta K k a p χ hmult (centerInclusion _ _ z) /
          linearBeta K k a p χ hmult 1 = χ z.val / χ 1 :=
  ⟨(linear_geometry K k a p hk ha).1, (linear_geometry K k a p hk ha).2,
    fun z => beta_normalized_center _ _ χ
      (linear_realization_multiplicity K k a p χ hmult) z⟩

theorem linear_beta_field_bounds (hk : 2 ≤ k) (ha : 1 ≤ a) :
    cyclotomicField p ≤ (linearBeta K k a p χ hmult).field ∧
      (linearBeta K k a p χ hmult).field ≤ χ.field ⊔ cyclotomicField p := by
  have hb := SourceSelectorCoverR2.beta_field_bounds χ.realization.representation
    (linearUpper K k a) (linearEta K k a p)
    (linear_realization_multiplicity K k a p χ hmult)
  change (linearEta K k a p).field ≤ (linearBeta K k a p χ hmult).field ∧
    (linearBeta K k a p χ hmult).field ≤
      characterField χ.realization.representation.character ⊔ (linearEta K k a p).field at hb
  have hχ : χ.realization.representation.character = (χ : _ → ℂ) := χ.realization_character
  rw [hχ, linear_eta_field K k a p hk ha] at hb
  exact hb
end Linear

section Unitary
open CenteredStandardSpecialUnitaryR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (k a : ℕ)

local instance (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def unitaryEquiv : StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad
    (uniformLengths k a) ≃* standardSU F K hquad (rank k a) := by
  unfold StandardUnitaryStaircaseIsotypicR3.Ambient
  rw [sum_lengths_rank]

def unitaryUpper : Subgroup (standardSU F K hquad (rank k a)) :=
  OrdinarySelectorCoordinateTransportR6.upper (unitaryEquiv F K hquad k a)
    (StandardUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a))

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def unitaryEta : Irr (unitaryUpper F K hquad k a) :=
  OrdinarySelectorCoordinateTransportR6.eta (unitaryEquiv F K hquad k a)
    (StandardUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a))
    (StandardUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p)

abbrev unitaryLower := originalLower (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p)

theorem unitary_eta_field (hk : 2 ≤ k) (ha : 1 ≤ a) :
    (unitaryEta F K hquad k a p).field = cyclotomicField p := by
  exact (OrdinarySelectorCoordinateTransportR6.eta_field (unitaryEquiv F K hquad k a) _ _).trans
    (StandardUnitaryStaircaseIsotypicR3.eta_field F K hquad (uniformLengths k a) p
      (uniform_nontrivial k a hk ha))

theorem unitary_geometry (hk : 2 ≤ k) (ha : 1 ≤ a) :
    Subgroup.center (standardSU F K hquad (rank k a)) ≤ unitaryLower F K hquad k a p ∧
      unitaryLower F K hquad k a p < ⊤ :=
  ⟨center_le_originalLower _ _,
    OrdinarySelectorCoordinateTransportR6.lower_lt_top (unitaryEquiv F K hquad k a) _ _
      (unitary_uniform_geometry k a hk ha F K hquad p).2⟩

variable (χ : Irr (standardSU F K hquad (rank k a)))

theorem unitary_restriction_pairing :
    characterInnerProduct
      (StandardUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p :
        StandardUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a) → ℂ)
      (fun u => VirtualFiberProduct.pullbackIrr (unitaryEquiv F K hquad k a) χ u.val) =
    characterInnerProduct
      (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
      ((χ : _ → ℂ) ∘ (unitaryUpper F K hquad k a).subtype) :=
  OrdinarySelectorCoordinateTransportR6.restriction_pairing (unitaryEquiv F K hquad k a) _ _ χ

variable (hmult : characterInnerProduct
  (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
  ((χ : _ → ℂ) ∘ (unitaryUpper F K hquad k a).subtype) = 1)

include hmult in
theorem unitary_realization_multiplicity :
    characterInnerProduct
      (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
      (χ.realization.representation.character ∘ (unitaryUpper F K hquad k a).subtype) = 1 := by
  have hχ : χ.realization.representation.character = (χ : _ → ℂ) := χ.realization_character
  rw [hχ]
  exact hmult

def unitaryBeta : Irr (unitaryLower F K hquad k a p) :=
  SourceSelectorCoverR2.beta χ.realization.representation (unitaryUpper F K hquad k a)
    (unitaryEta F K hquad k a p) (unitary_realization_multiplicity F K hquad k a p χ hmult)

theorem unitary_selected_geometry (hk : 2 ≤ k) (ha : 1 ≤ a) :
    Subgroup.center (standardSU F K hquad (rank k a)) ≤ unitaryLower F K hquad k a p ∧
      unitaryLower F K hquad k a p < ⊤ ∧
      ∀ z : Subgroup.center (standardSU F K hquad (rank k a)),
        unitaryBeta F K hquad k a p χ hmult (centerInclusion _ _ z) /
          unitaryBeta F K hquad k a p χ hmult 1 = χ z.val / χ 1 :=
  ⟨(unitary_geometry F K hquad k a p hk ha).1, (unitary_geometry F K hquad k a p hk ha).2,
    fun z => beta_normalized_center _ _ χ
      (unitary_realization_multiplicity F K hquad k a p χ hmult) z⟩

theorem unitary_beta_field_bounds (hk : 2 ≤ k) (ha : 1 ≤ a) :
    cyclotomicField p ≤ (unitaryBeta F K hquad k a p χ hmult).field ∧
      (unitaryBeta F K hquad k a p χ hmult).field ≤ χ.field ⊔ cyclotomicField p := by
  have hb := SourceSelectorCoverR2.beta_field_bounds χ.realization.representation
    (unitaryUpper F K hquad k a) (unitaryEta F K hquad k a p)
    (unitary_realization_multiplicity F K hquad k a p χ hmult)
  change (unitaryEta F K hquad k a p).field ≤ (unitaryBeta F K hquad k a p χ hmult).field ∧
    (unitaryBeta F K hquad k a p χ hmult).field ≤
      characterField χ.realization.representation.character ⊔
        (unitaryEta F K hquad k a p).field at hb
  have hχ : χ.realization.representation.character = (χ : _ → ℂ) := χ.realization_character
  rw [hχ, unitary_eta_field F K hquad k a p hk ha] at hb
  exact hb
end Unitary
end Feit.OrdinaryUniformSelectorCoordinatesR6
