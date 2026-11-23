import Feit.OrdinarySelectorCoordinateTransportR6
import Feit.OrdinaryUnequalLengthsR6
import Feit.StandardLinearCharacterCoordinatesR3

/-! The actual unequal strings have row lengths k*((a-i)+(b-i)). Their
U1, eta and normalizer-character stabilizer are transported to the canonical
SL/SU of rank k*(|delta_a|+|delta_b|). The order b<a is retained and k=1 is
allowed. The beta is selected directly inside the same character; only its
original eta restriction multiplicity is assumed. Source:
unequal_staircases.tex 94--119, 121--165 and 232--247. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators
namespace Feit.OrdinaryUnequalSelectorCoordinatesR6
open OrdinaryUnequalLengthsR6 FiniteSourceTwoColourTorusR6
open SelectorStabilizerGeometryR2 OrdinaryUniformSelectorGeometryR6

section Linear
variable (K : Type) [Field K] [Finite K] (k a b : ℕ) (hab : b < a)

def linearEquiv : SourceLinearStaircaseIsotypicR3.Ambient K (lengths k a b) ≃*
    Matrix.SpecialLinearGroup (Fin (rank k a b)) K :=
  StandardLinearCharacterCoordinatesR3.specialEquiv K (lengths k a b)
    (rank k a b) (sum_lengths_rank k a b hab.le)

def linearUpper : Subgroup (Matrix.SpecialLinearGroup (Fin (rank k a b)) K) :=
  OrdinarySelectorCoordinateTransportR6.upper (linearEquiv K k a b hab)
    (SourceLinearStaircaseIsotypicR3.upper K (lengths k a b))

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

def linearEta : Irr (linearUpper K k a b hab) :=
  OrdinarySelectorCoordinateTransportR6.eta (linearEquiv K k a b hab)
    (SourceLinearStaircaseIsotypicR3.upper K (lengths k a b))
    (SourceLinearStaircaseIsotypicR3.eta K (lengths k a b) p)

abbrev linearLower := originalLower (linearUpper K k a b hab) (linearEta K k a b hab p)

theorem linear_eta_field (hk : 0 < k) (hb : 0 < b) :
    (linearEta K k a b hab p).field = cyclotomicField p := by
  exact (OrdinarySelectorCoordinateTransportR6.eta_field (linearEquiv K k a b hab) _ _).trans
    (SourceLinearStaircaseIsotypicR3.eta_field K (lengths k a b) p
      (nontrivial k a b hk hb hab))

theorem linear_geometry (hk : 0 < k) (hb : 0 < b) :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a b)) K) ≤
        linearLower K k a b hab p ∧ linearLower K k a b hab p < ⊤ :=
  ⟨center_le_originalLower _ _,
    OrdinarySelectorCoordinateTransportR6.lower_lt_top (linearEquiv K k a b hab) _ _
      (linear_lower_lt_top K (lengths k a b) p (nontrivial k a b hk hb hab))⟩

variable (χ : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) K))

theorem linear_restriction_pairing :
    characterInnerProduct
      (SourceLinearStaircaseIsotypicR3.eta K (lengths k a b) p :
        SourceLinearStaircaseIsotypicR3.upper K (lengths k a b) → ℂ)
      (fun u => VirtualFiberProduct.pullbackIrr (linearEquiv K k a b hab) χ u.val) =
    characterInnerProduct (linearEta K k a b hab p : linearUpper K k a b hab → ℂ)
      ((χ : _ → ℂ) ∘ (linearUpper K k a b hab).subtype) :=
  OrdinarySelectorCoordinateTransportR6.restriction_pairing (linearEquiv K k a b hab) _ _ χ

variable (hmult : characterInnerProduct (linearEta K k a b hab p : linearUpper K k a b hab → ℂ)
  ((χ : _ → ℂ) ∘ (linearUpper K k a b hab).subtype) = 1)

include hmult in
theorem linear_realization_multiplicity :
    characterInnerProduct (linearEta K k a b hab p : linearUpper K k a b hab → ℂ)
      (χ.realization.representation.character ∘ (linearUpper K k a b hab).subtype) = 1 := by
  have hχ : χ.realization.representation.character = (χ : _ → ℂ) := χ.realization_character
  rw [hχ]
  exact hmult

def linearBeta : Irr (linearLower K k a b hab p) :=
  SourceSelectorCoverR2.beta χ.realization.representation (linearUpper K k a b hab)
    (linearEta K k a b hab p) (linear_realization_multiplicity K k a b hab p χ hmult)

theorem linear_selected_geometry (hk : 0 < k) (hb : 0 < b) :
    Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a b)) K) ≤
        linearLower K k a b hab p ∧ linearLower K k a b hab p < ⊤ ∧
      ∀ z : Subgroup.center (Matrix.SpecialLinearGroup (Fin (rank k a b)) K),
        linearBeta K k a b hab p χ hmult (centerInclusion _ _ z) /
          linearBeta K k a b hab p χ hmult 1 = χ z.val / χ 1 :=
  ⟨(linear_geometry K k a b hab p hk hb).1, (linear_geometry K k a b hab p hk hb).2,
    fun z => beta_normalized_center _ _ χ
      (linear_realization_multiplicity K k a b hab p χ hmult) z⟩

theorem linear_beta_field_bounds (hk : 0 < k) (hb : 0 < b) :
    cyclotomicField p ≤ (linearBeta K k a b hab p χ hmult).field ∧
      (linearBeta K k a b hab p χ hmult).field ≤ χ.field ⊔ cyclotomicField p := by
  have hbounds := SourceSelectorCoverR2.beta_field_bounds χ.realization.representation
    (linearUpper K k a b hab) (linearEta K k a b hab p)
    (linear_realization_multiplicity K k a b hab p χ hmult)
  change (linearEta K k a b hab p).field ≤ (linearBeta K k a b hab p χ hmult).field ∧
    (linearBeta K k a b hab p χ hmult).field ≤
      characterField χ.realization.representation.character ⊔ (linearEta K k a b hab p).field at hbounds
  have hχ : χ.realization.representation.character = (χ : _ → ℂ) := χ.realization_character
  rw [hχ, linear_eta_field K k a b hab p hk hb] at hbounds
  exact hbounds
end Linear

section Unitary
open CenteredStandardSpecialUnitaryR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (k a b : ℕ) (hab : b < a)

local instance (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def unitaryEquiv : StandardUnitaryStaircaseIsotypicR3.Ambient F K hquad
    (lengths k a b) ≃* standardSU F K hquad (rank k a b) := by
  unfold StandardUnitaryStaircaseIsotypicR3.Ambient
  rw [sum_lengths_rank k a b hab.le]

def unitaryUpper : Subgroup (standardSU F K hquad (rank k a b)) :=
  OrdinarySelectorCoordinateTransportR6.upper (unitaryEquiv F K hquad k a b hab)
    (StandardUnitaryStaircaseIsotypicR3.upper F K hquad (lengths k a b))

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

def unitaryEta : Irr (unitaryUpper F K hquad k a b hab) :=
  OrdinarySelectorCoordinateTransportR6.eta (unitaryEquiv F K hquad k a b hab)
    (StandardUnitaryStaircaseIsotypicR3.upper F K hquad (lengths k a b))
    (StandardUnitaryStaircaseIsotypicR3.eta F K hquad (lengths k a b) p)

abbrev unitaryLower := originalLower (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p)

theorem unitary_eta_field (hk : 0 < k) (hb : 0 < b) :
    (unitaryEta F K hquad k a b hab p).field = cyclotomicField p := by
  exact (OrdinarySelectorCoordinateTransportR6.eta_field (unitaryEquiv F K hquad k a b hab) _ _).trans
    (StandardUnitaryStaircaseIsotypicR3.eta_field F K hquad (lengths k a b) p
      (nontrivial k a b hk hb hab))

theorem unitary_geometry (hk : 0 < k) (hb : 0 < b) :
    Subgroup.center (standardSU F K hquad (rank k a b)) ≤ unitaryLower F K hquad k a b hab p ∧
      unitaryLower F K hquad k a b hab p < ⊤ :=
  ⟨center_le_originalLower _ _,
    OrdinarySelectorCoordinateTransportR6.lower_lt_top (unitaryEquiv F K hquad k a b hab) _ _
      (unitary_lower_lt_top F K hquad (lengths k a b) p (nontrivial k a b hk hb hab))⟩

variable (χ : Irr (standardSU F K hquad (rank k a b)))

theorem unitary_restriction_pairing :
    characterInnerProduct
      (StandardUnitaryStaircaseIsotypicR3.eta F K hquad (lengths k a b) p :
        StandardUnitaryStaircaseIsotypicR3.upper F K hquad (lengths k a b) → ℂ)
      (fun u => VirtualFiberProduct.pullbackIrr (unitaryEquiv F K hquad k a b hab) χ u.val) =
    characterInnerProduct
      (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
      ((χ : _ → ℂ) ∘ (unitaryUpper F K hquad k a b hab).subtype) :=
  OrdinarySelectorCoordinateTransportR6.restriction_pairing (unitaryEquiv F K hquad k a b hab) _ _ χ

variable (hmult : characterInnerProduct
  (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
  ((χ : _ → ℂ) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1)

include hmult in
theorem unitary_realization_multiplicity :
    characterInnerProduct
      (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
      (χ.realization.representation.character ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1 := by
  have hχ : χ.realization.representation.character = (χ : _ → ℂ) := χ.realization_character
  rw [hχ]
  exact hmult

def unitaryBeta : Irr (unitaryLower F K hquad k a b hab p) :=
  SourceSelectorCoverR2.beta χ.realization.representation (unitaryUpper F K hquad k a b hab)
    (unitaryEta F K hquad k a b hab p) (unitary_realization_multiplicity F K hquad k a b hab p χ hmult)

theorem unitary_selected_geometry (hk : 0 < k) (hb : 0 < b) :
    Subgroup.center (standardSU F K hquad (rank k a b)) ≤ unitaryLower F K hquad k a b hab p ∧
      unitaryLower F K hquad k a b hab p < ⊤ ∧
      ∀ z : Subgroup.center (standardSU F K hquad (rank k a b)),
        unitaryBeta F K hquad k a b hab p χ hmult (centerInclusion _ _ z) /
          unitaryBeta F K hquad k a b hab p χ hmult 1 = χ z.val / χ 1 :=
  ⟨(unitary_geometry F K hquad k a b hab p hk hb).1, (unitary_geometry F K hquad k a b hab p hk hb).2,
    fun z => beta_normalized_center _ _ χ
      (unitary_realization_multiplicity F K hquad k a b hab p χ hmult) z⟩

theorem unitary_beta_field_bounds (hk : 0 < k) (hb : 0 < b) :
    cyclotomicField p ≤ (unitaryBeta F K hquad k a b hab p χ hmult).field ∧
      (unitaryBeta F K hquad k a b hab p χ hmult).field ≤ χ.field ⊔ cyclotomicField p := by
  have hbounds := SourceSelectorCoverR2.beta_field_bounds χ.realization.representation
    (unitaryUpper F K hquad k a b hab) (unitaryEta F K hquad k a b hab p)
    (unitary_realization_multiplicity F K hquad k a b hab p χ hmult)
  change (unitaryEta F K hquad k a b hab p).field ≤ (unitaryBeta F K hquad k a b hab p χ hmult).field ∧
    (unitaryBeta F K hquad k a b hab p χ hmult).field ≤
      characterField χ.realization.representation.character ⊔
        (unitaryEta F K hquad k a b hab p).field at hbounds
  have hχ : χ.realization.representation.character = (χ : _ → ℂ) := χ.realization_character
  rw [hχ, unitary_eta_field F K hquad k a b hab p hk hb] at hbounds
  exact hbounds
end Unitary
end Feit.OrdinaryUnequalSelectorCoordinatesR6
