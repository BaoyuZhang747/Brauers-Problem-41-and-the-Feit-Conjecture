import Feit.OrdinarySelectorCoordinateTraceR6
import Feit.OrdinaryUniformSelectorCoordinatesR6

/-! The canonical uniform selected beta has exactly the field of the
original centered beta used in the scalar-value calculation. Both signs
use the same target chi; the unitary proof includes the actual signed-to-
standard Hermitian isometry and the original Heisenberg eta. Multiplicity
transport is proved. No comparison of selected characters or fields is
assumed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
namespace Feit.OrdinaryUniformBetaCoordinatesR6
open OrdinaryUniformSelectorCoordinatesR6 OrdinaryUniformTorusLabelR6
open CenteredUnipotentCharacterValuesR2 SourceSelectorCoverR2

section General
variable {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
  (e : A ≃* B) (U : Subgroup A) (η : Irr U) (V : Subgroup B) (ζ : Irr V)
  (eU : U ≃* V) (hU : ∀ u, (eU u).val = e u.val) (hη : ∀ u, ζ (eU u) = η u)
  (χ : Irr B)
  (hmult : characterInnerProduct (ζ : V → ℂ) ((χ : B → ℂ) ∘ V.subtype) = 1)

include hU hη hmult in
private theorem multiplicity_of_subgroup_equiv :
    characterInnerProduct (η : U → ℂ)
      ((VirtualFiberProduct.pullbackIrr e χ : A → ℂ) ∘ U.subtype) = 1 := by
  have hp := VirtualFiberProduct.pairing_comp_equiv eU (ζ : V → ℂ)
    ((χ : B → ℂ) ∘ V.subtype)
  change characterInnerProduct (fun u : U => ζ (eU u)) (fun u : U => χ (eU u).val) =
    characterInnerProduct (ζ : V → ℂ) ((χ : B → ℂ) ∘ V.subtype) at hp
  simp only [hη, hU] at hp
  change characterInnerProduct (fun u : U => η u)
    (fun u : U => VirtualFiberProduct.pullbackIrr e χ u.val) = 1
  simp only [VirtualFiberProduct.pullbackIrr_apply]
  exact hp.trans hmult

include hU hη in
private theorem field_of_subgroup_equiv
    (ho : characterInnerProduct (η : U → ℂ)
      ((VirtualFiberProduct.pullbackIrr e χ).realization.representation.character ∘ U.subtype) = 1)
    (hn : characterInnerProduct (ζ : V → ℂ)
      (χ.realization.representation.character ∘ V.subtype) = 1) :
    (beta (VirtualFiberProduct.pullbackIrr e χ).realization.representation U η ho).field =
      (beta χ.realization.representation V ζ hn).field := by
  have hV : V = OrdinarySelectorCoordinateTransportR6.upper e U := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu⟩ := eU.surjective ⟨x, hx⟩
      exact ⟨u.val, u.property, (hU u).symm.trans (congrArg Subtype.val hu)⟩
    · rintro ⟨u, hu, rfl⟩
      exact (hU ⟨u, hu⟩) ▸ (eU ⟨u, hu⟩).property
  cases hV
  have heU : eU = OrdinarySelectorCoordinateTransportR6.upperEquiv e U := by
    apply MulEquiv.ext
    intro u
    apply Subtype.ext
    exact hU u
  subst eU
  have hζ : ζ = OrdinarySelectorCoordinateTransportR6.eta e U η := by
    apply Irr.ext
    intro v
    obtain ⟨u, rfl⟩ := (OrdinarySelectorCoordinateTransportR6.upperEquiv e U).surjective v
    rw [hη, OrdinarySelectorCoordinateTransportR6.eta_original]
  subst ζ
  exact OrdinarySelectorCoordinateTraceR6.beta_field_transport e U η χ hn
end General

section Linear
variable (K : Type) [Field K] [Finite K] (k a p : ℕ)
  [Fact p.Prime] [Algebra (ZMod p) K]
  (χ : Irr (Matrix.SpecialLinearGroup (Fin (rank k a)) K))
  (hmult : characterInnerProduct (linearEta K k a p : linearUpper K k a → ℂ)
    ((χ : _ → ℂ) ∘ (linearUpper K k a).subtype) = 1)

include hmult in
theorem linear_multiplicity :
    characterInnerProduct
      (SourceLinearStaircaseIsotypicR3.eta K (uniformLengths k a) p :
        SourceLinearStaircaseIsotypicR3.upper K (uniformLengths k a) → ℂ)
      ((VirtualFiberProduct.pullbackIrr (linearEquiv K k a) χ : _ → ℂ) ∘
        (SourceLinearStaircaseIsotypicR3.upper K (uniformLengths k a)).subtype) = 1 :=
  (linear_restriction_pairing K k a p χ).trans hmult

theorem linear_beta_field :
    (SourceLinearStaircaseIsotypicR3.beta K (uniformLengths k a) p
      (VirtualFiberProduct.pullbackIrr (linearEquiv K k a) χ)
      (linear_multiplicity K k a p χ hmult)).field =
        (linearBeta K k a p χ hmult).field :=
  OrdinarySelectorCoordinateTraceR6.beta_field_transport (linearEquiv K k a) _ _ χ
    (linear_realization_multiplicity K k a p χ hmult)

theorem linear_beta_apply
    (m : SourceLinearStaircaseIsotypicR3.lower K (uniformLengths k a) p) :
    SourceLinearStaircaseIsotypicR3.beta K (uniformLengths k a) p
      (VirtualFiberProduct.pullbackIrr (linearEquiv K k a) χ)
      (linear_multiplicity K k a p χ hmult) m =
        linearBeta K k a p χ hmult
          (OrdinarySelectorCoordinateTransportR6.lowerEquiv (linearEquiv K k a) _ _ m) :=
  OrdinarySelectorCoordinateTraceR6.beta_apply_transport (linearEquiv K k a) _ _ χ
    (linear_realization_multiplicity K k a p χ hmult) m
end Linear

section Unitary
open CenteredStandardSpecialUnitaryR3 UnipotentCharacterCoordinatesR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (k a : ℕ)

local instance : Finite (SourceUnitaryStaircaseIsotypicR3.Ambient F K hquad (uniformLengths k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

def unitaryAmbientEquiv : SourceUnitaryStaircaseIsotypicR3.Ambient F K hquad
    (uniformLengths k a) ≃* standardSU F K hquad (rank k a) :=
  (standardSpecialUnitaryEquiv F K hquad (uniformLengths k a)).trans
    (unitaryEquiv F K hquad k a)

def unitaryUpperEquiv : SourceUnitaryStaircaseIsotypicR3.upper F K hquad
    (uniformLengths k a) ≃* unitaryUpper F K hquad k a :=
  ((specialUnitaryEquiv F K hquad (uniformLengths k a) 1 (by decide)).symm.trans
    (CenteredStandardSpecialUnitaryR3.upperEquiv F K hquad (uniformLengths k a))).trans
      (OrdinarySelectorCoordinateTransportR6.upperEquiv (unitaryEquiv F K hquad k a)
        (StandardUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a)))

theorem unitaryUpperEquiv_val
    (u : SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a)) :
    (unitaryUpperEquiv F K hquad k a u).val = unitaryAmbientEquiv F K hquad k a u.val := by
  obtain ⟨v, rfl⟩ := (specialUnitaryEquiv F K hquad (uniformLengths k a) 1 (by decide)).surjective u
  simp only [unitaryUpperEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    specialUnitaryEquiv_val]
  rfl

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]

theorem unitaryEta_original
    (u : SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a)) :
    unitaryEta F K hquad k a p (unitaryUpperEquiv F K hquad k a u) =
      SourceUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p u := by
  obtain ⟨v, rfl⟩ := (specialUnitaryEquiv F K hquad (uniformLengths k a) 1 (by decide)).surjective u
  simp only [unitaryEta, unitaryUpperEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    SourceUnitaryStaircaseIsotypicR3.eta_original]
  exact (OrdinarySelectorCoordinateTransportR6.eta_original (unitaryEquiv F K hquad k a) _ _
    (CenteredStandardSpecialUnitaryR3.upperEquiv F K hquad (uniformLengths k a) v)).trans
      (upperEta_original F K hquad (uniformLengths k a) p v)

variable (χ : Irr (standardSU F K hquad (rank k a)))
  (hmult : characterInnerProduct
    (unitaryEta F K hquad k a p : unitaryUpper F K hquad k a → ℂ)
    ((χ : _ → ℂ) ∘ (unitaryUpper F K hquad k a).subtype) = 1)

include hmult in
theorem unitary_multiplicity :
    characterInnerProduct
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (uniformLengths k a) p :
        SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a) → ℂ)
      ((VirtualFiberProduct.pullbackIrr (unitaryAmbientEquiv F K hquad k a) χ : _ → ℂ) ∘
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (uniformLengths k a)).subtype) = 1 :=
  multiplicity_of_subgroup_equiv (unitaryAmbientEquiv F K hquad k a) _ _ _ _
    (unitaryUpperEquiv F K hquad k a) (unitaryUpperEquiv_val F K hquad k a)
    (unitaryEta_original F K hquad k a p) χ hmult

theorem unitary_beta_field :
    (SourceUnitaryStaircaseIsotypicR3.beta F K hquad (uniformLengths k a) p
      (VirtualFiberProduct.pullbackIrr (unitaryAmbientEquiv F K hquad k a) χ)
      (unitary_multiplicity F K hquad k a p χ hmult)).field =
        (unitaryBeta F K hquad k a p χ hmult).field :=
  field_of_subgroup_equiv (unitaryAmbientEquiv F K hquad k a) _ _ _ _
    (unitaryUpperEquiv F K hquad k a) (unitaryUpperEquiv_val F K hquad k a)
    (unitaryEta_original F K hquad k a p) χ
    (SourceUnitaryStaircaseIsotypicR3.realization_multiplicity F K hquad (uniformLengths k a) p
      (VirtualFiberProduct.pullbackIrr (unitaryAmbientEquiv F K hquad k a) χ)
      (unitary_multiplicity F K hquad k a p χ hmult))
    (unitary_realization_multiplicity F K hquad k a p χ hmult)
end Unitary
end Feit.OrdinaryUniformBetaCoordinatesR6
