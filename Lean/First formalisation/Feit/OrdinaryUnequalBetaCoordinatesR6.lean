import Feit.SourceUnequalLinearBetaProjectorR6
import Feit.SourceUnequalUnitaryBetaProjectorR6
import Feit.OrdinaryConstituentCountTransportR6

/-! Actual same-character beta-field and ambient restriction transport for the
unequal row lengths. The canonical chi, raw selected beta, original eta and
unitary isometry are retained. No field or value comparison premise is supplied;
k=1 is allowed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.OrdinaryUnequalBetaCoordinatesR6
open OrdinaryUnequalSelectorCoordinatesR6 OrdinaryUnequalLengthsR6
open FiniteSourceTwoColourTorusR6 SourceSelectorCoverR2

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
variable (K : Type) [Field K] [Finite K] (k a b : ℕ) (hab : b<a) (p : ℕ)
  [Fact p.Prime] [Algebra (ZMod p) K]
  (χ : Irr (Matrix.SpecialLinearGroup (Fin (rank k a b)) K))
  (hmult : characterInnerProduct (linearEta K k a b hab p : linearUpper K k a b hab → ℂ)
    ((χ : _ → ℂ) ∘ (linearUpper K k a b hab).subtype) = 1)

include hmult in
theorem linear_multiplicity :
    characterInnerProduct
      (SourceLinearStaircaseIsotypicR3.eta K (lengths k a b) p :
        SourceLinearStaircaseIsotypicR3.upper K (lengths k a b) → ℂ)
      ((VirtualFiberProduct.pullbackIrr (linearEquiv K k a b hab) χ : _ → ℂ) ∘
        (SourceLinearStaircaseIsotypicR3.upper K (lengths k a b)).subtype) = 1 :=
  (linear_restriction_pairing K k a b hab p χ).trans hmult

theorem linear_beta_field :
    (SourceLinearStaircaseIsotypicR3.beta K (lengths k a b) p
      (VirtualFiberProduct.pullbackIrr (linearEquiv K k a b hab) χ)
      (linear_multiplicity K k a b hab p χ hmult)).field =
        (linearBeta K k a b hab p χ hmult).field :=
  OrdinarySelectorCoordinateTraceR6.beta_field_transport (linearEquiv K k a b hab) _ _ χ
    (linear_realization_multiplicity K k a b hab p χ hmult)


theorem linear_liesAbove_iff
    (rho : Irr (StandardLinearInductionR3.generalLinear K (rank k a b))) :
    Irr.LiesAbove Matrix.SpecialLinearGroup.toGL
      (VirtualFiberProduct.pullbackIrr (linearEquiv K k a b hab) χ)
      (VirtualFiberProduct.pullbackIrr
        (StandardLinearInductionR3.ambientEquiv K (lengths k a b) (rank k a b)
          (sum_lengths_rank k a b hab.le)) rho) ↔
      Irr.LiesAbove Matrix.SpecialLinearGroup.toGL χ rho :=
  OrdinaryConstituentCountTransportR6.liesAbove_of_square (linearEquiv K k a b hab)
    (StandardLinearInductionR3.ambientEquiv K (lengths k a b) (rank k a b)
      (sum_lengths_rank k a b hab.le)) _ _
    (fun g => (StandardLinearCharacterCoordinatesR3.toGL_specialEquiv K (lengths k a b)
      (rank k a b) (sum_lengths_rank k a b hab.le) g).symm) χ rho
end Linear

section Unitary
open CenteredStandardSpecialUnitaryR3 OrdinaryUnitarySupplementCoordinatesR6
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (k a b : ℕ) (hab : b<a)

local instance : Finite (SourceUnitaryStaircaseIsotypicR3.Ambient F K hquad (lengths k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Finite (standardSU F K hquad (rank k a b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (χ : Irr (standardSU F K hquad (rank k a b)))
  (hmult : characterInnerProduct
    (unitaryEta F K hquad k a b hab p : unitaryUpper F K hquad k a b hab → ℂ)
    ((χ : _ → ℂ) ∘ (unitaryUpper F K hquad k a b hab).subtype) = 1)

include hmult in
theorem unitary_multiplicity :
    characterInnerProduct
      (SourceUnitaryStaircaseIsotypicR3.eta F K hquad (lengths k a b) p :
        SourceUnitaryStaircaseIsotypicR3.upper F K hquad (lengths k a b) → ℂ)
      ((VirtualFiberProduct.pullbackIrr (unequalAmbientEquiv F K hquad k a b hab) χ : _ → ℂ) ∘
        (SourceUnitaryStaircaseIsotypicR3.upper F K hquad (lengths k a b)).subtype) = 1 :=
  multiplicity_of_subgroup_equiv (unequalAmbientEquiv F K hquad k a b hab) _ _ _ _
    (unequalUpperEquiv F K hquad k a b hab) (unequalUpperEquiv_val F K hquad k a b hab)
    (unequalEta_original F K hquad k a b hab p) χ hmult

theorem unitary_beta_field :
    (SourceUnitaryStaircaseIsotypicR3.beta F K hquad (lengths k a b) p
      (VirtualFiberProduct.pullbackIrr (unequalAmbientEquiv F K hquad k a b hab) χ)
      (unitary_multiplicity F K hquad k a b hab p χ hmult)).field =
        (unitaryBeta F K hquad k a b hab p χ hmult).field :=
  field_of_subgroup_equiv (unequalAmbientEquiv F K hquad k a b hab) _ _ _ _
    (unequalUpperEquiv F K hquad k a b hab) (unequalUpperEquiv_val F K hquad k a b hab)
    (unequalEta_original F K hquad k a b hab p) χ
    (SourceUnitaryStaircaseIsotypicR3.realization_multiplicity F K hquad (lengths k a b) p
      (VirtualFiberProduct.pullbackIrr (unequalAmbientEquiv F K hquad k a b hab) χ)
      (unitary_multiplicity F K hquad k a b hab p χ hmult))
    (unitary_realization_multiplicity F K hquad k a b hab p χ hmult)

theorem unitary_liesAbove_iff
    (rho : Irr (CenteredStandardUnitaryGroupR3.standardGU F K hquad (rank k a b))) :
    Irr.LiesAbove
      (CenteredUnitaryUnipotentGenerationR3.specialUnitaryInclusion F K hquad (lengths k a b))
      (VirtualFiberProduct.pullbackIrr (unequalAmbientEquiv F K hquad k a b hab) χ)
      (VirtualFiberProduct.pullbackIrr
        (SourceSingleStringFullGreenR6.unitaryAmbientEquiv F K hquad (lengths k a b)
          (rank k a b) (sum_lengths_rank k a b hab.le)) rho) ↔
      Irr.LiesAbove (toGU F K hquad (rank k a b)) χ rho :=
  OrdinaryConstituentCountTransportR6.liesAbove_of_square
    (unequalAmbientEquiv F K hquad k a b hab)
    (SourceSingleStringFullGreenR6.unitaryAmbientEquiv F K hquad (lengths k a b)
      (rank k a b) (sum_lengths_rank k a b hab.le)) _ _
    (unequal_ambient_square F K hquad k a b hab) χ rho
end Unitary

end Feit.OrdinaryUnequalBetaCoordinatesR6
