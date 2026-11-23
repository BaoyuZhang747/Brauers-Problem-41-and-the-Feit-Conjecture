import Feit.MatrixSignQuotient

/-! A reusable transfer through an actual group homomorphism whose kernel is
exactly plus/minus identity. No exceptional group model or carrier conclusion
is included as an input. The ambient-center intersection is derived. -/

noncomputable section
namespace Feit.MatrixCarrierEmbeddingTransfer
open Matrix

variable {F G : Type*} [Field F] [Group G]
variable (j : SpecialLinearGroup MatrixSignQuotient.I F →* G)
  (hker : j.ker = MatrixSignQuotient.signs F)

def quotientEmbedding : MatrixSignQuotient.Quotient F →* G :=
  QuotientGroup.lift (MatrixSignQuotient.signs F) j hker.ge

theorem quotientEmbedding_injective : Function.Injective (quotientEmbedding j hker) :=
  (QuotientGroup.injective_lift_iff _ _ _).mpr hker.symm

@[simp] theorem quotientEmbedding_projection (x : SpecialLinearGroup MatrixSignQuotient.I F) :
    quotientEmbedding j hker (MatrixSignQuotient.projection F x) = j x := rfl

def carrier : Matrix.GeneralLinearGroup (Fin 2) F × Multiplicative F →* G :=
  j.comp MatrixNormCarrier.carrier

include hker

theorem carrier_injective : Function.Injective (carrier j) :=
  (quotientEmbedding_injective j hker).comp (MatrixSignQuotient.carrier_injective F)

theorem carrier_order (x : Matrix.GeneralLinearGroup (Fin 2) F × Multiplicative F) :
    orderOf (carrier j x) = orderOf x :=
  orderOf_injective (carrier j) (carrier_injective j hker) x

theorem quotient_center_of_image_center (x : MatrixSignQuotient.Quotient F)
    (hx : quotientEmbedding j hker x ∈ Subgroup.center G) :
    x ∈ Subgroup.center (MatrixSignQuotient.Quotient F) := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply quotientEmbedding_injective j hker
  simpa only [map_mul] using Subgroup.mem_center_iff.mp hx (quotientEmbedding j hker y)

theorem carrier_mem_center_iff (h2 : (2 : F) ≠ 0)
    (x : Matrix.GeneralLinearGroup (Fin 2) F × Multiplicative F) :
    carrier j x ∈ Subgroup.center G ↔ x = 1 := by
  constructor
  · intro hx
    exact (MatrixSignQuotient.carrier_mem_center_iff F h2 x).mp
      (quotient_center_of_image_center j hker (MatrixSignQuotient.carrier F x) hx)
  · rintro rfl
    simp

theorem center_intersection (h2 : (2 : F) ≠ 0) :
    (carrier j).range ⊓ Subgroup.center G = ⊥ := by
  apply le_antisymm _ bot_le
  rintro y ⟨⟨x, rfl⟩, hx⟩
  rw [(carrier_mem_center_iff j hker h2 x).mp hx, map_one]
  exact Subgroup.one_mem _

end Feit.MatrixCarrierEmbeddingTransfer
