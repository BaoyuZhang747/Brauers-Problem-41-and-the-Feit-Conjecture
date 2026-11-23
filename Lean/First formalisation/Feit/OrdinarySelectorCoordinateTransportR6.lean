import Feit.OrdinaryUniformSelectorGeometryR6
import Feit.VirtualFiberProductTransport
import Feit.InductionTransport

/-! Exact transport of the actual subgroup-character stabilizer and literal
restriction pairing. The target character is pulled back along the constructed
subgroup isomorphism; no character comparison is supplied as a premise. -/

noncomputable section
namespace Feit.OrdinarySelectorCoordinateTransportR6
open SelectorStabilizerGeometryR2

variable {A B : Type} [Group A] [Group B] (e : A ≃* B)
  (U : Subgroup A) (η : Irr U)

def upper : Subgroup B := U.map e.toMonoidHom
def upperEquiv : U ≃* upper e U := U.equivMapOfInjective e.toMonoidHom e.injective
def eta : Irr (upper e U) := VirtualFiberProduct.pullbackIrr (upperEquiv e U).symm η

@[simp] theorem upperEquiv_val (u : U) : (upperEquiv e U u).val = e u.val := rfl

@[simp] theorem eta_original (u : U) : eta e U η (upperEquiv e U u) = η u := by
  simp only [eta, VirtualFiberProduct.pullbackIrr_apply, MulEquiv.symm_apply_apply]

theorem mem_originalLower_iff (x : A) :
    x ∈ originalLower U η ↔ ∃ hx : x ∈ Subgroup.normalizer (U : Set A),
      ∀ u : U, η (U.normalizerMonoidHom ⟨x, hx⟩ u) = η u := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val.property, IsotypicStabilizerTraceR2.character_fixed U η y⟩
  · rintro ⟨hx, hη⟩
    refine ⟨⟨⟨x, hx⟩, ?_⟩, rfl⟩
    exact (Irr.automorphism_eq_self_iff _ η).mpr hη

theorem normalizer_mem_iff (x : A) :
    e x ∈ Subgroup.normalizer (upper e U : Set B) ↔
      x ∈ Subgroup.normalizer (U : Set A) := by
  rw [upper, ← Subgroup.map_normalizer_eq_of_bijective U e.bijective]
  constructor
  · rintro ⟨y, hy, he⟩
    exact e.injective he ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem conjugation_upperEquiv (x : A) (hx : x ∈ Subgroup.normalizer (U : Set A)) (u : U) :
    (upper e U).normalizerMonoidHom ⟨e x, (normalizer_mem_iff e U x).mpr hx⟩
        (upperEquiv e U u) =
      upperEquiv e U (U.normalizerMonoidHom ⟨x, hx⟩ u) := by
  apply Subtype.ext
  change e x * e u.val * (e x)⁻¹ = e (x * u.val * x⁻¹)
  simp only [map_mul, map_inv]

theorem lower_mem_iff (x : A) :
    e x ∈ originalLower (upper e U) (eta e U η) ↔ x ∈ originalLower U η := by
  rw [mem_originalLower_iff, mem_originalLower_iff]
  constructor
  · rintro ⟨hx, hh⟩
    refine ⟨(normalizer_mem_iff e U x).mp hx, fun u => ?_⟩
    have ht := hh (upperEquiv e U u)
    rw [conjugation_upperEquiv e U x ((normalizer_mem_iff e U x).mp hx) u,
      eta_original, eta_original] at ht
    exact ht
  · rintro ⟨hx, hh⟩
    refine ⟨(normalizer_mem_iff e U x).mpr hx, fun u => ?_⟩
    obtain ⟨v, rfl⟩ := (upperEquiv e U).surjective u
    rw [conjugation_upperEquiv, eta_original, eta_original]
    exact hh v

def lowerEquiv : originalLower U η ≃* originalLower (upper e U) (eta e U η) :=
  InductionTransport.subgroupEquiv e (originalLower U η)
    (originalLower (upper e U) (eta e U η)) (lower_mem_iff e U η)

theorem lower_lt_top (hproper : originalLower U η < ⊤) :
    originalLower (upper e U) (eta e U η) < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  apply (ne_of_lt hproper)
  apply top_unique
  intro x _
  apply (lower_mem_iff e U η x).mp
  rw [he]
  trivial

variable [Finite A] [Finite B] (χ : Irr B)

theorem restriction_pairing :
    characterInnerProduct (η : U → ℂ)
        (fun u => VirtualFiberProduct.pullbackIrr e χ u.val) =
      characterInnerProduct (eta e U η : upper e U → ℂ) (fun u => χ u.val) := by
  simpa only [eta_original, VirtualFiberProduct.pullbackIrr_apply, upperEquiv_val] using
    VirtualFiberProduct.pairing_comp_equiv (upperEquiv e U)
      (eta e U η : upper e U → ℂ) (fun u => χ u.val)

omit [Finite A] [Finite B] in
theorem eta_field : (eta e U η).field = η.field :=
  VirtualCentralizer.pullbackIrr_field _ _

end Feit.OrdinarySelectorCoordinateTransportR6
