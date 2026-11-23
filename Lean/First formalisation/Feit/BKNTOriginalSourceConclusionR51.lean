import Feit.BKNTOriginalFiniteRealizationR51
import Feit.BKNTOriginalNormalCoordinatesR51
import Feit.ComponentRealizationAssembly

/-! The original strong BKNT certificate gives the source condition on its
specified finite cover. We retain the prescribed character and the entire
automorphism stabilizer, then restrict to the full inverse image of the
prescribed outer subgroup. No known-family certificate is assumed globally. -/
noncomputable section
set_option Elab.async false
namespace Feit.BKNTOriginalSourceConclusionR51
open BKNT BKNTOriginalNormalCoordinatesR51

universe u
variable {X : Type u} [Group X] [Finite X]

def original_full_realization (χ : OrdinaryIrreducibleCharacter X)
    (C : InductiveCharacterCertificate χ) :
    CyclotomicMatchedPairRealization X χ χ.automorphismStabilizer :=
  (BKNTOriginalFiniteRealizationR51.original_realization C.comparison
    (BKNTOriginalGeometryR51.original_intersection_lt χ C)).originalCoordinates
      (originalNormalEquiv χ C) χ χ.automorphismStabilizer
      (original_normal_character χ C) (original_normal_full_actor χ C)

def original_outer_realization (χ : OrdinaryIrreducibleCharacter X)
    (C : InductiveCharacterCertificate χ)
    (B : Subgroup (MulAut X ⧸ innerAutomorphisms X))
    (hB : B ≤ χ.automorphismStabilizer.map (outerAutomorphismMap X)) :
    CyclotomicMatchedPairRealization X χ (B.comap (outerAutomorphismMap X)) :=
  (original_full_realization χ C).restrictTo _
    ((χ.outer_subgroup_le_stabilizer_image_iff B).mp hB) (by
      intro x
      change QuotientGroup.mk' (innerAutomorphisms X) (MulAut.conj x) ∈ B
      have hx : QuotientGroup.mk' (innerAutomorphisms X) (MulAut.conj x) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩
      rw [hx]
      exact B.one_mem)

theorem source_condition_of_certificates
    (h : ∀ χ : OrdinaryIrreducibleCharacter X,
      Nonempty (InductiveCharacterCertificate χ)) : CyclotomicSourceCondition X := by
  intro χ B _hNilpotent hB
  obtain ⟨C⟩ := h χ
  exact ⟨original_outer_realization χ C B hB⟩

theorem has_source_of_inductive_certificate (S : NonabelianFiniteSimpleGroup.{u})
    (h : HasInductiveFeitCertificate S) : HasCyclotomicSource S := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T, source_condition_of_certificates hT⟩

end Feit.BKNTOriginalSourceConclusionR51

run_cmd do
  for n in [``Feit.BKNTOriginalSourceConclusionR51.original_full_realization,
      ``Feit.BKNTOriginalSourceConclusionR51.original_outer_realization,
      ``Feit.BKNTOriginalSourceConclusionR51.source_condition_of_certificates,
      ``Feit.BKNTOriginalSourceConclusionR51.has_source_of_inductive_certificate] do
    let info ← Lean.getConstInfo n
    unless info.value? (allowOpaque := true) |>.isSome do
      throwError "Missing stored value: {n}"
    Lean.logInfo m!"FEIT_EXPORT {n}"
