import Feit.B3PairedStabilizerR44

/-! The diagonal-fixed ninth character uses its literal full stabilizer.
The original inner/field/diagonal normal form and the two pointwise
fixity facts prove that this stabilizer is all automorphisms. The final
transport changes only the action-group equality, retaining the SAME
lower character and its exact field. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3MixedOriginalNinthStabilizerR51
open CyclicAutomorphismAmbient B3PairedStabilizerR44

variable {N : Type*} [Group N] [Fintype N]

theorem original_stabilizer_top (phi delta : MulAut N) (chi : Irr N)
    (hform : InnerFieldDiagonalNormalForm phi delta)
    (hfield : ∀ x, chi (phi x) = chi x)
    (hdiagonal : ∀ x, chi (delta x) = chi x) :
    characterStabilizer chi = ⊤ := by
  apply top_unique
  intro alpha _ x
  obtain ⟨n, q, h | h⟩ := hform alpha
  · rw [h]
    simp only [MulAut.mul_apply, MulAut.conj_apply, Irr.apply_conj,
      character_zpowers_invariant phi chi hfield]
  · rw [h]
    simp only [MulAut.mul_apply, MulAut.conj_apply, Irr.apply_conj,
      character_zpowers_invariant phi chi hfield, hdiagonal]

theorem original_ninth_at_stabilizer (phi delta : MulAut N)
    (rho : OrdinaryIrreducibleCharacter N)
    (hform : InnerFieldDiagonalNormalForm phi delta)
    (hfield : ∀ x, rho.character (phi x) = rho.character x)
    (hdiagonal : ∀ x, rho.character (delta x) = rho.character x)
    (K : IntermediateField ℚ ℂ)
    (P : CyclotomicMatchedPairRealization N rho ⊤) (hK : P.pair.alpha.field = K)
    (hdegree : P.pair.alpha.degree = 1) :
    ∃ Q : CyclotomicMatchedPairRealization N rho (characterStabilizer (Irr.ofOrdinary rho)),
      Q.pair.alpha.field = K ∧ Q.pair.alpha.degree = 1 := by
  have he := original_stabilizer_top phi delta (Irr.ofOrdinary rho) hform hfield hdiagonal
  rw [he]
  exact ⟨P, hK, hdegree⟩

end Feit.B3MixedOriginalNinthStabilizerR51
