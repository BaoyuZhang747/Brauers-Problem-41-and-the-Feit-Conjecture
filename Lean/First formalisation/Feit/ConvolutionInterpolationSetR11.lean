import Feit.ConvolutionInterpolationR11

/-! The arbitrary-subset formulation of convolution interpolation. Finiteness
of the subset and its integral multiplicities are derived from the given
virtual characters and their actual pairings. -/
noncomputable section
open scoped Classical BigOperators
namespace Feit.ConvolutionInterpolationSetR11
open CharacterConvolutionR11 VirtualConvolutionExpansionR11

variable {H J : Type*} [Group H] [Finite H] [Fintype J]

theorem finite_of_nonzero_pairings (v : J → VirtualCharacter H) (E : Set (Irr H))
    (hm : ∀ chi : E, (fun j => characterInnerProduct (chi.val : H → ℂ)
      (VirtualCharacter.character (v j))) ≠ 0) : E.Finite := by
  let S := Finset.univ.biUnion (fun j => (v j).support)
  apply S.finite_toSet.subset
  intro chi hchi
  by_contra hnot
  apply hm ⟨chi, hchi⟩
  funext j
  have hz : v j chi = 0 := by
    by_contra hz
    apply hnot
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ j, Finsupp.mem_support_iff.mpr hz⟩
  simp only [VirtualCharacter.coefficient_eq_pairing, hz, Int.cast_zero, Pi.zero_apply]

def interpolant (c : J → ℂ) (v : J → VirtualCharacter H)
    (E : Set (Irr H)) (hE : E.Finite) (chi : E) : Polynomial ℂ :=
  ConvolutionInterpolationR11.interpolant c v hE.toFinset
    ⟨chi.val, hE.mem_toFinset.mpr chi.property⟩

theorem interpolant_formula (c : J → ℂ) (v : J → VirtualCharacter H)
    (E : Set (Irr H)) (hE : E.Finite) (chi : E) :
    interpolant c v E hE chi =
      (Polynomial.C (ConvolutionInterpolationR11.lambda c v chi.val)⁻¹ * Polynomial.X) *
        ∏ psi ∈ Finset.univ.erase
            (⟨chi.val, hE.mem_toFinset.mpr chi.property⟩ : hE.toFinset),
          ((Polynomial.X - Polynomial.C (ConvolutionInterpolationR11.lambda c v psi.val)) *
            Polynomial.C (ConvolutionInterpolationR11.lambda c v chi.val -
              ConvolutionInterpolationR11.lambda c v psi.val)⁻¹) := rfl

theorem interpolant_constant_zero (c : J → ℂ) (v : J → VirtualCharacter H)
    (E : Set (Irr H)) (hE : E.Finite) (chi : E) :
    (interpolant c v E hE chi).coeff 0 = 0 :=
  ConvolutionInterpolationR11.interpolant_constant_zero c v hE.toFinset _

theorem convolution_interpolation (c : J → ℂ) (hc : LinearIndependent ℚ c)
    (v : J → VirtualCharacter H) (E : Set (Irr H))
    (hv : ∀ j, ↑(v j).support ⊆ E)
    (hm : ∀ chi : E, (fun j => characterInnerProduct (chi.val : H → ℂ)
      (VirtualCharacter.character (v j))) ≠ 0)
    (hprop : ∀ chi psi : E, chi ≠ psi → ¬ ∃ a : ℚ, ∀ j,
      characterInnerProduct (chi.val : H → ℂ) (VirtualCharacter.character (v j)) =
        (a : ℂ) * characterInnerProduct (psi.val : H → ℂ)
          (VirtualCharacter.character (v j))) :
    let hE := finite_of_nonzero_pairings v E hm
    (∀ chi : E, chi.val 1 ≠ 0) ∧
    (∀ chi : E, ConvolutionInterpolationR11.lambda c v chi.val ≠ 0) ∧
    (∀ chi psi : E, chi ≠ psi → ConvolutionInterpolationR11.lambda c v chi.val -
      ConvolutionInterpolationR11.lambda c v psi.val ≠ 0) ∧
    ∀ (chi : E) (x : H), chi.val x = ((Nat.card H : ℂ) / chi.val 1) *
      (Polynomial.aeval (ofFunction (linearCombination c v))
        (interpolant c v E hE chi)).coeff x := by
  let hE := finite_of_nonzero_pairings v E hm
  have hvs : ∀ j, (v j).support ⊆ hE.toFinset := by
    intro j chi hchi
    exact hE.mem_toFinset.mpr (hv j hchi)
  have hms : ∀ chi : hE.toFinset, (fun j => v j chi.val) ≠ 0 := by
    intro chi hz
    apply hm ⟨chi.val, hE.mem_toFinset.mp chi.property⟩
    funext j
    have hj : v j chi.val = 0 := congrFun hz j
    simp only [VirtualCharacter.coefficient_eq_pairing, hj, Int.cast_zero, Pi.zero_apply]
  have hps : ∀ chi psi : hE.toFinset, chi ≠ psi →
      ¬ ∃ a : ℚ, ∀ j, (v j chi.val : ℚ) = a * (v j psi.val : ℚ) := by
    intro chi psi hne ha
    apply hprop ⟨chi.val, hE.mem_toFinset.mp chi.property⟩
      ⟨psi.val, hE.mem_toFinset.mp psi.property⟩
      (fun h => hne (Subtype.ext (congrArg (fun z : E => z.val) h)))
    obtain ⟨a, ha⟩ := ha
    refine ⟨a, ?_⟩
    intro j
    simp only [VirtualCharacter.coefficient_eq_pairing]
    exact_mod_cast ha j
  obtain ⟨hne, hdiff, hvalue⟩ :=
    ConvolutionInterpolationR11.convolution_interpolation c hc v hE.toFinset hvs hms hps
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro chi
    rw [Irr.apply_one]
    exact Nat.cast_ne_zero.mpr chi.val.degree_pos.ne'
  · intro chi
    exact hne ⟨chi.val, hE.mem_toFinset.mpr chi.property⟩
  · intro chi psi hne'
    exact hdiff ⟨chi.val, hE.mem_toFinset.mpr chi.property⟩
      ⟨psi.val, hE.mem_toFinset.mpr psi.property⟩
      (fun h => hne' (Subtype.ext (congrArg (fun z : hE.toFinset => z.val) h)))
  · intro chi x
    exact hvalue ⟨chi.val, hE.mem_toFinset.mpr chi.property⟩ x

end Feit.ConvolutionInterpolationSetR11
