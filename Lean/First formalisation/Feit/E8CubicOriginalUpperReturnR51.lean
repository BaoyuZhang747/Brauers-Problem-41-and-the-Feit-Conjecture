import Feit.E8CubicOriginalLeastConductorR51

/-! Final same-character upper return for the original cubic matched pair.
The already-derived residual root modulus kills b on the exact larger lower
field. The actual extension torsor then supplies the same quotient line
required by E8OriginalAmbientPairR37; no return conclusion is a raw source. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicOriginalUpperReturnR51
open E8CubicOriginalLeastConductorR51 E8CubicOriginalPhaseR51
  CyclicNormExtensionReturns CyclotomicKummerCocycle

variable (K L : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
  (hL : L ≤ cyclotomicClosure) (hKL : K ≤ L)

/-- The same closure automorphism, now regarded as fixing the base field. -/
def baseFixing (sigma : (IntermediateField.restrict hL).fixingSubgroup) :
    (IntermediateField.restrict hK).fixingSubgroup :=
  ⟨sigma.val, by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact (IntermediateField.mem_fixingSubgroup_iff _ sigma.val).mp sigma.property z
      ((IntermediateField.mem_restrict hL z).mpr
        (hKL ((IntermediateField.mem_restrict hK z).mp hz)))⟩

theorem baseFixing_apply (sigma : (IntermediateField.restrict hL).fixingSubgroup) :
    (baseFixing K L hK hL hKL sigma).val = sigma.val := rfl

theorem original_residual_trivial_on_lower_field
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (m : ℕ) (hmod : RootModulus K hK b m)
    (hmL : cyclotomicField m ≤ L)
    (sigma : (IntermediateField.restrict hL).fixingSubgroup) :
    b (baseFixing K L hK hL hKL sigma) = 1 := by
  apply hmod.2
  intro z hz
  exact (IntermediateField.mem_fixingSubgroup_iff _ sigma.val).mp sigma.property z
    ((IntermediateField.mem_restrict hL z).mpr (hmL
      (mem_cyclotomicField_of_pow_eq_one
        (show (z : ℂ) ^ m = 1 from
          congrArg (fun x : cyclotomicClosure => (x : ℂ)) hz))))

include hKL in
/-- The exact same upper character and same alpha now have the full
quotient-line return consumed by the retained original ambient pair. -/
theorem original_upper_return
    {A : Type*} [Group A] [Finite A] (N : Subgroup A) [N.Normal]
    (theta : Irr N) (X : CharacterExtensions N theta)
    (htheta : theta.field ≤ K) (hA : BrauerRealisationInput A) (g : A)
    (alpha : cyclotomicClosureˣ)
    (b : (IntermediateField.restrict hK).fixingSubgroup →* cyclotomicClosureˣ)
    (hfactor : ∀ delta,
      scalarReturn N theta X K hK htheta hA g delta = ratio alpha delta.val * b delta)
    (m : ℕ) (hmod : RootModulus K hK b m) (hmL : cyclotomicField m ≤ L)
    (sigma : (IntermediateField.restrict hL).fixingSubgroup) :
    ∃ ell : A ⧸ N →* ℂˣ,
      Irr.galoisConjugate hA sigma.val X.val =
        X.val.twist (ell.comp (QuotientGroup.mk' N)) ∧
      (ell (QuotientGroup.mk' N g) : ℂ) =
        ((sigma.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ) := by
  let delta := baseFixing K L hK hL hKL sigma
  let ell := returnLine N theta X K hK htheta hA delta
  refine ⟨ell, ?_, ?_⟩
  · exact (congrArg (fun Y : CharacterExtensions N theta => Y.val)
      (returnLine_smul N theta X K hK htheta hA delta)).symm
  · have hb : b delta = 1 :=
      original_residual_trivial_on_lower_field K L hK hL hKL b m hmod hmL sigma
    have hs := hfactor delta
    rw [hb, mul_one] at hs
    have he := congrArg (fun u : cyclotomicClosureˣ => ((u : cyclotomicClosure) : ℂ)) hs
    simpa only [scalarReturn, LinearCharacterGalois.closure_coe, ratio_val, ell, delta, baseFixing] using he

end Feit.E8CubicOriginalUpperReturnR51
