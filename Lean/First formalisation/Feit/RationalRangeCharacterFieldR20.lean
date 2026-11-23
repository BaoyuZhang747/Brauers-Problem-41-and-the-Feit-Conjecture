import Feit.CyclicComplexCharacterReturnR20
import Feit.RationalHeckeSemilinearR2
import Feit.RepresentationRangeCarrierR14
import Feit.CyclotomicRootExclusion

/-! Rational-image coefficient responses give constituent character-field
containment inside the SAME finite Galois field. No cyclic extension or
diagonal-component condition is used. -/

noncomputable section
namespace Feit.RationalRangeCharacterFieldR20
open scoped TensorProduct
open RationalHeckeSemilinearR2 RepresentationIdempotentCornerR2
open RepresentationRangeCarrierR14
local instance {K : Type*} [Field K] (gamma : K ≃+* K) :
    RingHomInvPair gamma.toRingHom gamma.symm.toRingHom := RingHomInvPair.of_ringEquiv gamma
local instance {K : Type*} [Field K] (gamma : K ≃+* K) :
    RingHomInvPair gamma.symm.toRingHom gamma.toRingHom := RingHomInvPair.of_ringEquiv_symm gamma

section FixedTrace
variable {K A G V : Type*} [Field K] [CharZero K]
  [Semiring A] [Algebra ℚ A] [Group G] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]
  (rho : Representation K G V)
  (alpha : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap rho rho)
  (a : A) (gamma : K ≃+* K) (S : V ≃ₛₗ[gamma.toRingHom] V)
  (hfix : FixesRationalAction rho alpha gamma S)
  (hgroup : ∀ g x, S (rho g x) = rho g (S x))

include hfix hgroup in
theorem literal_character_fixed (g : G) :
    gamma ((alpha (1 ⊗ₜ[ℚ] a)).range.toRepresentation.character g) =
      (alpha (1 ⊗ₜ[ℚ] a)).range.toRepresentation.character g := by
  let T := restrictRationalRange rho alpha gamma S hfix a
  have hT : ∀ g x,
      T ((alpha (1 ⊗ₜ[ℚ] a)).range.toRepresentation g x) =
        (1 : K) • (alpha (1 ⊗ₜ[ℚ] a)).range.toRepresentation g (T x) := by
    intro g x
    apply Subtype.ext
    change S (rho g x.val) = (1 : K) • rho g (S x.val)
    simpa only [one_smul] using hgroup g x.val
  simpa only [one_mul] using CyclicComplexCharacterReturnR20.character_return
    (alpha (1 ⊗ₜ[ℚ] a)).range.toRepresentation gamma T (fun _ => 1) hT g
end FixedTrace

section Field
variable (K L : IntermediateField ℚ ℂ)
  [hFinite : FiniteDimensional ℚ K] [hGalois : IsGalois ℚ K] (hLK : L ≤ K)
  {A G V : Type*} [Semiring A] [Algebra ℚ A] [Group G]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (rho : Representation K G V)
  (alpha : K ⊗[ℚ] A ≃ₐ[K] Representation.IntertwiningMap rho rho)
  (a : A)

include hLK hFinite hGalois in
/-- The original rational image is retained. The only response hypotheses
are rational-action fixedness and intertwining of the original normal group. -/
theorem constituent_field_le (eta : Irr G)
    (e : Representation.Equiv eta.realization.representation
      (IntegralReduction.baseChange (k := ℂ)
        (rangeRepresentation rho (alpha (1 ⊗ₜ[ℚ] a)))))
    (hresponse : ∀ gamma : K ≃+* K,
      (∀ x : K, (x : ℂ) ∈ L → gamma x = x) →
      ∃ S : V ≃ₛₗ[gamma.toRingHom] V,
        FixesRationalAction rho alpha gamma S ∧
        ∀ g x, S (rho g x) = rho g (S x)) :
    eta.field ≤ L := by
  let p := alpha (1 ⊗ₜ[ℚ] a)
  letI : FiniteDimensional K (Range rho p) :=
    FiniteDimensional.of_injective (rangeEmbedding rho p) (rangeEmbedding_injective rho p)
  have hvalue (g : G) :
      eta g = (p.range.toRepresentation.character g : ℂ) := by
    have he := (congrFun eta.realization_character g).symm.trans
      (congrFun (Representation.char_iso e) g)
    change eta g = LinearMap.trace ℂ (ℂ ⊗[K] Range rho p)
      ((rangeRepresentation rho p g).baseChange ℂ) at he
    rw [LinearMap.trace_baseChange] at he
    exact he.trans (congrArg (algebraMap K ℂ)
      (congrFun (Representation.char_iso (rangeRepresentationEquiv rho p)) g))
  apply characterField_le_iff.mpr
  intro g
  rw [hvalue]
  apply (IntermediateField.mem_restrict hLK _).mp
  apply (@CyclotomicRootExclusion.mem_iff_relative_fixed ℚ K _ _ _ hFinite hGalois
    (IntermediateField.restrict hLK) (p.range.toRepresentation.character g)).mpr
  intro gamma
  obtain ⟨S, hfix, hgroup⟩ := hresponse gamma.val.toRingEquiv (by
    intro x hx
    exact (IntermediateField.mem_fixingSubgroup_iff _ gamma.val).mp gamma.property x
      ((IntermediateField.mem_restrict hLK x).mpr hx))
  exact literal_character_fixed rho alpha a gamma.val.toRingEquiv S hfix hgroup g
end Field

end Feit.RationalRangeCharacterFieldR20
