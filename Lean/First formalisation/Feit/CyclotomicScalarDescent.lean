import Feit.CyclotomicMatchedPairs
import Feit.ComponentQuotientDescent

/-!
# Scalar characters in actual matched-pair quotients

The shared scalar character is trivial wherever the upper representation is
trivial. Its descent through a surjection is an actual homomorphism, and the
scalar action is proved on the descended representation by representatives.
-/

noncomputable section
namespace Feit

namespace CyclotomicMatchedPairData

variable {Ω : Type*} [Group Ω] [Finite Ω] {N H : Subgroup Ω} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N} {A : Subgroup (MulAut N)}
  (P : CyclotomicMatchedPairData N H θ A)

/-- Nonzero normal degree makes a scalar acting as the identity equal to one. -/
theorem scalarCharacter_eq_one_of_upper_kernel
    (d : Subgroup.centralizer (N : Set Ω)) (hd : (d : Ω) ∈ P.upper.ker) :
    P.scalarCharacter d = 1 := by
  apply Units.ext
  have hdeg : (P.upperDimension : cyclotomicClosure) ≠ 0 :=
    Nat.cast_ne_zero.mpr P.upperDimension_pos.ne'
  apply mul_left_cancel₀ hdeg
  rw [← P.upper_scalar_trace]
  change LinearMap.trace cyclotomicClosure _ (P.upper (d : Ω)) = _
  rw [show P.upper (d : Ω) = 1 from hd]
  simp

end CyclotomicMatchedPairData

namespace ScalarCharacterDescent

variable {K G Q D E V : Type*} [Field K] [Group G] [Group Q] [Group D] [Group E]
  [AddCommGroup V] [Module K V]

/-- Descend the actual scalar homomorphism; no choice-dependent values remain. -/
def character (f : D →* E) (hf : Function.Surjective f)
    (μ : D →* Kˣ) (hμ : f.ker ≤ μ.ker) : E →* Kˣ :=
  f.liftOfSurjective hf ⟨μ, hμ⟩

@[simp] theorem character_apply (f : D →* E) (hf : Function.Surjective f)
    (μ : D →* Kˣ) (hμ : f.ker ≤ μ.ker) (d : D) :
    character f hf μ hμ (f d) = μ d :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

/-- The scalar equation holds on the complete descended image, using only
the original scalar equation and the actual commuting group maps. -/
theorem scalar_action (q : G →* Q) (hq : Function.Surjective q)
    (R : Representation K G V) (hR : q.ker ≤ R.ker)
    (i : D →* G) (j : E →* Q) (f : D →* E) (hf : Function.Surjective f)
    (hcomm : ∀ d, j (f d) = q (i d))
    (μ : D →* Kˣ) (hμ : f.ker ≤ μ.ker)
    (hscalar : ∀ (d : D) (v : V), R (i d) v = (μ d : K) • v)
    (e : E) (v : V) :
    RepresentationSurjectiveDescent.descend q hq R hR (j e) v =
      (character f hf μ hμ e : K) • v := by
  obtain ⟨d, rfl⟩ := hf e
  rw [hcomm, RepresentationSurjectiveDescent.descend_apply, character_apply, hscalar]

end ScalarCharacterDescent
end Feit
