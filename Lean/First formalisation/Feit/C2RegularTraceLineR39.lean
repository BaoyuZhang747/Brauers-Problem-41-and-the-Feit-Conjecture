import Feit.TraceAdditiveCharacterTransportR2
import Feit.ComplementQuotientLines

/-! The literal sum of the two simple-root coordinates in the odd-C2 Borel.
The coordinate homomorphism/surjectivity and its field covariance are the
original root-group inputs; the character, its field and fixedness are derived.
No carrier, extension, centralizer or common-return conclusion is an input. -/
noncomputable section
namespace Feit.C2RegularTraceLineR39

variable {F U : Type*} [Field F] [Group U]
  (coordinates : U →* Multiplicative (F × F))

/-- Add the two original simple-root coordinates. -/
def rootSum : U →* Multiplicative F where
  toFun u := Multiplicative.ofAdd
    ((coordinates u).toAdd.1 + (coordinates u).toAdd.2)
  map_one' := by
    apply Multiplicative.toAdd.injective
    change (coordinates 1).toAdd.1 + (coordinates 1).toAdd.2 = 0
    rw [map_one]
    exact add_zero 0
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    change (coordinates (u * v)).toAdd.1 + (coordinates (u * v)).toAdd.2 =
      ((coordinates u).toAdd.1 + (coordinates u).toAdd.2) +
        ((coordinates v).toAdd.1 + (coordinates v).toAdd.2)
    rw [map_mul]
    change ((coordinates u).toAdd.1 + (coordinates v).toAdd.1) +
      ((coordinates u).toAdd.2 + (coordinates v).toAdd.2) = _
    abel

theorem rootSum_surjective (hc : Function.Surjective coordinates) :
    Function.Surjective (rootSum coordinates) := by
  intro x
  obtain ⟨u, hu⟩ := hc (Multiplicative.ofAdd (x.toAdd, 0))
  refine ⟨u, ?_⟩
  apply Multiplicative.toAdd.injective
  change (coordinates u).toAdd.1 + (coordinates u).toAdd.2 = x.toAdd
  rw [hu]
  exact add_zero _

variable (p : ℕ) [Fact p.Prime] [Finite F] [Algebra (ZMod p) F]

/-- The same fixed primitive-root trace character used in the manuscript. -/
def traceLine : U →* ℂˣ :=
  (FiniteAdditiveCharacterFieldR2.traceLinearCharacter p F).comp (rootSum coordinates)

theorem traceLine_field (hc : Function.Surjective coordinates) :
    characterField (fun u => (traceLine coordinates p u : ℂ)) = cyclotomicField p := by
  change characterField ((fun x : Multiplicative F =>
    (FiniteAdditiveCharacterFieldR2.traceLinearCharacter p F x : ℂ)) ∘
      rootSum coordinates) = _
  rw [characterField_comp_eq_of_surjective _ _ (rootSum_surjective coordinates hc),
    FiniteAdditiveCharacterFieldR2.traceLinearCharacter_field]

theorem traceLine_fixed (phi : MulAut U) (sigma : F ≃ₐ[ZMod p] F)
    (hc : ∀ u : U, (coordinates (phi u)).toAdd =
      (sigma (coordinates u).toAdd.1, sigma (coordinates u).toAdd.2)) (u : U) :
    traceLine coordinates p (phi u) = traceLine coordinates p u := by
  change FiniteAdditiveCharacterFieldR2.traceLinearCharacter p F
    (Multiplicative.ofAdd ((coordinates (phi u)).toAdd.1 +
      (coordinates (phi u)).toAdd.2)) = _
  rw [hc u]
  change FiniteAdditiveCharacterFieldR2.traceLinearCharacter p F
    (Multiplicative.ofAdd (sigma (coordinates u).toAdd.1 +
      sigma (coordinates u).toAdd.2)) = _
  rw [← map_add sigma]
  exact TraceAdditiveCharacterTransportR2.traceLinearCharacter_algEquiv p F sigma _

end Feit.C2RegularTraceLineR39
