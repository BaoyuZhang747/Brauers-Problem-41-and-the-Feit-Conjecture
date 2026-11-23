import Feit.CentralQuotientFixedObstruction
import Mathlib.Algebra.Group.Even

/-! The original diagonal square gate uses the SAME primitive 2eta lift.
Its injection, Frobenius covariance and projection-of-square identity are
internal geometric data. The finite fixed-point image is not assumed to
surject, and membership in it is derived from the retained obstruction. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OriginalDiagonalSquareGateR55
open CentralQuotientFixedObstruction

variable {G K : Type*} [Group G] [CommGroup K]

theorem original_square_gate
    (C : Subgroup G) [C.Normal] (F : G →* G)
    (hfix : ∀ c ∈ C, F c = c) (hcentral : C ≤ Subgroup.center G)
    (f : K →* K) (mu : K →* G) (hmu : Function.Injective mu)
    (hF : ∀ c, F (mu c) = mu (f c))
    (eta : sourceFixed f →* targetFixed C F hfix)
    (hproject : ∀ a : sourceFixed f, ∀ c : K, c * c = (a : K) →
      QuotientGroup.mk' C (mu c) = (eta a).val)
    (hroots : ∀ a : sourceFixed f, ∃ c : K, c * c = (a : K))
    (a : sourceFixed f) :
    eta a ∈ (fixedProjection C F hfix).range ↔ IsSquare a := by
  constructor
  · intro ha
    obtain ⟨c, hc⟩ := hroots a
    have ho : obstruction C F hfix hcentral (eta a) = 1 := by
      change eta a ∈ (obstruction C F hfix hcentral).ker
      rw [obstruction_kernel]
      exact ha
    have hd : F (mu c) * (mu c)⁻¹ = 1 := by
      rw [← obstruction_eq_difference C F hfix hcentral (eta a) (mu c)
        (hproject a c hc)]
      exact congrArg Subtype.val ho
    have hfc : f c = c := hmu ((hF c).symm.trans (mul_inv_eq_one.mp hd))
    refine ⟨⟨c, hfc⟩, ?_⟩
    exact Subtype.ext hc.symm
  · rintro ⟨c, rfl⟩
    have hc : F (mu (c : K)) = mu (c : K) :=
      (hF c).trans (congrArg mu c.property)
    refine ⟨⟨mu c, hc⟩, ?_⟩
    apply Subtype.ext
    exact hproject (c * c) c rfl

end Feit.E7OriginalDiagonalSquareGateR55
