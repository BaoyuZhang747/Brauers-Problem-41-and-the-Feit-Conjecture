import Feit.OriginalAdjointQuotientInputR29
import Feit.LocalCyclotomicRestrictionR29

/-! The local character-value dictionary is derived from the actual quotient
and the original value-field inclusion. These local values are independent of
the chosen root and cyclotomic embedding, so the raw cohomology family can be
specified before either is selected. -/
noncomputable section
namespace Feit.OriginalAdjointLocalValuesR29
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftGeometryR14 (lower)
open CyclicLiftRestrictionR15 (lowerEquiv)

variable {S H Kv Ω : Type*} [Group S] [Fintype S] [Group H] [Finite H]
  [Field Kv] [Field Ω] [Algebra ℚ Kv] [Algebra ℚ Ω] [Algebra Kv Ω]
  (phi : MulAut S) (L : Subgroup S) (hL : L.map phi.toMonoidHom = L)
  (pi : L →* H) (psi : MulAut H) (lambda : Irr L) (thetaH : Irr H)
  (hquot : OriginalAdjointQuotientInputR29.Input phi L hL pi psi lambda thetaH)
  (K : IntermediateField ℚ ℂ) (hlambdaK : lambda.field ≤ K)

include hquot hlambdaK in
theorem value_mem (h : H) : thetaH h ∈ K := by
  obtain ⟨l, rfl⟩ := hquot.1 h
  rw [hquot.2.2]
  exact hlambdaK (mem_characterField (lambda : L → ℂ) l)

/-- The actual quotient-character values in the given local coefficient field. -/
def localValues (iK : K →ₐ[ℚ] Kv) (h : H) : Kv :=
  iK ⟨thetaH h, value_mem phi L hL pi psi lambda thetaH hquot K hlambdaK h⟩

theorem localValues_map (iK : K →ₐ[ℚ] Kv) (j : cyclotomicClosure →ₐ[ℚ] Ω)
    (hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
      j z = algebraMap Kv Ω (iK ⟨z, hz⟩)) (h : H) :
    algebraMap Kv Ω (localValues phi L hL pi psi lambda thetaH hquot K hlambdaK iK h) =
      j (thetaH.closureValue h) := by
  have hm : (thetaH.closureValue h : ℂ) ∈ K := by
    rw [Irr.closureValue_coe]
    exact value_mem phi L hL pi psi lambda thetaH hquot K hlambdaK h
  have hc := hcompat (thetaH.closureValue h) hm
  simpa only [localValues, Irr.closureValue_coe] using hc.symm

include hlambdaK in
theorem lower_field_le
    (theta : Irr (Subgroup.subgroupOf (lower phi L) (carrier phi L 1)))
    (htheta : ∀ l : L, theta (lowerEquiv phi L 1 l) = lambda l) : theta.field ≤ K := by
  apply characterField_le_iff.mpr
  intro n
  obtain ⟨l, rfl⟩ := (lowerEquiv phi L 1).surjective n
  rw [htheta]
  exact hlambdaK (mem_characterField (lambda : L → ℂ) l)

theorem lower_value_dictionary (iK : K →ₐ[ℚ] Kv) (j : cyclotomicClosure →ₐ[ℚ] Ω)
    (hcompat : ∀ (z : cyclotomicClosure) (hz : (z : ℂ) ∈ K),
      j z = algebraMap Kv Ω (iK ⟨z, hz⟩))
    (theta : Irr (Subgroup.subgroupOf (lower phi L) (carrier phi L 1)))
    (htheta : ∀ l : L, theta (lowerEquiv phi L 1 l) = lambda l) (l : L) :
    algebraMap Kv Ω (localValues phi L hL pi psi lambda thetaH hquot K hlambdaK iK (pi l)) =
      j (theta.closureValue (lowerEquiv phi L 1 l)) := by
  rw [localValues_map phi L hL pi psi lambda thetaH hquot K hlambdaK iK j hcompat]
  apply congrArg j
  apply Subtype.ext
  rw [Irr.closureValue_coe, Irr.closureValue_coe, htheta, hquot.2.2]

end Feit.OriginalAdjointLocalValuesR29
