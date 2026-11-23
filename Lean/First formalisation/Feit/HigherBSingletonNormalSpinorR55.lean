import Feit.HigherBSingletonOrthogonalFieldModelR55

/-! Restrict the precise split-form spinor map to the actual normal subgroup
of the already constructed SO semidirect field model. The GL3 determinant
formula and SL3 kernel membership follow from the literal third-plane
reflections, not from a supplied block-spinor outcome. Grove's reflection
norm and the retained SL3 perfectness input remain exact established inputs.
Identifying this kernel with the original Omega/S, its ambient normality,
and the original character/full-automorphism model remain INTERNAL. -/
noncomputable section
open scoped Classical MatrixGroups
set_option Elab.async false
namespace Feit.HigherBSingletonNormalSpinorR55
open Matrix HigherBSingletonSplitOrthogonalR55
open HigherBSingletonOrthogonalFieldModelR55 OddOrthogonalSpinorTorusR34

variable (k : Type) [Field k] [Finite k] (r : ℕ)
  (F : Type) [Field F] [Finite F] [Algebra F k] [Algebra.IsAlgebraic F k]
  (theta : orthogonal k r →* SquareClasses k)

/-- The map is the actual SO restriction transported through normalEquiv. -/
def spinor : normal k r F →* SquareClasses k :=
  (theta.comp (Subgroup.inclusion
    (show specialOrthogonal k r ≤ orthogonal k r from inf_le_left))).comp
      (CyclicAutomorphismAmbient.normalEquiv (fieldAutomorphism k r F)).symm.toMonoidHom

variable
  (hreflectionNorm : ∀ a, theta (HigherBSingletonThirdPlaneR55.reflection k r a) =
    QuotientGroup.mk' (powMonoidHom (α := kˣ) 2).range a)
  (hSL3 : Group.IsPerfect (SL(3, k)))

include hreflectionNorm hSL3 in
/-- Exactly the original hspin equation on the SAME iota and normal subtype. -/
theorem spinor_iota (g : GL (Fin 3) k) :
    spinor k r F theta ⟨iota k r F (g, 1), iota_mem_normal k r F _⟩ =
      QuotientGroup.mk' (powMonoidHom (α := kˣ) 2).range (GeneralLinearGroup.det g) := by
  change theta (HigherBSingletonThirdPlaneR55.block k r g) = _
  exact HigherBSingletonThirdPlaneR55.block_spinor k theta hreflectionNorm hSL3 g

include hreflectionNorm hSL3 in
/-- SL3 lies in this actual kernel; no identification with Omega is asserted. -/
theorem special_mem_kernel (M : SL(3, k)) :
    (⟨iota k r F (SpecialLinearGroup.toGL M, 1), iota_mem_normal k r F _⟩ :
      normal k r F) ∈ (spinor k r F theta).ker := by
  change spinor k r F theta
    ⟨iota k r F (SpecialLinearGroup.toGL M, 1), iota_mem_normal k r F _⟩ = 1
  rw [spinor_iota k r F theta hreflectionNorm hSL3]
  have hd : GeneralLinearGroup.det (SpecialLinearGroup.toGL M) = 1 := by
    apply Units.ext
    exact M.property
  rw [hd, map_one]

end Feit.HigherBSingletonNormalSpinorR55
