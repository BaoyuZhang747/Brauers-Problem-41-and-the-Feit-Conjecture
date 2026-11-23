import Feit.F4OriginalPrincipalInterfacesR29

/-! The genuine whole specialized extended Hecke algebra over Q(sqrt 2).
Geck (2000), section 1, Corollary 2.5, Examples 2.6 and 2.10, and
Theorem 2.11 provide its presentation and split decomposition at the
original positive specialization v^2=2^f. Semisimplicity by averaging is
the separately recorded standard consequence. The supplied B is the WHOLE
crossed algebra, not a selected corner. A normalized implementer is derived
by StableHeckeInvolutionFromSplitR30, and is not an input here. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4WholeCrossedHeckeInputR30
open EndomorphismFixedPeriodR11 StandardMatrixProductCornerR2
open F4OriginalPrincipalInterfacesR29 StableHeckeInvolutionInputR29

variable {X : Type*} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))] (D : FlagGeometry sigma f hr)
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (H : HeckeData sigma f hr D n)
  (B : Type*) [Ring B] [Algebra quadraticField B]
  {κ : Type*} [Fintype κ] [DecidableEq κ]
  (d : κ → Type*) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)]

/-- The SAME whole crossed algebra and diagram action, with genuine finite
matrix factors. The source interpretation supplies nonempty factor sizes. -/
def Input : Prop :=
  ∃ eta : MatrixProduct (K := quadraticField) n →ₐ[quadraticField] B,
    Function.Injective eta ∧ ∃ j : Bˣ, j ^ 2 = 1 ∧
      (∀ x, (j : B) * eta x * j.inv =
        eta (scalarDiagram quadraticField n H.decomposition H.diagram x)) ∧
      (∀ b : B, ∃ x y, b = eta x + eta y * (j : B)) ∧
      Nonempty (B ≃ₐ[quadraticField] MatrixProduct (K := quadraticField) d)

#check Input

end Feit.F4WholeCrossedHeckeInputR30
