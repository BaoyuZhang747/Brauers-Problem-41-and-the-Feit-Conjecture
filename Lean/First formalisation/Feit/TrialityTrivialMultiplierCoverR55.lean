import Feit.TrialityOriginalCoverSourceConditionR55
import Feit.FixedCoverDerivedR36

/-! Use the precise trivial-multiplier input cited for 3D4(q) to identify
the actual finite universal cover through its own projection. This removes
an independently supplied isomorphism to the cover. The simple-group model
identification and actual raw character population are still explicit.
No classification or multiplier computation is reconstructed here. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityTrivialMultiplierCoverR55
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

def coverEquiv (S : NonabelianFiniteSimpleGroup.{0})
    (C : FiniteUniversalCover S)
    (hM : FixedCoverDerivedR36.TrivialMultiplierInput S.Carrier) :
    C.Carrier ≃* S.Carrier := by
  letI : Group.IsPerfect C.Carrier := C.cover.perfect
  exact MulEquiv.ofBijective C.cover.projection
    ⟨hM C.Carrier C.cover.projection C.cover.surjective C.cover.central_kernel,
      C.cover.surjective⟩

@[simp] theorem coverEquiv_apply (S : NonabelianFiniteSimpleGroup.{0})
    (C : FiniteUniversalCover S)
    (hM : FixedCoverDerivedR36.TrivialMultiplierInput S.Carrier) (x : C.Carrier) :
    coverEquiv S C hM x = C.cover.projection x := rfl

theorem has_source (k : Type) [Field k]
    (G : Grp (Over (Spec (CommRingCat.of k)))) (F : End G)
    [Fintype (fixedPoints k F)]
    (S : NonabelianFiniteSimpleGroup.{0}) (C : FiniteUniversalCover S)
    (e : fixedPoints k F ≃* S.Carrier)
    (hM : FixedCoverDerivedR36.TrivialMultiplierInput S.Carrier)
    (hcases : ∀ chi : Irr (fixedPoints k F),
      TrialityAllOriginalCasesR55.RawCase k G F chi) : HasCyclotomicSource S :=
  TrialityOriginalCoverSourceConditionR55.has_source
    k G F S C (e.trans (coverEquiv S C hM).symm) hcases

end Feit.TrialityTrivialMultiplierCoverR55
