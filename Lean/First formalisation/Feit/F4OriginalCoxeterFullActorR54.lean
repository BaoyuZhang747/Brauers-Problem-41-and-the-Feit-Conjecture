import Feit.F4OriginalCoxeterMatchedR30
import Feit.F4OriginalCharacterInertiaR30

/-! Same original F4 Coxeter raw callers, with the literal ambient pair
identified at the full character stabilizer. The internal bridge retains
the same matrices. No family conclusion or matched pair is a raw input to
either original caller. Actual source population remains separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.F4OriginalCoxeterFullActorR54
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open F4OriginalCoxeterUpperR30 F4OriginalCoxeterLowerR30
open F4CoxeterCyclicLowerR30 F4CoxeterCoefficientRowsR30

section Bridge
variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hr : 0 < 2 * f)
  [Fintype (fixed sigma (2 * f))]
  (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
  (chi : Irr (fixed sigma (2 * f)))
local notation "phi" => automorphism sigma (2 * f) hr

/-- Internal packaging of an already constructed original pair; it is not
a published source premise or a family factory field. -/
def realization (hinv : ∀ g, chi (phi g) = chi g)
    {H : Subgroup (Ambient phi)}
    (P : CyclotomicMatchedPairData (normal phi) H
      (chi.realization.pullbackOfEquiv (normalEquiv phi).symm)
      (conjugationImage (normal phi))) :
    CyclotomicMatchedPairRealization (fixed sigma (2 * f))
      chi.realization (characterStabilizer chi) where
  ambient := Ambient phi
  normal := normal phi
  lower := H
  normalEquiv := (normalEquiv phi).symm
  actionGroup := conjugationImage (normal phi)
  pair := P
  action_image := F4OriginalCharacterInertiaR30.stable_action_image sigma f hr A chi hinv

@[simp] theorem realization_upper (hinv : ∀ g, chi (phi g) = chi g)
    {H : Subgroup (Ambient phi)}
    (P : CyclotomicMatchedPairData (normal phi) H
      (chi.realization.pullbackOfEquiv (normalEquiv phi).symm)
      (conjugationImage (normal phi))) :
    (realization sigma f hr A chi hinv P).pair.upper = P.upper := rfl

@[simp] theorem realization_lower (hinv : ∀ g, chi (phi g) = chi g)
    {H : Subgroup (Ambient phi)}
    (P : CyclotomicMatchedPairData (normal phi) H
      (chi.realization.pullbackOfEquiv (normalEquiv phi).symm)
      (conjugationImage (normal phi))) :
    (realization sigma f hr A chi hinv P).pair.lower = P.lower := rfl

include A in
/-- A derived Conclusion is consumed internally by both raw callers below. -/
theorem of_conclusion (h : F4OriginalCoxeterMatchedR30.Conclusion sigma f hr chi) :
    Nonempty (CyclotomicMatchedPairRealization (fixed sigma (2 * f))
      chi.realization (characterStabilizer chi)) := by
  obtain ⟨hinv, H, ⟨P⟩⟩ := h
  exact ⟨realization sigma f hr A chi
    (hinv ⟨phi, Subgroup.mem_zpowers phi⟩) P⟩
end Bridge

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

universe u
variable (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L] [IsAlgClosed L]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
  (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
  (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
  (f : ℕ) (hr : 0 < 2 * f) [Fintype (fixed (pointEnd L sigma) (2 * f))]
  (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition (pointEnd L sigma) f hr)
  {Borels : Type*} (D : G2CoxeterOriginalGalleryR29.Geometry (B := Borels) (pointEnd L sigma) f hr)

include hLang hDomain A in
theorem nonreal_relation
    (xi : (cyclotomicField 12)ˣ) (hxi : NonrealPhase xi)
    (z : fixed (pointEnd L sigma) 1) (hz : orderOf z = 12)
    (chi : Irr (fixed (pointEnd L sigma) (2 * f)))
    (hchi : chi.field ≤ cyclotomicField 12)
    (U : UniformCohomologyInput.{u} D (cyclotomicField 12)
      (cyclotomicField_le_closure (by decide)) twelfth_I_mem xi twelfthFactor chi)
    (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) (2 * f) hr)))
    (hBN : BrauerRealisationInput (normal (automorphism (pointEnd L sigma) (2 * f) hr)))
    (hBQ : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) (2 * f) hr) ⧸
      normal (automorphism (pointEnd L sigma) (2 * f) hr)))
    (hBH : ∀ H : Subgroup (Ambient (automorphism (pointEnd L sigma) (2 * f) hr)),
      BrauerRealisationInput H) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) (2 * f))
      chi.realization (characterStabilizer chi)) := by
  apply of_conclusion (pointEnd L sigma) f hr A chi
  exact F4OriginalCoxeterMatchedR30.nonreal_matched
    F L G sigma hLang hDomain f hr A D xi hxi z hz chi hchi U hBA hBN hBQ hBH

include hLang hDomain A in
theorem b2_relation (j : Fin 3)
    (z : fixed (pointEnd L sigma) 1) (hz : orderOf z = 8)
    (chi : Irr (fixed (pointEnd L sigma) (2 * f))) (hchi : chi.field = ⊥)
    (U : UniformCohomologyInput.{u} D (cyclotomicField 8)
      (cyclotomicField_le_closure (by decide)) eighth_I_mem (-1)
      (eighthRoot ^ (j.val + 1)) chi)
    (hBA : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) (2 * f) hr)))
    (hBN : BrauerRealisationInput (normal (automorphism (pointEnd L sigma) (2 * f) hr)))
    (hBQ : BrauerRealisationInput (Ambient (automorphism (pointEnd L sigma) (2 * f) hr) ⧸
      normal (automorphism (pointEnd L sigma) (2 * f) hr)))
    (hBH : ∀ H : Subgroup (Ambient (automorphism (pointEnd L sigma) (2 * f) hr)),
      BrauerRealisationInput H) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) (2 * f))
      chi.realization (characterStabilizer chi)) := by
  apply of_conclusion (pointEnd L sigma) f hr A chi
  exact F4OriginalCoxeterMatchedR30.b2_matched
    F L G sigma hLang hDomain f hr A D j z hz chi hchi U hBA hBN hBQ hBH

end Feit.F4OriginalCoxeterFullActorR54
