import Feit.G2OriginalPrincipalMatchedR28
import Feit.G2OriginalCoxeterConclusionR29
import Feit.G2PlusAllParityR43
import Feit.ComponentRealizationAssembly

/-!
The original characteristic-three unipotent union for the G2 family.

The published classification is the explicit alternative: membership in the
original principal series, one of the three original Coxeter cuspidals, or
the original G2[1]. The three raw dictionaries below are independent of that
classification and contain the original flag, cohomology and modular input.
No extension on the full automorphism group or matched pair is supplied.

All conclusions use the SAME original fixed group and character. The two
cuspidal endpoints give all automorphisms; native restriction converts that
to the literal character stabilizer, matching the principal endpoint.
Nonunipotent series are intentionally absent from this intermediate union.
-/
noncomputable section
set_option Elab.async false

namespace Feit.G2CharacteristicThreeUnipotentR43
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open EndomorphismFixedPeriodR11 G2OriginalPrincipalInterfacesR28
open CyclicAutomorphismAmbient

universe u

/-- A full-automorphism pair retains the actual prescribed character after
restriction to its literal automorphism stabilizer. -/
private def at_character_stabilizer {S : Type} [Group S]
    (chi : Irr S) (P : CyclotomicMatchedPairRealization S chi.realization ⊤) :
    CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi) :=
  P.restrictTo (characterStabilizer chi) le_top (by
    intro t n
    simpa only [MulAut.conj_apply] using Irr.apply_conj chi n t)

/-- The explicit six-plus-three-plus-one original unipotent classification
gives the full character-stabilizer relation in characteristic three. -/
theorem original_unipotent_relation
    (F L : Type) [instF : Field F] [instFinF : Fintype F]
    [instL : Field L] [instAlg : Algebra F L] [instClosed : IsAlgClosed L]
    (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hFinite : FiniteModelSteinbergGeneralR11.FiniteFixedStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (recognition : fixed (pointEnd L sigma) 1 ≃* MulAut G2ProjectiveSixModelR26.PSL)
    (f : ℕ) (hf : 0 < f)
    [instFinS : Fintype (fixed (pointEnd L sigma) (2 * f))]
    (D : FlagGeometry (pointEnd L sigma) f (Nat.mul_pos (by decide) hf))
    (hq : 1 < (3 : ℚ) ^ f)
    (A : AutomorphismRecognition (pointEnd L sigma) f (Nat.mul_pos (by decide) hf))
    (R : PrimitiveRecognition (pointEnd L sigma) f (Nat.mul_pos (by decide) hf) D hq)
    (hcard : Nat.card (fixed (pointEnd L sigma) (2 * f)) =
      (3 ^ f) ^ 6 * ((3 ^ f) ^ 2 - 1) * ((3 ^ f) ^ 6 - 1))
    (Borels : Type*)
    (DC : G2CoxeterOriginalGalleryR29.Geometry (B := Borels)
      (pointEnd L sigma) f (Nat.mul_pos (by decide) hf))
    (xi : Fin 3 → (cyclotomicField 3)ˣ)
    (hxi : ∀ j, ((xi j : cyclotomicField 3) : ℂ) = -1 ∨
      ((xi j : cyclotomicField 3) : ℂ) = (G2FixedSixCharacterR26.zeta3 : ℂ) ∨
      ((xi j : cyclotomicField 3) : ℂ) = (G2FixedSixCharacterR26.zeta3 : ℂ) ^ 2)
    (coxeter : Fin 3 → Irr (fixed (pointEnd L sigma) (2 * f)))
    (hCField : ∀ j, (coxeter j).field ≤ cyclotomicField 3)
    (UC : ∀ j, G2OriginalCoxeterConclusionR29.UniformCohomologyInput.{u}
      DC (xi j) (coxeter j))
    (plus : Irr (fixed (pointEnd L sigma) (2 * f))) (hPlusRat : plus.field = ⊥)
    (hPlusInv : ∀ g, plus (automorphism (pointEnd L sigma) (2 * f)
      (Nat.mul_pos (by decide) hf) g) = plus g)
    (hOdd : G2PlusOddExceptionalInputR29.Input (pointEnd L sigma) f
      (Nat.mul_pos (by decide) hf) plus)
    (hDM : ∀ (ell : ℕ) [Fact ell.Prime] (C : GlobalBrauerResidueConvention ell),
      DudasMallePrincipalExtensionInputR30.Input C)
    (hSerre : ∀ (ell : ℕ) [Fact ell.Prime] (C : GlobalBrauerResidueConvention ell),
      C.SerreLatticeIndependenceInput)
    (hMember : Even f → G2PlusPrincipalBlockAvailabilityInputR30.Input
      (pointEnd L sigma) f (Nat.mul_pos (by decide) hf) plus)
    (hRee : ∀ b : ℕ, 0 < b → Odd b → b ∣ 2 * f →
      Nat.card (fixed (pointEnd L sigma) b) =
        (3 ^ b) ^ 3 * (3 ^ b - 1) * ((3 ^ b) ^ 3 + 1))
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T)
    (chi : Irr (fixed (pointEnd L sigma) (2 * f)))
    (hclass : Principal (pointEnd L sigma) f (Nat.mul_pos (by decide) hf) D chi ∨
      (∃ j : Fin 3, chi = coxeter j) ∨ chi = plus) :
    Nonempty (CyclotomicMatchedPairRealization (fixed (pointEnd L sigma) (2 * f))
      chi.realization (characterStabilizer chi)) := by
  rcases hclass with hprincipal | hcoxeter | hplus
  · exact @G2OriginalPrincipalMatchedR28.principal_realization
      F L instF instFinF instL instAlg instClosed G sigma hLang hFinite hDomain
      recognition f hf instFinS D hq A R hcard (hBrauer _) (fun H => hBrauer _)
      (hBrauer _) (hBrauer _) chi hprincipal
  · obtain ⟨j, rfl⟩ := hcoxeter
    obtain ⟨P⟩ := G2OriginalCoxeterConclusionR29.original_realization
      F L G sigma hLang hFinite hDomain recognition f hf Borels DC A hcard
      (xi j) (hxi j) (coxeter j) (hCField j) (UC j)
      (hBrauer _) (hBrauer _) (hBrauer _) (fun H => hBrauer _)
    exact ⟨at_character_stabilizer (coxeter j) P⟩
  · subst chi
    obtain ⟨P, _⟩ := G2PlusAllParityR43.original_realization
      (pointEnd L sigma) f hf A recognition plus hPlusRat hPlusInv hcard
      hOdd hDM hSerre hMember hRee hBrauer
    exact ⟨at_character_stabilizer plus P⟩

end Feit.G2CharacteristicThreeUnipotentR43
