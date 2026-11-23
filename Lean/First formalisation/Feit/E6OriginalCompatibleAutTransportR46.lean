import Feit.E6OriginalParabolicCoverWitnessR46
import Feit.CentralInflationTransportR34

/-! The SAME common return on literal full Aut(N) and the actual image of
its original parabolic actor. Both characters are pulled back along the
same actor equivalence. One line from the original A/S quotient acts on
both; its lower action is proved to be the restriction of its upper action.
No new chosen return character or independently matched pair is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6OriginalCompatibleAutTransportR46
open CentralInflationTransportR34 E6OriginalParabolicCoverWitnessR46 VirtualFiberProduct

variable {A N : Type} [Group A] [Finite A] [Group N] [Finite N]
  (S H : Subgroup A) [S.Normal] (e : A ≃* MulAut N)

local instance finiteAut : Finite (MulAut N) :=
  Finite.of_injective (fun a : MulAut N => (a : N → N))
    (fun a b h => MulEquiv.ext (congrFun h))

def upper (X : OrdinaryIrreducibleCharacter A) :
    OrdinaryIrreducibleCharacter (MulAut N) :=
  X.pullback e.symm.toMonoidHom e.symm.surjective

def commonLine (a : A ⧸ S →* ℂˣ) : MulAut N →* ℂˣ :=
  a.comp ((QuotientGroup.mk' S).comp e.symm.toMonoidHom)

theorem lower_inverse_coe (b : lowerActor H e) :
    e.symm (b : MulAut N) = ((e.subgroupMap H).symm b : A) := by
  apply e.injective
  rw [e.apply_symm_apply]
  exact (congrArg Subtype.val ((e.subgroupMap H).apply_symm_apply b)).symm

theorem commonLine_lower (a : A ⧸ S →* ℂˣ) :
    (commonLine S e a).comp (lowerActor H e).subtype =
      (a.comp ((QuotientGroup.mk' S).comp H.subtype)).comp
        (e.subgroupMap H).symm.toMonoidHom := by
  apply MonoidHom.ext
  intro b
  change a (QuotientGroup.mk' S (e.symm (b : MulAut N))) =
    a (QuotientGroup.mk' S ((e.subgroupMap H).symm b : A))
  rw [lower_inverse_coe H e b]

theorem upper_irr (X : OrdinaryIrreducibleCharacter A) :
    Irr.ofOrdinary (upper e X) = pullbackIrr e.symm (Irr.ofOrdinary X) := by
  apply Irr.ext
  intro a
  rw [pullbackIrr_apply]
  rfl

theorem lower_irr (Y : OrdinaryIrreducibleCharacter H) :
    Irr.ofOrdinary (actorExtension H e Y) =
      pullbackIrr (e.subgroupMap H).symm (Irr.ofOrdinary Y) := by
  apply Irr.ext
  intro a
  exact (pullbackIrr_apply (e.subgroupMap H).symm (Irr.ofOrdinary Y) a).symm

/-- Compatible Galois actions with one and the same actual quotient line. -/
theorem original_full_aut_common_return
    (X : OrdinaryIrreducibleCharacter A) (Y : OrdinaryIrreducibleCharacter H)
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H)
    (hAut : BrauerRealisationInput (MulAut N))
    (hLower : BrauerRealisationInput (lowerActor H e))
    (hreturn : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ a : A ⧸ S →* ℂˣ,
        Irr.galoisConjugate hA sigma (Irr.ofOrdinary X) =
          (Irr.ofOrdinary X).twist (a.comp (QuotientGroup.mk' S)) ∧
        Irr.galoisConjugate hH sigma (Irr.ofOrdinary Y) =
          (Irr.ofOrdinary Y).twist
            (a.comp ((QuotientGroup.mk' S).comp H.subtype))) :
    ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ a : A ⧸ S →* ℂˣ,
        Irr.galoisConjugate hAut sigma (Irr.ofOrdinary (upper e X)) =
          (Irr.ofOrdinary (upper e X)).twist (commonLine S e a) ∧
        Irr.galoisConjugate hLower sigma (Irr.ofOrdinary (actorExtension H e Y)) =
          (Irr.ofOrdinary (actorExtension H e Y)).twist
            ((commonLine S e a).comp (lowerActor H e).subtype) := by
  intro sigma
  obtain ⟨a,hX,hY⟩ := hreturn sigma
  refine ⟨a,?_,?_⟩
  · rw [upper_irr]
    exact pullback_return e.symm (Irr.ofOrdinary X) hAut hA sigma
      (a.comp (QuotientGroup.mk' S)) hX
  · rw [lower_irr, commonLine_lower]
    exact pullback_return (e.subgroupMap H).symm (Irr.ofOrdinary Y) hLower hH sigma
      (a.comp ((QuotientGroup.mk' S).comp H.subtype)) hY

/-- The transported common line kills the actual original inner elements. -/
theorem commonLine_inner (pi : N →* S)
    (hinner : ∀ n, e (pi n : A) = MulAut.conj n)
    (a : A ⧸ S →* ℂˣ) (n : N) :
    commonLine S e a (MulAut.conj n) = 1 := by
  change a (QuotientGroup.mk' S (e.symm (MulAut.conj n))) = 1
  rw [← hinner n, e.symm_apply_apply]
  have hz : QuotientGroup.mk' S (pi n : A) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (pi n).property
  rw [hz,map_one]

end Feit.E6OriginalCompatibleAutTransportR46
