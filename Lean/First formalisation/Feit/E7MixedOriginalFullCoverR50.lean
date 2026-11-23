import Feit.E7NaturalFullActorCoverR43
import Feit.E7OrderSixOriginalFullActorR48

/-! Same-character transport for the original mixed-nine construction.
The matched pair is an INTERNAL output of the original derived-group producer.
Its full action is supplied either by the literal field/diagonal lifts below,
or by the already derived original-image equality through the same `spin`.
Neither an original geometric application nor an exact sqrt(3) field is claimed.
The universal cover is the original cover; no new universal-property input is used. -/

noncomputable section
set_option Elab.async false
namespace Feit.E7MixedOriginalFullCoverR50
open UniversalSemidirectPullback

universe u
variable {S A U : Type u} [Group S] [Fintype S] [Group A] [Finite A]
  [Group U] [Finite U]
  {K H : Subgroup A} [K.Normal]
  (spin : S ≃* K)

/-- The structural normal form and actual lifts construct the image equality. -/
theorem original_action_top
    (phi delta : MulAut S)
    (hform : B3PairedStabilizerR44.InnerFieldDiagonalNormalForm phi delta)
    (fieldLift diagonalLift : A)
    (hfield : ∀ s : S, (spin (phi s) : A)=fieldLift*(spin s : A)*fieldLift⁻¹)
    (hdiagonal : ∀ s : S, (spin (delta s) : A)=diagonalLift*(spin s : A)*diagonalLift⁻¹) :
    (conjugationImage K).map (MulAut.congr spin.symm).toMonoidHom=⊤ :=
  E7OrderSixOriginalFullActorR48.original_action_top K spin phi delta hform
    fieldLift diagonalLift hfield hdiagonal

/-- Internal image transport; the original caller must derive `htop`. -/
theorem original_action_surjective
    (htop : (conjugationImage K).map (MulAut.congr spin.symm).toMonoidHom=⊤) :
    Function.Surjective (conjugationAction K) := by
  intro b
  have hb : (MulAut.congr spin.symm) b ∈
      (conjugationImage K).map (MulAut.congr spin.symm).toMonoidHom := by
    rw [htop]
    trivial
  obtain ⟨c, hc, hcb⟩ := hb
  obtain ⟨g, hg⟩ := hc
  refine ⟨g, ?_⟩
  apply (MulAut.congr spin.symm).injective
  exact (congrArg (MulAut.congr spin.symm) hg).trans hcb

include spin in
theorem original_normal_center (hS : Subgroup.center S=⊥) :
    Subgroup.center K=⊥ := by
  apply le_antisymm ?_ bot_le
  intro k hk
  have hs : spin.symm k ∈ Subgroup.center S := by
    apply Subgroup.mem_center_iff.mpr
    intro s
    apply spin.injective
    simpa only [map_mul, spin.apply_symm_apply] using
      (Subgroup.mem_center_iff.mp hk (spin s))
  have he : spin.symm k=1 := by simpa only [hS, Subgroup.mem_bot] using hs
  have hk1 : k=1 := spin.symm.injective (he.trans (map_one spin.symm).symm)
  exact Subgroup.mem_bot.mpr hk1

variable (C : UniversalPerfectCentralCover U S)

def originalProjection : U →* K := spin.toMonoidHom.comp C.projection

theorem originalProjection_surjective : Function.Surjective (originalProjection spin C) :=
  spin.surjective.comp C.surjective

theorem originalProjection_central_kernel :
    (originalProjection spin C).ker≤Subgroup.center U := by
  intro x hx
  change spin (C.projection x)=1 at hx
  apply C.central_kernel
  change C.projection x=1
  apply spin.injective
  change spin (C.projection x)=spin 1
  simpa only [map_one] using hx

def originalCover (hS : Subgroup.center S=⊥) : UniversalPerfectCentralCover U K :=
  C.overCentralQuotient hS (originalProjection spin C)
    (originalProjection_surjective spin C) (originalProjection_central_kernel spin C)

@[simp] theorem originalCover_projection (hS : Subgroup.center S=⊥) (x : U) :
    (originalCover spin C hS).projection x=spin (C.projection x) := rfl

variable {theta : OrdinaryIrreducibleCharacter K}
  (Q : CyclotomicMatchedPairData K H theta (conjugationImage K))
  (rho : OrdinaryIrreducibleCharacter S) (chi : OrdinaryIrreducibleCharacter U)
  (htrace : ∀ s : S, theta.character (spin s)=rho.character s)
  (hcoverTrace : ∀ x : U, chi.character x=rho.character (C.projection x))
  (hS : Subgroup.center S=⊥)
  (htop : (conjugationImage K).map (MulAut.congr spin.symm).toMonoidHom=⊤)

include htrace hcoverTrace in
theorem original_inflation (x : U) :
    chi.character x=theta.character ((originalCover spin C hS).projection x) := by
  exact (hcoverTrace x).trans (htrace (C.projection x)).symm

include Q htrace hcoverTrace htop in
theorem original_cover_full_stabilizer :
    (conjugationImage (normalSubgroup K (originalCover spin C hS))).map
      (MulAut.congr (normalEquiv K (originalCover spin C hS)).symm).toMonoidHom=
        chi.automorphismStabilizer :=
  E7NaturalFullActorCoverR43.cover_action_image Q
    (original_action_surjective spin htop) (originalCover spin C hS)
    (original_normal_center spin hS) chi
    (original_inflation spin C rho chi htrace hcoverTrace hS)

def original_full_cover : CyclotomicMatchedPairRealization U chi chi.automorphismStabilizer :=
  E7NaturalFullActorCoverR43.realization Q
    (original_action_surjective spin htop) (originalCover spin C hS)
    (original_normal_center spin hS) chi
    (original_inflation spin C rho chi htrace hcoverTrace hS)

theorem original_full_cover_lower_field :
    (original_full_cover spin C Q rho chi htrace hcoverTrace hS htop).pair.alpha.field=
      Q.alpha.field :=
  E7NaturalFullActorCoverR43.realization_lower_field Q
    (original_action_surjective spin htop) (originalCover spin C hS)
    (original_normal_center spin hS) chi
    (original_inflation spin C rho chi htrace hcoverTrace hS)

set_option pp.maxSteps 20000 in
#check original_action_top
set_option pp.maxSteps 20000 in
#check original_cover_full_stabilizer
set_option pp.maxSteps 20000 in
#check original_full_cover
set_option pp.maxSteps 20000 in
#check original_full_cover_lower_field
end Feit.E7MixedOriginalFullCoverR50
