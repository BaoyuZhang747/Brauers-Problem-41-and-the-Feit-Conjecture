import Feit.E6TwistedCuspidalOriginalWitnessR46
import Feit.E6OriginalCompatibleAutTransportR46
import Feit.E6OriginalInnerLiftR46
import Feit.E6FullAutomorphismModelTransportR46

/-! Twisted E6 involution clause(iv), original cuspidal branches.
The actual unique-cuspidal/Hecke/U-restriction inputs construct the SAME
upper and lower witnesses. The lower subgroup is the literal preimage in
the original cover, is proved proper, and has a rational character. Their
extensions on full Aut(N) and the actual lower actor have a common Galois
return line trivial on inner automorphisms. Published Brauer realisation
and the geometric identification of the preimage as parabolic remain
precise established inputs; no final matching or return is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedOriginalParabolicCompatibleR46
open E6TwistedTwoCommonReturnR45 MultiplicityOneTheoremR6
open E6TwistedTwoOriginalMatchedR45 E6TwistedOriginalBranchInputsR46
open CentralInflationGeometryR11 CentralInflationTransportR34
open E6OriginalParabolicCoverWitnessR46 E6OriginalCompatibleAutTransportR46
open E6FullAutomorphismModelTransportR46

local instance finiteAut {N : Type} [Group N] [Finite N] : Finite (MulAut N) :=
  Finite.of_injective (fun a : MulAut N => (a : N → N))
    (fun a b h => MulEquiv.ext (congrFun h))

/-- The literal lower preimage and the same transported upper/lower pair. -/
def ProperCompatibleConclusion {A N : Type} [Group A] [Finite A]
    [Group N] [Finite N] (S H : Subgroup A) [S.Normal]
    (pi : N →* S) (hpi : Function.Surjective pi)
    (chiN : OrdinaryIrreducibleCharacter N)
    (X0 : OrdinaryIrreducibleCharacter A) (Y0 : OrdinaryIrreducibleCharacter H)
    (hAut : BrauerRealisationInput (MulAut N))
    (hAutSub : ∀ U : Subgroup (MulAut N), BrauerRealisationInput U) : Prop :=
  ∃ e : A ≃* MulAut N,
    ∃ hinner : ∀ n, e (pi n : A) = MulAut.conj n,
    (∀ n, (upper e X0).character (MulAut.conj n) = chiN.character n) ∧
    ∃ hY : Representation.IsIrreducible
      ((Irr.ofOrdinary Y0).realization.representation.comp
        (Subgroup.inclusion (inf_le_right : S ⊓ H ≤ H))),
    parabolic S H pi < ⊤ ∧
    (coverLower S H pi hpi (Irr.ofOrdinary Y0) hY).field = ⊥ ∧
    (∀ n : parabolic S H pi,
      (actorExtension H e Y0).character
        ⟨MulAut.conj (n : N),inner_mem_lowerActor S H pi e hinner n⟩ =
        (coverLower S H pi hpi (Irr.ofOrdinary Y0) hY).character n) ∧
    ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ a : A ⧸ S →* ℂˣ,
        (∀ n, commonLine S e a (MulAut.conj n) = 1) ∧
        Irr.galoisConjugate hAut sigma (Irr.ofOrdinary (upper e X0)) =
          (Irr.ofOrdinary (upper e X0)).twist (commonLine S e a) ∧
        Irr.galoisConjugate (hAutSub (lowerActor H e)) sigma
          (Irr.ofOrdinary (actorExtension H e Y0)) =
          (Irr.ofOrdinary (actorExtension H e Y0)).twist
            ((commonLine S e a).comp (lowerActor H e).subtype)

private theorem assemble {A N : Type} [Group A] [Finite A] [Group N] [Finite N]
    (S H : Subgroup A) [S.Normal] (pi : N →* S) (hpi : Function.Surjective pi)
    (hproper : S ⊓ H < S) (chiN : OrdinaryIrreducibleCharacter N)
    (X0 : OrdinaryIrreducibleCharacter A) (Y0 : OrdinaryIrreducibleCharacter H)
    (hX : ∀ n, X0.character (pi n : A) = chiN.character n)
    (hY : Representation.IsIrreducible
      ((Irr.ofOrdinary Y0).realization.representation.comp
        (Subgroup.inclusion (inf_le_right : S ⊓ H ≤ H))))
    (hQ : (originalLower S H (Irr.ofOrdinary Y0) hY).field = ⊥)
    (e : A ≃* MulAut N) (hinner : ∀ n, e (pi n : A) = MulAut.conj n)
    (hA : BrauerRealisationInput A) (hH : BrauerRealisationInput H)
    (hAut : BrauerRealisationInput (MulAut N))
    (hAutSub : ∀ U : Subgroup (MulAut N), BrauerRealisationInput U)
    (hreturn : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      ∃ a : A ⧸ S →* ℂˣ,
        Irr.galoisConjugate hA sigma (Irr.ofOrdinary X0) =
          (Irr.ofOrdinary X0).twist (a.comp (QuotientGroup.mk' S)) ∧
        Irr.galoisConjugate hH sigma (Irr.ofOrdinary Y0) =
          (Irr.ofOrdinary Y0).twist
            (a.comp ((QuotientGroup.mk' S).comp H.subtype))) :
    ProperCompatibleConclusion S H pi hpi chiN X0 Y0 hAut hAutSub := by
  refine ⟨e,hinner,?_,hY,parabolic_proper S H pi hpi hproper,?_,?_,?_⟩
  · intro n
    change X0.character (e.symm (MulAut.conj n)) = chiN.character n
    rw [← hinner n,e.symm_apply_apply]
    exact hX n
  · exact (coverLower_field S H pi hpi (Irr.ofOrdinary Y0) hY).trans hQ
  · exact actorExtension_inner_character S H pi e hinner hpi Y0 hY
  · intro sigma
    obtain ⟨a,hupper,hlower⟩ := original_full_aut_common_return S H e X0 Y0 hA hH
      hAut (hAutSub (lowerActor H e)) hreturn sigma
    exact ⟨a,commonLine_inner S e pi hinner a,hupper,hlower⟩

/-- Original source caller, retaining the actual cuspidal lower trace. -/
theorem original_cuspidal_parabolic_compatible {A : Type} [Group A] [Finite A]
    (D H S : Subgroup A) [D.Normal] [S.Normal] [IsCyclic (A ⧸ D)]
    (hSD : S ≤ D) (hcover : S ⊔ H = ⊤) (hproper : S ⊓ H < S)
    (chi psi : Irr D) (R : CuspidalInput D H S hSD chi psi)
    [IsMulCommutative (D ⧸ S.subgroupOf D)]
    {T : Type} [Group T] (s : T) (hs : orderOf s = 2)
    (series : T → Set (Irr D))
    (hpartition : ∀ t v, ¬ IsConj t v → Disjoint (series t) (series v))
    (z : (D ⧸ S.subgroupOf D →* ℂˣ) → T)
    (hz : ∀ ell, ell ≠ 1 → orderOf (z ell) = 3)
    (hcentral : ∀ ell, ell ≠ 1 → z ell ∈ Subgroup.center T)
    (htwist : ∀ ell, ell ≠ 1 → ∀ c ∈ series s,
      c.twist (ell.comp (QuotientGroup.mk' (S.subgroupOf D))) ∈ series (s * z ell))
    (hmember : ∀ b, branch chi psi b ∈ series s)
    {N : Type} [Group N] [Finite N] [Group.IsPerfect N]
    (pi : N →* S) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (j : A →* MulAut S) (hj : Function.Injective j) (hjsurj : Function.Surjective j)
    (hconj : ∀ a x, (j a x : A) = a * (x : A) * a⁻¹)
    (lift : A →* MulAut N) (hlift : ∀ a n, pi (lift a n) = j a (pi n))
    (b : Bool) (chiN : OrdinaryIrreducibleCharacter N)
    (hchiN : ∀ n, chiN.character n = branch chi psi b
      ⟨(pi n : A), hSD (pi n).property⟩)
    (hA : BrauerRealisationInput A) (hD : BrauerRealisationInput D)
    (hH : BrauerRealisationInput H) (hDH : BrauerRealisationInput (D.subgroupOf H))
    (hCC : BrauerRealisationInput chiN.automorphismStabilizer)
    (hCSub : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U)
    (hAut : BrauerRealisationInput (MulAut N))
    (hAutSub : ∀ U : Subgroup (MulAut N), BrauerRealisationInput U) :
    ∃ (X0 : OrdinaryIrreducibleCharacter A) (Y0 : OrdinaryIrreducibleCharacter H),
      (∀ m : D.subgroupOf H, Y0.character (m : H) =
        (E6TwistedCuspidalLambdaR46.lambda R.projection R.hprojection R.line R.tau) m) ∧
      ProperCompatibleConclusion S H pi hpi chiN X0 Y0 hAut hAutSub := by
  obtain ⟨X0,Y0,hY0,hXs,hYirr,hQ,hreturn,e,he,hfull,XFull,hXFull,hXinner⟩ :=
    E6TwistedCuspidalOriginalWitnessR46.original_cuspidal_compatible_witnesses
      D H S hSD hcover hproper chi psi R s hs series hpartition z hz hcentral htwist hmember
      pi hpi hker j hj hjsurj hconj lift hlift b chiN hchiN hA hD hH hDH hCC hCSub
  let eFull : A ≃* MulAut N := e.trans (fullGroupEquiv chiN hfull)
  have heFull (a : A) : eFull a = lift a := he a
  have hinner (n : N) : eFull (pi n : A) = MulAut.conj n :=
    (heFull _).trans (E6OriginalInnerLiftR46.original_inner_lift S pi hpi hker j hconj lift hlift n)
  have hX (n : N) : X0.character (pi n : A) = chiN.character n :=
    (hXs ⟨(pi n : A),hSD (pi n).property⟩).trans (hchiN n).symm
  exact ⟨X0,Y0,hY0,assemble S H pi hpi hproper chiN X0 Y0 hX hYirr hQ
    eFull hinner hA hH hAut hAutSub hreturn⟩

end Feit.E6TwistedOriginalParabolicCompatibleR46
