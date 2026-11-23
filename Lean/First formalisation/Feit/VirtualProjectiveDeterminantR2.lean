import Feit.VirtualMultiplicitySignedDeterminantR2
import Feit.CocycleCoverSectionR2
import Feit.VirtualFiberProductTransport

/-!
# Constructing the signed determinant cochain on an actual finite cover

An actual ordinary representation on the scalar-factor cover defines actual
Hom multiplicity spaces. Their integral determinant is pulled back by the
scalar-one section. The coboundary and full quotient-kernel scalar law are
derived from those representations, rather than supplied as cochain data.
-/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Feit.VirtualProjectiveDeterminantR2
open CentralCocycleExtension ProjectiveCochains VirtualMultiplicity

variable {A Z B V : Type*} [Group A] [CommGroup Z] [Group B]
  [Finite A] [Finite Z]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (N : Subgroup A) [N.Normal] (α : NormalizedCentralCocycle (A ⧸ N) Z)
  (R : Representation ℂ (Extension N α) V)
  [Representation.IsIrreducible (R.comp (normal N α).subtype)]
  (hQ : BrauerRealisationInput (Extension N α ⧸ normal N α))
  (π : A →* B) (hπ : Function.Surjective π) (β : VirtualCharacter B)

/-- The virtual input genuinely factors through the specified source quotient. -/
def inputVirtual : VirtualCharacter (Extension N α) :=
  VirtualCharacter.inflate (π.comp (projection N α))
    (hπ.comp (projection_surjective N α)) β

omit [Finite A] [Finite Z] in
@[simp] theorem inputVirtual_character (x : Extension N α) :
    VirtualCharacter.character (inputVirtual N α π hπ β) x =
      VirtualCharacter.character β (π x.base) :=
  VirtualCharacter.character_inflate _ _ _ _

def multiplicity : VirtualCharacter (Extension N α ⧸ normal N α) :=
  characterMap (normal N α) R (inputVirtual N α π hπ β)

def cochain : (A ⧸ N) → cyclotomicClosureˣ :=
  sectionCochain N α (signedDeterminant (normal N α) R hQ (inputVirtual N α π hπ β))

@[simp] theorem cochain_one : cochain N α R hQ π hπ β 1 = 1 :=
  sectionCochain_one N α _

theorem cochain_isOfFinOrder (q : A ⧸ N) :
    IsOfFinOrder (cochain N α R hQ π hπ β q) :=
  sectionCochain_isOfFinOrder N α _ q

/-- The signed degree is the original normal character pairing, transported
through the explicit isomorphism with the embedded normal subgroup. -/
theorem degree_eq_source_pairing (ρ : Representation ℂ N V)
    (hρ : ∀ n, R (normalInclusion N α n) = ρ n) :
    (VirtualCharacter.degree (multiplicity N α R π hπ β) : ℂ) =
      characterInnerProduct ρ.character
        (fun n : N => VirtualCharacter.character β (π n.val)) := by
  rw [multiplicity, degree_eq_pairing]
  have hc (n : normal N α) :
      Representation.character (R.comp (normal N α).subtype) n =
        ρ.character ((normalEquiv N α).symm n) := by
    have he : normalInclusion N α ((normalEquiv N α).symm n) = n.val :=
      congrArg Subtype.val ((normalEquiv N α).apply_symm_apply n)
    change LinearMap.trace ℂ V (R n.val) = _
    rw [← he, hρ]
    rfl
  have hv (n : normal N α) :
      VirtualCharacter.character (inputVirtual N α π hπ β) n.val =
        VirtualCharacter.character β (π ((normalEquiv N α).symm n).val) := by
    rw [inputVirtual_character]
    have he : normalInclusion N α ((normalEquiv N α).symm n) = n.val :=
      congrArg Subtype.val ((normalEquiv N α).apply_symm_apply n)
    rw [← he]
    rfl
  rw [funext hc]
  simp only [hv]
  exact VirtualFiberProduct.pairing_comp_equiv (G := normal N α) (H := N)
    (normalEquiv N α).symm ρ.character
    (fun n : N => VirtualCharacter.character β (π n.val))

/-- The inverse factor with its actual signed multiplicity exponent. -/
theorem cochain_coboundary (ι : Z →* cyclotomicClosureˣ)
    (hcentral : ∀ z, R (centralInclusion N α z) =
      ((ι z : cyclotomicClosure) : ℂ) • (1 : Module.End ℂ V))
    (q r : A ⧸ N) :
    coboundary (cochain N α R hQ π hπ β) q r =
      ι (α q r) ^ (-VirtualCharacter.degree (multiplicity N α R π hπ β)) := by
  apply sectionCochain_coboundary
  intro z
  apply signedDeterminant_inflate_scalar
  · change π 1 = 1
    exact map_one π
  · exact hcentral z

/-- Every source quotient-kernel element acting by a scalar is covered. -/
theorem cochain_scalar (g : A) (hg : π g = 1) (e : cyclotomicClosureˣ)
    (hscalar : R (baseSection N α g) =
      ((e : cyclotomicClosure) : ℂ) • (1 : Module.End ℂ V)) :
    cochain N α R hQ π hπ β (QuotientGroup.mk' N g) =
      e ^ (-VirtualCharacter.degree (multiplicity N α R π hπ β)) := by
  rw [cochain, sectionCochain_mk]
  exact signedDeterminant_inflate_scalar (normal N α) R hQ
    (π.comp (projection N α)) (hπ.comp (projection_surjective N α))
    β (baseSection N α g) hg e hscalar

/-- Rationality is required on every source group value. It is not a
realizability assumption over the rational numbers. -/
theorem cochain_return [Representation.IsIrreducible R]
    (hG : BrauerRealisationInput (Extension N α))
    (hβ : ∀ a : A, ∃ t : ℚ, VirtualCharacter.character β (π a) = t)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ℓ : (Extension N α ⧸ normal N α) →* ℂˣ)
    (hR : Irr.galoisConjugate hG σ (Irr.ofOrdinary (ordinaryRealization R)) =
      (Irr.ofOrdinary (ordinaryRealization R)).twist
        (ℓ.comp (QuotientGroup.mk' (normal N α)))) (q : A ⧸ N) :
    unitAction σ.toRingEquiv (cochain N α R hQ π hπ β q) /
        cochain N α R hQ π hπ β q =
      LinearCharacterGalois.closure ℓ (quotientSection N α q) ^
        (-VirtualCharacter.degree (multiplicity N α R π hπ β)) := by
  apply signedDeterminant_return (normal N α) R hQ hG
    (inputVirtual N α π hπ β) _ σ ℓ hR
  intro x
  rw [inputVirtual_character]
  exact hβ x.base

end Feit.VirtualProjectiveDeterminantR2
