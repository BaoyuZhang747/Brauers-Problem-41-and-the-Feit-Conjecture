import Feit.BKNTInductiveCondition

/-!
# Actual simple-group model transport for the semantic conditions

Postcomposing a universal cover projection by a group isomorphism gives a
universal cover of the new simple-group model. The cover carrier, its group
law, ordinary characters, automorphisms and outer actions are unchanged.
Consequently both the concrete source condition and the concrete BKNT
inductive certificate transfer directly. No family tag or universal-cover
existence premise is introduced.

This is transport of the simple quotient model. It does not assert condition
transport between separately prescribed cover carriers.
-/

noncomputable section
namespace Feit

universe u

namespace UniversalPerfectCentralCover

variable {T S S' : Type u} [Group T] [Group S] [Group S']

/-- The same cover group, with its projection postcomposed by an actual
isomorphism. Universality is proved by pulling back the target projection. -/
def postcompose (C : UniversalPerfectCentralCover T S) (e : S ≃* S') :
    UniversalPerfectCentralCover T S' where
  projection := e.toMonoidHom.comp C.projection
  surjective := e.surjective.comp C.surjective
  central_kernel := by
    intro t ht
    apply C.central_kernel
    change C.projection t = 1
    change e (C.projection t) = 1 at ht
    apply e.injective
    simpa only [map_one] using ht
  perfect := C.perfect
  universal := by
    intro E _ p hp hc
    let q : E →* S := e.symm.toMonoidHom.comp p
    have hq : Function.Surjective q := e.symm.surjective.comp hp
    have hqc : q.ker ≤ Subgroup.center E := by
      intro x hx
      apply hc
      change p x = 1
      change e.symm (p x) = 1 at hx
      apply e.symm.injective
      simpa only [map_one] using hx
    obtain ⟨f, hf, huniq⟩ := C.universal E q hq hqc
    refine ⟨f, ?_, ?_⟩
    · ext t
      apply e.symm.injective
      have h := congrArg (fun h : T →* S => h t) hf
      change e.symm (p (f t)) = C.projection t at h
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply] using h
    · intro g hg
      apply huniq
      ext t
      change e.symm (p (g t)) = C.projection t
      have h := congrArg (fun h : T →* S' => h t) hg
      change p (g t) = e (C.projection t) at h
      rw [h, e.symm_apply_apply]

@[simp] theorem postcompose_projection_apply
    (C : UniversalPerfectCentralCover T S) (e : S ≃* S') (t : T) :
    (C.postcompose e).projection t = e (C.projection t) := rfl

end UniversalPerfectCentralCover

namespace FiniteUniversalCover

/-- The selected finite cover carrier is retained literally. -/
def postcompose {S S' : NonabelianFiniteSimpleGroup.{u}}
    (T : FiniteUniversalCover S) (e : S.Carrier ≃* S'.Carrier) :
    FiniteUniversalCover S' where
  Carrier := T.Carrier
  group := T.group
  finite := T.finite
  cover := T.cover.postcompose e

end FiniteUniversalCover

/-- Source certificates are independent of the presentation of the simple
quotient. The same finite cover and source witnesses suffice. -/
theorem hasCyclotomicSource_of_equiv
    {S S' : NonabelianFiniteSimpleGroup.{u}} (e : S.Carrier ≃* S'.Carrier)
    (h : HasCyclotomicSource S) : HasCyclotomicSource S' := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T.postcompose e, hT⟩

theorem hasCyclotomicSource_iff_of_equiv
    {S S' : NonabelianFiniteSimpleGroup.{u}} (e : S.Carrier ≃* S'.Carrier) :
    HasCyclotomicSource S ↔ HasCyclotomicSource S' :=
  ⟨hasCyclotomicSource_of_equiv e, hasCyclotomicSource_of_equiv e.symm⟩

namespace BKNT

/-- Actual Definition 3.1 certificates transfer by retaining the cover group
and all its character, subgroup and projective comparison data. -/
theorem hasInductiveFeitCertificate_of_equiv
    {S S' : NonabelianFiniteSimpleGroup.{u}} (e : S.Carrier ≃* S'.Carrier)
    (h : HasInductiveFeitCertificate S) : HasInductiveFeitCertificate S' := by
  obtain ⟨T, hT⟩ := h
  exact ⟨T.postcompose e, hT⟩

theorem hasInductiveFeitCertificate_iff_of_equiv
    {S S' : NonabelianFiniteSimpleGroup.{u}} (e : S.Carrier ≃* S'.Carrier) :
    HasInductiveFeitCertificate S ↔ HasInductiveFeitCertificate S' :=
  ⟨hasInductiveFeitCertificate_of_equiv e,
    hasInductiveFeitCertificate_of_equiv e.symm⟩

end BKNT

namespace SimpleGroups

/-- Actual section witnesses are transported by composing their surjection. -/
theorem isSimpleSection_of_equiv
    {G : Type u} [Group G] {S S' : NonabelianFiniteSimpleGroup.{u}}
    (e : S.Carrier ≃* S'.Carrier) (h : IsSimpleSection G S) : IsSimpleSection G S' := by
  obtain ⟨H, π, hπ⟩ := h
  exact ⟨H, e.toMonoidHom.comp π, e.surjective.comp hπ⟩

theorem isSimpleSection_iff_of_equiv
    {G : Type u} [Group G] {S S' : NonabelianFiniteSimpleGroup.{u}}
    (e : S.Carrier ≃* S'.Carrier) : IsSimpleSection G S ↔ IsSimpleSection G S' :=
  ⟨isSimpleSection_of_equiv e, isSimpleSection_of_equiv e.symm⟩

/-- Composition-factor transport retains the actual subnormal numerator
and normal kernel; only the simple quotient identification changes. -/
theorem isCompositionFactor_of_equiv
    {G : Type u} [Group G] [Finite G] {S S' : NonabelianFiniteSimpleGroup.{u}}
    (e : S.Carrier ≃* S'.Carrier) (h : IsCompositionFactor G S) :
    IsCompositionFactor G S' := by
  obtain ⟨H, hH, K, hK, ⟨q⟩⟩ := h
  exact ⟨H, hH, K, hK, ⟨q.trans e⟩⟩

theorem isCompositionFactor_iff_of_equiv
    {G : Type u} [Group G] [Finite G] {S S' : NonabelianFiniteSimpleGroup.{u}}
    (e : S.Carrier ≃* S'.Carrier) :
    IsCompositionFactor G S ↔ IsCompositionFactor G S' :=
  ⟨isCompositionFactor_of_equiv e, isCompositionFactor_of_equiv e.symm⟩

end SimpleGroups
end Feit
