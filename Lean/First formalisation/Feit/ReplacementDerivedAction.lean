import Feit.ReplacementChiefGeometry
import Feit.ChiefQuotientAction
import Feit.OuterActions
import Feit.CenterQuotientAutomorphisms

/-! Natural conjugation compatibility for the perfect derived subgroup in
the primitive replacement. Both quotient actions are constructed from actual
ambient conjugation; no equivariance hypothesis is supplied. -/

noncomputable section
namespace Feit.ReplacementChiefGeometry

variable {A : Type*} [Group A]

/-- The actual ambient action on a normal subgroup modulo its whole center. -/
def centerQuotientAction (N : Subgroup A) [N.Normal] :
    A →* MulAut (N ⧸ Subgroup.center N) :=
  (CenterQuotientAutomorphisms.automorphismHom
    (QuotientGroup.mk' (Subgroup.center N))
    (QuotientGroup.mk'_surjective (Subgroup.center N))
    (QuotientGroup.ker_mk' (Subgroup.center N))).comp (conjugationAction N)

@[simp] theorem centerQuotientAction_mk (N : Subgroup A) [N.Normal] (a : A) (n : N) :
    centerQuotientAction N a (QuotientGroup.mk' (Subgroup.center N) n) =
      QuotientGroup.mk' (Subgroup.center N) (conjugationAction N a n) :=
  CenterQuotientAutomorphisms.automorphismHom_projection
    (QuotientGroup.mk' (Subgroup.center N))
    (QuotientGroup.mk'_surjective (Subgroup.center N))
    (QuotientGroup.ker_mk' (Subgroup.center N)) (conjugationAction N a) n

variable (V Z L : Subgroup A) [V.Normal] [Z.Normal] [L.Normal]

/-- The map from the derived subgroup to the original chief section is
the literal quotient map after subgroup inclusion. -/
@[simp] theorem derivedQuotientMap_apply (n : derived V L) :
    derivedQuotientMap V Z L n = QuotientGroup.mk' (Z.subgroupOf L)
      (Subgroup.inclusion ((derived_le V L).trans inf_le_left) n) := rfl

theorem derivedQuotientMap_conjugation (a : A) (n : derived V L) :
    derivedQuotientMap V Z L (conjugationAction (derived V L) a n) =
      ChiefQuotient.action L Z a (derivedQuotientMap V Z L n) := by
  rw [derivedQuotientMap_apply, derivedQuotientMap_apply, ChiefQuotient.action_mk]
  rfl

variable (hZL : Z ≤ L) (hcover : V ⊔ Z = ⊤)
  (hcentral : C V Z ≤ Subgroup.centralizer (V : Set A))
  [Group.IsPerfect (L ⧸ Z.subgroupOf L)]
  (hcenter : Subgroup.center (L ⧸ Z.subgroupOf L) = ⊥)

/-- The first-isomorphism construction agrees exactly on every representative. -/
@[simp] theorem derivedQuotientCenterEquiv_mk (n : derived V L) :
    derivedQuotientCenterEquiv V Z L hZL hcover hcentral hcenter
      (QuotientGroup.mk' (Subgroup.center (derived V L)) n) =
        derivedQuotientMap V Z L n := rfl

/-- The natural derived-center quotient isomorphism intertwines actual
ambient conjugation on both sides. -/
theorem derivedQuotientCenterEquiv_conjugation (a : A)
    (x : (derived V L) ⧸ Subgroup.center (derived V L)) :
    derivedQuotientCenterEquiv V Z L hZL hcover hcentral hcenter
      (centerQuotientAction (derived V L) a x) =
        ChiefQuotient.action L Z a
          (derivedQuotientCenterEquiv V Z L hZL hcover hcentral hcenter x) := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (derived V L)) x
  rw [centerQuotientAction_mk, derivedQuotientCenterEquiv_mk,
    derivedQuotientCenterEquiv_mk, derivedQuotientMap_conjugation]

end Feit.ReplacementChiefGeometry
