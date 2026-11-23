import Feit.TwiceOddSylowCoverR2
import Feit.ConjugationImageTransport

/-! The source Sylow quotient is the prescribed outer two-subgroup, and the
full operator cover realizes the exact full inverse image in Aut(T). -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TwiceOddCoverActionR2
open TwiceOddOperatorCoverR2 TwiceOddSylowCoverR2

variable {T V : Type} [Group T] [Finite T] [Group.IsPerfect T]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr T) (R : Representation ℂ T V) [Representation.IsIrreducible R]
  (hχ : ∀ t, R.character t = χ t) (hfaithful : Function.Injective R)
  (B : Subgroup (MulAut T ⧸ innerAutomorphisms T))

theorem normalEquiv_conjugation (g : E χ R hχ hfaithful B) (t : T) :
    conjugationAction (N χ R hχ hfaithful B) g (normalEquiv χ R hχ hfaithful B t) =
      normalEquiv χ R hχ hfaithful B
        ((CentralDefectOuterPreimageR2.action χ R hχ hfaithful B g : MulAut T) t) := by
  apply Subtype.ext
  apply Subtype.ext
  change g.val * FaithfulInvariantOperatorGroupR2.embedding χ R hχ t * g.val⁻¹ =
    FaithfulInvariantOperatorGroupR2.embedding χ R hχ
      (FaithfulInvariantOperatorGroupR2.action χ R hχ hfaithful g.val t)
  have he := MulEquiv.apply_symm_apply (FaithfulInvariantOperatorGroupR2.normalEquiv χ R hχ hfaithful)
    (conjugationAction (FaithfulInvariantOperatorGroupR2.normal χ R hχ) g.val
      (FaithfulInvariantOperatorGroupR2.normalEquiv χ R hχ hfaithful t))
  exact congrArg Subtype.val he.symm

theorem conjugationImage_eq_full_preimage
    (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T)) :
    (conjugationImage (N χ R hχ hfaithful B)).map
      (MulAut.congr (normalEquiv χ R hχ hfaithful B).symm).toMonoidHom =
        B.comap (outerAutomorphismMap T) := by
  apply conjugationImage_map_congr_of_surjective
    (N χ R hχ hfaithful B) (normalEquiv χ R hχ hfaithful B).symm
    (CentralDefectOuterPreimageR2.automorphisms B)
    (CentralDefectOuterPreimageR2.action χ R hχ hfaithful B)
    (CentralDefectOuterPreimageR2.action_surjective χ R hχ hfaithful B hB)
  intro g n
  obtain ⟨t, rfl⟩ := (normalEquiv χ R hχ hfaithful B).surjective n
  rw [normalEquiv_conjugation, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

def sylowOuter : (sylow χ R hχ hfaithful B) →* B :=
  (outerMap χ R hχ hfaithful B).domRestrict (sylow χ R hχ hfaithful B)

theorem sylowOuter_surjective
    (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T))
    (hBtwo : IsPGroup 2 B) : Function.Surjective (sylowOuter χ R hχ hfaithful B) :=
  SylowSupplementR2.restriction_surjective _
    (outerMap_surjective χ R hχ hfaithful B hB) hBtwo _

theorem sylowOuter_kernel (hZ : Nat.card (Subgroup.center T) = 2)
    (s : ℕ) (hd : Module.finrank ℂ V = 2 * s) (hs : Odd s) :
    (sylowOuter χ R hχ hfaithful B).ker =
      (N χ R hχ hfaithful B).subgroupOf (sylow χ R hχ hfaithful B) := by
  ext q
  change outerMap χ R hχ hfaithful B q.val = 1 ↔ q.val ∈ N χ R hχ hfaithful B
  constructor
  · intro hq
    have hm : q.val ∈ N χ R hχ hfaithful B ⊔ D χ R hχ hfaithful B := by
      rw [← outerMap_kernel]
      exact hq
    have hi : QuotientGroup.mk' (N χ R hχ hfaithful B) q.val ∈
        (D χ R hχ hfaithful B).map (QuotientGroup.mk' (N χ R hχ hfaithful B)) := by
      have hh := Subgroup.mem_map_of_mem (QuotientGroup.mk' (N χ R hχ hfaithful B)) hm
      simpa only [Subgroup.map_sup, QuotientGroup.map_mk'_self, bot_sup_eq] using hh
    have hone : QuotientGroup.mk' (N χ R hχ hfaithful B) q.val = 1 :=
      Subgroup.disjoint_def.mp (TwiceOddCentralSylowGeometryR2.quotient_images_disjoint _ _ _
        (scalar_quotient_odd χ R hχ hfaithful B hZ s hd hs)) hi ⟨q.val, q.property, rfl⟩
    exact (QuotientGroup.eq_one_iff q.val).mp hone
  · intro hq
    have hm : q.val ∈ (outerMap χ R hχ hfaithful B).ker := by
      rw [outerMap_kernel]
      exact (show N χ R hχ hfaithful B ≤
        N χ R hχ hfaithful B ⊔ D χ R hχ hfaithful B from le_sup_left) hq
    exact hm

def sylowQuotientEquiv
    (hB : B ≤ (SelectorStabilizerGeometryR2.automorphisms χ).map (outerAutomorphismMap T))
    (hBtwo : IsPGroup 2 B) (hZ : Nat.card (Subgroup.center T) = 2)
    (s : ℕ) (hd : Module.finrank ℂ V = 2 * s) (hs : Odd s) :
    (sylow χ R hχ hfaithful B) ⧸
      (N χ R hχ hfaithful B).subgroupOf (sylow χ R hχ hfaithful B) ≃* B :=
  QuotientGroup.liftEquiv _ (sylowOuter_surjective χ R hχ hfaithful B hB hBtwo)
    (sylowOuter_kernel χ R hχ hfaithful B hZ s hd hs).symm

end Feit.TwiceOddCoverActionR2
