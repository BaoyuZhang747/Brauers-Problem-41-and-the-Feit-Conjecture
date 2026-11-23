import Feit.CyclicAutomorphismAmbient
import Feit.E6LiteralNormalRestrictionR44
import Feit.VirtualFiberProductTransport

/-! The actual cyclic ambient shared by the twenty principal and two
cuspidal twisted E6 branches. The prescribed central-cover projection and
full natural action are transported to the literal embedded S, while the
character on the normal subgroup is evaluated on the SAME original G
element. These are concrete subgroup maps, not assumed matched conclusions. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6TwistedOriginalAmbientR46
open CyclicAutomorphismAmbient

variable {G : Type} [Group G] [Finite G] (phi : MulAut G) (S : Subgroup G)

abbrev originalS : Subgroup (Ambient phi) :=
  E6LiteralNormalRestrictionR44.embedded (Subgroup.zpowers phi).subtype S

def originalSEquiv : S ≃* originalS phi S :=
  E6LiteralNormalRestrictionR44.normalEquiv (Subgroup.zpowers phi).subtype S

theorem originalS_le_normal : originalS phi S ≤ normal phi := by
  rintro x ⟨s, hs, rfl⟩
  simp [normal]

variable (j : Ambient phi →* MulAut S)
  (hconj : ∀ a x, SemidirectProduct.inl ((j a x : S) : G) =
    a * SemidirectProduct.inl (x : G) * a⁻¹)

include hconj in
theorem originalS_normal : (originalS phi S).Normal := by
  constructor
  intro x hx a
  obtain ⟨s, hs, rfl⟩ := hx
  rw [← hconj a ⟨s, hs⟩]
  exact ⟨j a ⟨s, hs⟩, (j a ⟨s, hs⟩).property, rfl⟩

def originalActor : Ambient phi →* MulAut (originalS phi S) :=
  (MulAut.congr (originalSEquiv phi S)).toMonoidHom.comp j

theorem originalActor_injective (hj : Function.Injective j) :
    Function.Injective (originalActor phi S j) :=
  (MulAut.congr (originalSEquiv phi S)).injective.comp hj

theorem originalActor_surjective (hj : Function.Surjective j) :
    Function.Surjective (originalActor phi S j) :=
  (MulAut.congr (originalSEquiv phi S)).surjective.comp hj

include hconj in
theorem originalActor_conjugation (a : Ambient phi) (x : originalS phi S) :
    (originalActor phi S j a x : Ambient phi) = a * (x : Ambient phi) * a⁻¹ := by
  obtain ⟨s, rfl⟩ := (originalSEquiv phi S).surjective x
  change (originalSEquiv phi S (j a ((originalSEquiv phi S).symm
    (originalSEquiv phi S s))) : Ambient phi) = _
  rw [MulEquiv.symm_apply_apply]
  exact hconj a s

variable {N : Type} [Group N] (pi : N →* S)

def originalProjection : N →* originalS phi S :=
  (originalSEquiv phi S).toMonoidHom.comp pi

theorem originalProjection_surjective (hpi : Function.Surjective pi) :
    Function.Surjective (originalProjection phi S pi) :=
  (originalSEquiv phi S).surjective.comp hpi

theorem originalProjection_kernel : (originalProjection phi S pi).ker = pi.ker := by
  ext n
  change originalSEquiv phi S (pi n) = 1 ↔ pi n = 1
  rw [← map_one (originalSEquiv phi S)]
  exact (originalSEquiv phi S).injective.eq_iff

theorem originalProjection_lift (lift : Ambient phi →* MulAut N)
    (hlift : ∀ a n, pi (lift a n) = j a (pi n)) (a : Ambient phi) (n : N) :
    originalProjection phi S pi (lift a n) =
      originalActor phi S j a (originalProjection phi S pi n) := by
  change originalSEquiv phi S (pi (lift a n)) =
    originalSEquiv phi S (j a ((originalSEquiv phi S).symm (originalSEquiv phi S (pi n))))
  rw [MulEquiv.symm_apply_apply, hlift]

theorem originalProjection_in_normal (n : N) :
    (⟨(originalProjection phi S pi n : Ambient phi),
      originalS_le_normal phi S (originalProjection phi S pi n).property⟩ : normal phi) =
      normalEquiv phi (pi n : G) := by
  apply Subtype.ext
  rfl

theorem same_character_value (chi : Irr (normal phi)) (n : N) :
    chi ⟨(originalProjection phi S pi n : Ambient phi),
      originalS_le_normal phi S (originalProjection phi S pi n).property⟩ =
      VirtualFiberProduct.pullbackIrr (normalEquiv phi) chi (pi n : G) := by
  rw [originalProjection_in_normal, VirtualFiberProduct.pullbackIrr_apply]

end Feit.E6TwistedOriginalAmbientR46
