import Feit.ComponentCover
import Feit.ComponentProducts

/-!
# Universality of the product cover and of its intermediate central covers

These are consequences of the literal universal property of the factor covers.
Existence of the factor covers remains the original explicit input. Product
universality and universality over the perfect intermediate group are proved;
they are not additional assumptions on the component construction.
-/

noncomputable section

namespace Feit

section LiftUniqueness

variable {X E S : Type*} [Group X] [Group E] [Group S]

/-- The pointwise difference of two homomorphisms is a homomorphism when all
its values are central. -/
def centralDifferenceHom (f g : X →* E)
    (hc : ∀ x, (f x)⁻¹ * g x ∈ Subgroup.center E) : X →* Subgroup.center E where
  toFun x := ⟨(f x)⁻¹ * g x, hc x⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by
    apply Subtype.ext
    change (f (x * y))⁻¹ * g (x * y) = ((f x)⁻¹ * g x) * ((f y)⁻¹ * g y)
    have hcomm := Subgroup.mem_center_iff.mp (hc x) (f y)⁻¹
    calc
      _ = ((f y)⁻¹ * ((f x)⁻¹ * g x)) * g y := by
        simp only [map_mul, mul_inv_rev, mul_assoc]
      _ = (((f x)⁻¹ * g x) * (f y)⁻¹) * g y := by rw [hcomm]
      _ = _ := mul_assoc _ _ _

/-- Homomorphisms out of a perfect group agreeing through a central kernel
are equal. This supplies uniqueness independently of a cover choice. -/
theorem perfect_lift_unique [Group.IsPerfect X] (p : E →* S)
    (hp : p.ker ≤ Subgroup.center E) (f g : X →* E) (hfg : p.comp f = p.comp g) :
    f = g := by
  have hc : ∀ x, (f x)⁻¹ * g x ∈ Subgroup.center E := by
    intro x
    apply hp
    change p ((f x)⁻¹ * g x) = 1
    have hx := congrArg (fun h : X →* S => h x) hfg
    change p (f x) = p (g x) at hx
    rw [map_mul, map_inv, hx, inv_mul_cancel]
  ext x
  have h := perfect_hom_to_abelian_eq_one (centralDifferenceHom f g hc) x
  exact inv_mul_eq_one.mp (congrArg Subtype.val h)

/-- In a central extension with perfect total group, preimages of central
elements are central. No surjectivity hypothesis is needed. -/
theorem comap_center_le_center_of_perfect [Group.IsPerfect E]
    (p : E →* S) (hp : p.ker ≤ Subgroup.center E) :
    (Subgroup.center S).comap p ≤ Subgroup.center E := by
  intro e he
  have hcomp : p.comp (MulAut.conj e).toMonoidHom = p.comp (MonoidHom.id E) := by
    ext x
    change p (e * x * e⁻¹) = p x
    rw [map_mul, map_mul, map_inv,
      ← Subgroup.mem_center_iff.mp he (p x), mul_inv_cancel_right]
  have hid := perfect_lift_unique p hp (MulAut.conj e).toMonoidHom (MonoidHom.id E) hcomp
  apply Subgroup.mem_center_iff.mpr
  intro x
  have hx := congrArg (fun f : E →* E => f x) hid
  change e * x * e⁻¹ = x at hx
  exact (mul_inv_eq_iff_eq_mul.mp hx).symm

end LiftUniqueness

section ProductCover

universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
    {T S : ι → Type u} [∀ i, Group (T i)] [∀ i, Group (S i)]

theorem universal_product_projection_surjective
    (C : ∀ i, UniversalPerfectCentralCover (T i) (S i)) :
    Function.Surjective (MonoidHom.piMap (fun i => (C i).projection)) := by
  intro s
  choose t ht using fun i => (C i).surjective (s i)
  exact ⟨t, funext ht⟩

theorem universal_product_projection_central_kernel
    (C : ∀ i, UniversalPerfectCentralCover (T i) (S i)) :
    (MonoidHom.piMap (fun i => (C i).projection)).ker ≤ Subgroup.center (∀ i, T i) := by
  intro t ht
  apply Subgroup.mem_center_iff.mpr
  intro x
  funext i
  exact Subgroup.mem_center_iff.mp ((C i).central_kernel (congrFun ht i)) (x i)

/-- The universal lifting property for the actual finite product of factor
projections. Coordinate lifts exist by factor universality and commute by the
perfect-group central-commutator theorem. -/
theorem universal_product_projection
    (C : ∀ i, UniversalPerfectCentralCover (T i) (S i)) :
    UniversalCentralExtensionProperty (MonoidHom.piMap (fun i => (C i).projection)) := by
  let : ∀ i, Group.IsPerfect (T i) := fun i => (C i).perfect
  let : Group.IsPerfect (∀ i, T i) := componentProduct_isPerfect T
  intro E _ p hp hc
  have hlifts : ∀ i, ∃ f : T i →* coordinatePreimage p i,
      (coordinateProjection p i).comp f = (C i).projection := by
    intro i
    exact ((C i).universal (coordinatePreimage p i) (coordinateProjection p i)
      (coordinateProjection_surjective p hp i) (coordinateProjection_central_kernel p hc i)).exists
  choose f hf using hlifts
  let g : ∀ i, T i →* E := fun i => (coordinatePreimage p i).subtype.comp (f i)
  have hcompat : ∀ i x, p (g i x) = Pi.mulSingle i ((C i).projection x) := by
    intro i x
    change p (f i x) = _
    rw [coordinatePreimage_image]
    exact congrArg (Pi.mulSingle i)
      (congrArg (fun q : T i →* S i => q x) (hf i))
  have hcomm := coordinate_component_maps_commute p hc g (fun i => (C i).projection) hcompat
  let F := MonoidHom.noncommPiCoprod g hcomm
  have hF : p.comp F = MonoidHom.piMap (fun i => (C i).projection) :=
    componentProductMap_projection p g (fun i => (C i).projection) hcomm hcompat
  refine ⟨F, hF, ?_⟩
  intro f' hf'
  exact perfect_lift_unique p hc f' F (hf'.trans hF.symm)

/-- The product is a genuine universal perfect central cover. -/
def productUniversalPerfectCentralCover
    (C : ∀ i, UniversalPerfectCentralCover (T i) (S i)) :
    UniversalPerfectCentralCover (∀ i, T i) (∀ i, S i) where
  projection := MonoidHom.piMap (fun i => (C i).projection)
  surjective := universal_product_projection_surjective C
  central_kernel := universal_product_projection_central_kernel C
  perfect := by
    let : ∀ i, Group.IsPerfect (T i) := fun i => (C i).perfect
    exact componentProduct_isPerfect T
  universal := universal_product_projection C

end ProductCover

end Feit
