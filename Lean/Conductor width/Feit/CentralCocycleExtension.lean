import Feit.VirtualDiagonalCentralizer

/-!
# Actual central extensions from normalized quotient cocycles

This is the group construction in round08 `exc:virtual-projective` with
explicit cocycle input. It does not assert existence of projective factor sets.
Taking coefficients Z = mu × mu and pairing two cocycles gives the displayed
common extension mu × mu × A.
-/

noncomputable section
namespace Feit

/-- A normalized multiplicative cocycle with trivial action on central coefficients. -/
structure NormalizedCentralCocycle (E Z : Type*) [Group E] [CommGroup Z] where
  toFun : E → E → Z
  one_left : ∀ x, toFun 1 x = 1
  one_right : ∀ x, toFun x 1 = 1
  cocycle : ∀ x y z, toFun x y * toFun (x * y) z = toFun y z * toFun x (y * z)

namespace NormalizedCentralCocycle
variable {E Z W : Type*} [Group E] [CommGroup Z] [CommGroup W]
instance : CoeFun (NormalizedCentralCocycle E Z) (fun _ => E → E → Z) := ⟨toFun⟩

/-- Pairing the two actual scalar cocycles constructs the common factor set. -/
def prod (α : NormalizedCentralCocycle E Z) (β : NormalizedCentralCocycle E W) :
    NormalizedCentralCocycle E (Z × W) where
  toFun x y := (α x y, β x y)
  one_left x := Prod.ext (α.one_left x) (β.one_left x)
  one_right x := Prod.ext (α.one_right x) (β.one_right x)
  cocycle x y z := Prod.ext (α.cocycle x y z) (β.cocycle x y z)

@[simp] theorem prod_apply (α : NormalizedCentralCocycle E Z)
    (β : NormalizedCentralCocycle E W) (x y : E) : α.prod β x y = (α x y, β x y) := rfl
end NormalizedCentralCocycle

namespace CentralCocycleExtension
variable {A Z : Type*} [Group A] [CommGroup Z] (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z)

structure Extension (N : Subgroup A) [N.Normal]
    (α : NormalizedCentralCocycle (A ⧸ N) Z) where
  scalar : Z
  base : A

@[ext] theorem Extension.ext {x y : Extension N α}
    (hs : x.scalar = y.scalar) (hb : x.base = y.base) : x = y := by
  cases x
  cases y
  cases hs
  cases hb
  rfl

instance extensionGroup : Group (Extension N α) where
  mul x y := ⟨x.scalar * y.scalar * α (QuotientGroup.mk' N x.base) (QuotientGroup.mk' N y.base),
    x.base * y.base⟩
  one := ⟨1, 1⟩
  inv x := ⟨x.scalar⁻¹ * (α (QuotientGroup.mk' N x.base⁻¹) (QuotientGroup.mk' N x.base))⁻¹,
    x.base⁻¹⟩
  mul_assoc x y z := by
    apply Extension.ext
    · change (x.scalar * y.scalar * α _ _) * z.scalar * α (QuotientGroup.mk' N (x.base * y.base)) _ =
        x.scalar * (y.scalar * z.scalar * α _ _) * α _ (QuotientGroup.mk' N (y.base * z.base))
      simp only [map_mul]
      calc
        _ = (x.scalar * y.scalar * z.scalar) *
            (α (QuotientGroup.mk' N x.base) (QuotientGroup.mk' N y.base) *
              α (QuotientGroup.mk' N x.base * QuotientGroup.mk' N y.base)
                (QuotientGroup.mk' N z.base)) := by ac_rfl
        _ = _ := by rw [α.cocycle]; ac_rfl
    · exact mul_assoc _ _ _
  one_mul x := by
    apply Extension.ext
    · change 1 * x.scalar * α (QuotientGroup.mk' N 1) _ = x.scalar
      rw [map_one, α.one_left, one_mul, mul_one]
    · exact one_mul _
  mul_one x := by
    apply Extension.ext
    · change x.scalar * 1 * α _ (QuotientGroup.mk' N 1) = x.scalar
      rw [map_one, α.one_right, mul_one, mul_one]
    · exact mul_one _
  inv_mul_cancel x := by
    apply Extension.ext
    · change (x.scalar⁻¹ * (α _ _)⁻¹) * x.scalar * α _ _ = 1
      simp [mul_assoc, mul_comm, mul_left_comm]
    · exact inv_mul_cancel _

@[simp] theorem mul_scalar (x y : Extension N α) :
    (x * y).scalar = x.scalar * y.scalar * α (QuotientGroup.mk' N x.base)
      (QuotientGroup.mk' N y.base) := rfl
@[simp] theorem mul_base (x y : Extension N α) : (x * y).base = x.base * y.base := rfl
@[simp] theorem one_scalar : (1 : Extension N α).scalar = 1 := rfl
@[simp] theorem one_base : (1 : Extension N α).base = 1 := rfl
@[simp] theorem inv_base (x : Extension N α) : x⁻¹.base = x.base⁻¹ := rfl

instance extensionFinite [Finite A] [Finite Z] : Finite (Extension N α) :=
  Finite.of_injective (fun x : Extension N α => (x.scalar, x.base)) (by
    intro x y he
    exact Extension.ext N α (congrArg Prod.fst he) (congrArg Prod.snd he))

def projection : Extension N α →* A where
  toFun := Extension.base
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem projection_apply (x : Extension N α) : projection N α x = x.base := rfl

theorem projection_surjective : Function.Surjective (projection N α) := fun a => ⟨⟨1, a⟩, rfl⟩

def centralInclusion : Z →* Extension N α where
  toFun z := ⟨z, 1⟩
  map_one' := rfl
  map_mul' x y := by
    apply Extension.ext
    · change x * y = x * y * α (QuotientGroup.mk' N 1) (QuotientGroup.mk' N 1)
      rw [map_one, α.one_left, mul_one]
    · exact (one_mul 1).symm

theorem projection_kernel_central : (projection N α).ker ≤ Subgroup.center (Extension N α) := by
  intro x hx
  change x.base = 1 at hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply Extension.ext
  · simp only [mul_scalar, hx, map_one, α.one_left, α.one_right, mul_one]
    exact mul_comm _ _
  · simp only [mul_base, hx, mul_one, one_mul]

def normalInclusion : N →* Extension N α where
  toFun n := ⟨1, n⟩
  map_one' := rfl
  map_mul' n m := by
    apply Extension.ext
    · have hn : QuotientGroup.mk' N (n : A) = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
      change 1 = 1 * 1 * α (QuotientGroup.mk' N (n : A)) (QuotientGroup.mk' N (m : A))
      rw [hn, α.one_left, one_mul, one_mul]
    · rfl

@[simp] theorem projection_normalInclusion (n : N) : projection N α (normalInclusion N α n) = n := rfl
@[simp] theorem normalInclusion_scalar (n : N) : (normalInclusion N α n).scalar = 1 := rfl
@[simp] theorem normalInclusion_base (n : N) : (normalInclusion N α n).base = n := rfl

theorem normalInclusion_injective : Function.Injective (normalInclusion N α) := by
  intro n m he
  exact Subtype.ext (congrArg (projection N α) he)

def normal : Subgroup (Extension N α) := (normalInclusion N α).range

theorem conjugation_normal (x : Extension N α) (n : N) :
    x * normalInclusion N α n * x⁻¹ = normalInclusion N α (conjugationAction N x.base n) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Extension.ext
  · have hn : QuotientGroup.mk' N (n : A) = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
    have hconj : QuotientGroup.mk' N (conjugationAction N x.base n : A) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (conjugationAction N x.base n).property
    simp only [mul_scalar, normalInclusion_scalar, normalInclusion_base, hn, hconj,
      α.one_left, α.one_right, one_mul, mul_one]
  · change x.base * (n : A) = (x.base * (n : A) * x.base⁻¹) * x.base
    simp [mul_assoc]

instance normal_normal : (normal N α).Normal where
  conj_mem := by
    intro y hy x
    obtain ⟨n, rfl⟩ := hy
    exact ⟨conjugationAction N x.base n, (conjugation_normal N α x n).symm⟩

/-- Inflation from A/N introduces no extra commutator with the embedded N. -/
theorem centralizer_normal : Subgroup.centralizer (normal N α : Set (Extension N α)) =
    (Subgroup.centralizer (N : Set A)).comap (projection N α) := by
  ext x
  constructor
  · intro hx n hn
    have he := hx (normalInclusion N α ⟨n, hn⟩) ⟨⟨n, hn⟩, rfl⟩
    exact congrArg (projection N α) he
  · intro hx y hy
    obtain ⟨n, rfl⟩ := hy
    apply Extension.ext
    · have hn : QuotientGroup.mk' N (n : A) = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
      simp only [mul_scalar, normalInclusion_scalar, normalInclusion_base, hn,
        α.one_left, α.one_right, one_mul, mul_one]
    · exact hx n n.property

end CentralCocycleExtension
end Feit
