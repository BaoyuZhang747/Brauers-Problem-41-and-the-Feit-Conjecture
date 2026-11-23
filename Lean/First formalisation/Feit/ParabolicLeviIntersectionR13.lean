import Feit.ParabolicLeviProjectionR13

/-! The actual Levi projection restricts to the original subgroup intersection
when the radical is contained in that subgroup. -/

noncomputable section
namespace Feit.ParabolicLeviIntersectionR13
open ParabolicLeviProjectionR13

variable {G : Type*} [Group G]
variable (P L U : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
  (hdis : L ⊓ U = ⊥)
  (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
  [(U.subgroupOf P).Normal]
  (N : Subgroup G) (hUN : U ≤ N)

include hUN in
theorem projection_mem (p : P) (hp : (p : G) ∈ N) :
    (projection P L U hLP hUP hdis hfactor p : G) ∈ N := by
  obtain ⟨l, u, hlu⟩ := hfactor p
  rw [projection_of_factor P L U hLP hUP hdis hfactor p l u hlu]
  have hl : (l : G) = (p : G) * (u : G)⁻¹ := by rw [hlu, mul_inv_cancel_right]
  rw [hl]
  exact N.mul_mem hp (N.inv_mem (hUN u.property))

def lowerProjection : N.subgroupOf P →* N.subgroupOf L :=
  ((projection P L U hLP hUP hdis hfactor).comp (N.subgroupOf P).subtype).codRestrict
    (N.subgroupOf L) (fun p => projection_mem P L U hLP hUP hdis hfactor N hUN p.val p.property)

def lowerLeviInclusion : N.subgroupOf L →* N.subgroupOf P where
  toFun l := ⟨Subgroup.inclusion hLP l.val, l.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem lowerProjection_levi (l : N.subgroupOf L) :
    lowerProjection P L U hLP hUP hdis hfactor N hUN (lowerLeviInclusion P L hLP N l) = l := by
  apply Subtype.ext
  change projection P L U hLP hUP hdis hfactor (Subgroup.inclusion hLP l.val) = l.val
  exact projection_levi P L U hLP hUP hdis hfactor l.val

theorem lowerProjection_surjective :
    Function.Surjective (lowerProjection P L U hLP hUP hdis hfactor N hUN) := by
  intro l
  exact ⟨lowerLeviInclusion P L hLP N l,
    lowerProjection_levi P L U hLP hUP hdis hfactor N hUN l⟩

theorem projection_square :
    (N.subgroupOf L).subtype.comp (lowerProjection P L U hLP hUP hdis hfactor N hUN) =
      (projection P L U hLP hUP hdis hfactor).comp (N.subgroupOf P).subtype := rfl

variable {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]

theorem inflate_restriction (ρ : Representation k L V) :
    (inflate P L U hLP hUP hdis hfactor ρ).comp (N.subgroupOf P).subtype =
      (ρ.comp (N.subgroupOf L).subtype).comp
        (lowerProjection P L U hLP hUP hdis hfactor N hUN) := rfl

end Feit.ParabolicLeviIntersectionR13
