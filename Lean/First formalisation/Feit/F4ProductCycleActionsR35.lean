import Feit.F4ProductCycleR35

/-! The same finite cyclic coordinate action preserves the radical product
and commutes with the original product Frobenius as actual morphisms. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace Feit.F4ProductCycleActionsR35
universe v u
variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
open CyclicEndomorphismFixedR8 (product)
open F4ProductCycleR35 CategoricalSkewRotationR8 SkewEndomorphismNaturalityR8
variable {U G : C} (i : U ⟶ G) (r : ℕ)

theorem inclusion_backward :
    productMap i (r+1) ≫ (cycle G r).inv =
      (cycle U r).inv ≫ productMap i (r+1) := by
  apply Pi.hom_ext
  intro j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp only [cycle, rotation, Category.assoc, backward_zero,
      productMap_projection, productMap_projection_assoc, backward_zero_assoc,
      show (1 : Aut G).inv = 𝟙 G from rfl,
      show (1 : Aut U).inv = 𝟙 U from rfl, Category.comp_id, Category.id_comp]
  · simp only [cycle, rotation, Category.assoc, backward_succ,
      productMap_projection, productMap_projection_assoc, backward_succ_assoc]

theorem inclusion_cyclic (z : Multiplicative (ZMod (r+1))) :
    productMap i (r+1) ≫ (rotationAction G r z).hom =
      (rotationAction U r z).hom ≫ productMap i (r+1) := by
  have hz : z = Multiplicative.ofAdd ((z.toAdd.val : ℕ) : ZMod (r+1)) :=
    (congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val z.toAdd)).symm
  rw [hz, rotationAction_nat, rotationAction_nat]
  have hG := (Aut.toEnd (product G (r+1))).map_pow (cycle G r)⁻¹ z.toAdd.val
  have hU := (Aut.toEnd (product U (r+1))).map_pow (cycle U r)⁻¹ z.toAdd.val
  change ((cycle G r)⁻¹ ^ z.toAdd.val).hom =
    (End.of (cycle G r).inv ^ z.toAdd.val) at hG
  change ((cycle U r)⁻¹ ^ z.toAdd.val).hom =
    (End.of (cycle U r).inv ^ z.toAdd.val) at hU
  rw [hG, hU]
  exact power_square (productMap i (r+1)) (cycle U r).inv (cycle G r).inv
    (inclusion_backward i r) z.toAdd.val

theorem cyclic_commutes (delta : End G) (z : Multiplicative (ZMod (r+1))) :
    (rotationAction G r z).hom ≫ frobenius G delta r =
      frobenius G delta r ≫ (rotationAction G r z).hom := by
  have hz : z = Multiplicative.ofAdd ((z.toAdd.val : ℕ) : ZMod (r+1)) :=
    (congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val z.toAdd)).symm
  rw [hz, rotationAction_nat]
  have hG := (Aut.toEnd (product G (r+1))).map_pow (cycle G r)⁻¹ z.toAdd.val
  change ((cycle G r)⁻¹ ^ z.toAdd.val).hom =
    (End.of (cycle G r).inv ^ z.toAdd.val) at hG
  rw [hG]
  have h : Commute (End.of (cycle G r).inv) (frobenius G delta r) :=
    (backward_commutes G delta r).symm
  exact (h.pow_left z.toAdd.val).symm

end Feit.F4ProductCycleActionsR35
