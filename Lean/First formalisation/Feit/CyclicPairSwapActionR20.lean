import Feit.CyclicPairStabilizerR20
import Mathlib.Algebra.Group.Action.End
import Mathlib.GroupTheory.GroupAction.Defs

/-! The pair swap is constructed on the literal cyclic automorphism ambient
group from the even order relation. The original normal group acts trivially.
Its unequal-pair stabilizer is the actual square subgroup; comparison with
constituent inertia remains a separate representation-theoretic statement. -/

noncomputable section
namespace Feit.CyclicPairSwapActionR20

open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable (ι : Type*) {G : Type*} [Group G] (φ : MulAut G)
  (htwo : 2 ∣ orderOf φ)

theorem swap_square : (Equiv.prodComm ι ι : Equiv.Perm (ι × ι)) ^ 2 = 1 := by
  rw [pow_two]
  ext x <;> rfl

include htwo in
theorem swap_order_dvd :
    orderOf (Equiv.prodComm ι ι : Equiv.Perm (ι × ι)) ∣ orderOf (generator φ) := by
  rw [generator_order]
  exact dvd_trans (orderOf_dvd_of_pow_eq_one (swap_square ι)) htwo

def quotientAction : Ambient φ ⧸ normal φ →* Equiv.Perm (ι × ι) :=
  monoidHomOfForallMemZpowers (generator_spans φ) (swap_order_dvd ι φ htwo)

def action : Ambient φ →* Equiv.Perm (ι × ι) :=
  (quotientAction ι φ htwo).comp (QuotientGroup.mk' (normal φ))

theorem action_inl (g : G) : action ι φ htwo (SemidirectProduct.inl g) = 1 := by
  have hm : (SemidirectProduct.inl g : Ambient φ) ∈ normal φ := by rfl
  have hq := (QuotientGroup.eq_one_iff (SemidirectProduct.inl g : Ambient φ)).mpr hm
  change quotientAction ι φ htwo
    (QuotientGroup.mk' (normal φ) (SemidirectProduct.inl g)) = 1
  change QuotientGroup.mk' (normal φ) (SemidirectProduct.inl g) = 1 at hq
  rw [hq, map_one]

theorem action_generator :
    action ι φ htwo (generatorElement φ) = Equiv.prodComm ι ι := by
  change quotientAction ι φ htwo (generator φ) = _
  exact monoidHomOfForallMemZpowers_apply_gen _ _

theorem fixed_iff_square (i j : ι) (hne : i ≠ j) (a : Ambient φ) :
    action ι φ htwo a (i, j) = (i, j) ↔
      a ∈ CyclicSquareAmbientR19.squareSubgroup φ :=
  CyclicPairStabilizerR20.ambient_pair_fixed_iff_square φ (action ι φ htwo)
    (action_inl ι φ htwo) (action_generator ι φ htwo) i j hne a

/-- Pull back the usual permutation stabilizer along the constructed action. -/
def stabilizer (i j : ι) : Subgroup (Ambient φ) :=
  (MulAction.stabilizer (Equiv.Perm (ι × ι)) (i, j)).comap (action ι φ htwo)

theorem stabilizer_eq_square (i j : ι) (hne : i ≠ j) :
    stabilizer ι φ htwo i j = CyclicSquareAmbientR19.squareSubgroup φ := by
  ext a
  change action ι φ htwo a (i, j) = (i, j) ↔
    a ∈ CyclicSquareAmbientR19.squareSubgroup φ
  exact fixed_iff_square ι φ htwo i j hne a

end Feit.CyclicPairSwapActionR20
