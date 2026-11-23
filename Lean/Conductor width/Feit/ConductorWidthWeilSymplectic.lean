import Feit.ConductorWidthWeilAction

/-! The full actual symplectic automorphism group of the six-dimensional
prime-field space. Its Heisenberg action is literal and fixes the center.
The original GU3 inclusion agrees with the previously constructed action. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary
variable (q : ℕ) [Fact q.Prime]

def symplecticSubgroup : Subgroup (Space q ≃ₗ[ZMod q] Space q) where
  carrier := {e | ∀ v w, symplectic q (e v) (e w) = symplectic q v w}
  one_mem' := fun _ _ => rfl
  mul_mem' he hf v w := (he _ _).trans (hf v w)
  inv_mem' := by
    intro e he v w
    have h := he (e.symm v) (e.symm w)
    simpa only [LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply] using h.symm

abbrev Symp := ↥(symplecticSubgroup q)

theorem symp_preserves (g : Symp q) (v w : Space q) :
    symplectic q (g.val v) (g.val w) = symplectic q v w := g.property v w

instance sympFinite : Finite (Symp q) := by
  apply Finite.of_injective (fun g : Symp q => (g.val : Space q → Space q))
  intro g h he
  apply Subtype.ext
  exact LinearEquiv.ext (congrFun he)

def sympVector (g : Symp q) : Space q ≃ Space q := g.val.toEquiv

def sympAutomorphism (g : Symp q) : MulAut (Heisenberg q) where
  toFun a := ⟨g.val a.vector, a.scalar⟩
  invFun a := ⟨g.val.symm a.vector, a.scalar⟩
  left_inv a := Heisenberg.ext (g.val.symm_apply_apply a.vector) rfl
  right_inv a := Heisenberg.ext (g.val.apply_symm_apply a.vector) rfl
  map_mul' a b := by
    apply Heisenberg.ext
    · exact g.val.map_add _ _
    · change a.scalar + b.scalar + symplectic q a.vector b.vector / 2 =
        a.scalar + b.scalar + symplectic q (g.val a.vector) (g.val b.vector) / 2
      rw [symp_preserves]

def sympAction : Symp q →* MulAut (Heisenberg q) where
  toFun := sympAutomorphism q
  map_one' := by
    apply MulEquiv.ext
    intro a
    exact Heisenberg.ext rfl rfl
  map_mul' g h := by
    apply MulEquiv.ext
    intro a
    exact Heisenberg.ext rfl rfl

@[simp] theorem sympAction_vector (g : Symp q) (a : Heisenberg q) :
    (sympAction q g a).vector = sympVector q g a.vector := rfl

@[simp] theorem sympAction_scalar (g : Symp q) (a : Heisenberg q) :
    (sympAction q g a).scalar = a.scalar := rfl

theorem sympAction_lift (g : Symp q) (v : Space q) :
    sympAction q g (lift q v) = lift q (sympVector q g v) := rfl

theorem sympAction_centre (g : Symp q) (z : Multiplicative (ZMod q)) :
    sympAction q g (centre q z) = centre q z := by
  exact Heisenberg.ext g.val.map_zero rfl

theorem sympAction_mem_central (g : Symp q) (a : Heisenberg q) :
    sympAction q g a ∈ central q ↔ a ∈ central q := g.val.map_eq_zero_iff

theorem sympAction_parity (g : Symp q) (a : Heisenberg q) :
    sympAction q g (parity q a) = parity q (sympAction q g a) := by
  exact Heisenberg.ext (g.val.map_neg _) rfl

def unitarySymp : GU3 q →* Symp q where
  toFun g := ⟨unitaryVector q g, symplectic_unitary q g⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    change (1 : Matrix (Fin 3) (Fin 3) (QuadraticField q)).mulVec v = v
    exact Matrix.one_mulVec _
  map_mul' g h := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    change (g.val.val * h.val.val).mulVec v =
      g.val.val.mulVec (h.val.val.mulVec v)
    exact (Matrix.mulVec_mulVec _ _ _).symm

@[simp] theorem unitarySymp_vector (g : GU3 q) (v : Space q) :
    sympVector q (unitarySymp q g) v = unitaryVector q g v := rfl

@[simp] theorem sympAction_unitary (g : GU3 q) :
    sympAction q (unitarySymp q g) = unitaryAction q g := by
  apply MulEquiv.ext
  intro a
  rfl

theorem sympAction_comp_unitary :
    (sympAction q).comp (unitarySymp q) = unitaryAction q := by
  apply MonoidHom.ext
  intro g
  exact sympAction_unitary q g

end Feit.ConductorWidthWeil
