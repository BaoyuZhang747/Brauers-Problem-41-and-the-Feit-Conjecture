import Feit.ConductorWidthWeilHeisenberg

/-! The original GU3 acts by actual automorphisms of the symplectic
Heisenberg group, fixes its centre pointwise, and commutes with parity. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary

variable (q : ℕ) [Fact q.Prime]

def unitaryVector (g : GU3 q) : Space q ≃ₗ[ZMod q] Space q where
  toFun := g.val.val.mulVec
  invFun := g.val.inv.mulVec
  left_inv v := by rw [Matrix.mulVec_mulVec, g.val.inv_val, Matrix.one_mulVec]
  right_inv v := by rw [Matrix.mulVec_mulVec, g.val.val_inv, Matrix.one_mulVec]
  map_add' := Matrix.mulVec_add _
  map_smul' c v := by
    exact ((g.val.val.mulVecLin).restrictScalars (ZMod q)).map_smul c v

def unitaryAutomorphism (g : GU3 q) : MulAut (Heisenberg q) where
  toFun a := ⟨unitaryVector q g a.vector, a.scalar⟩
  invFun a := ⟨(unitaryVector q g).symm a.vector, a.scalar⟩
  left_inv a := Heisenberg.ext ((unitaryVector q g).symm_apply_apply a.vector) rfl
  right_inv a := Heisenberg.ext ((unitaryVector q g).apply_symm_apply a.vector) rfl
  map_mul' a b := by
    apply Heisenberg.ext
    · exact (unitaryVector q g).map_add _ _
    · change a.scalar + b.scalar + symplectic q a.vector b.vector / 2 =
        a.scalar + b.scalar + symplectic q (g.val.val.mulVec a.vector)
          (g.val.val.mulVec b.vector) / 2
      rw [symplectic_unitary]

def unitaryAction : GU3 q →* MulAut (Heisenberg q) where
  toFun := unitaryAutomorphism q
  map_one' := by
    apply MulEquiv.ext
    intro a
    apply Heisenberg.ext
    · change (1 : Matrix (Fin 3) (Fin 3) (QuadraticField q)).mulVec a.vector = a.vector
      exact Matrix.one_mulVec _
    · rfl
  map_mul' g h := by
    apply MulEquiv.ext
    intro a
    apply Heisenberg.ext
    · change (g.val.val * h.val.val).mulVec a.vector =
        g.val.val.mulVec (h.val.val.mulVec a.vector)
      exact (Matrix.mulVec_mulVec _ _ _).symm
    · rfl

theorem unitaryAction_vector (g : GU3 q) (a : Heisenberg q) :
    (unitaryAction q g a).vector = unitaryVector q g a.vector := rfl
theorem unitaryAction_scalar (g : GU3 q) (a : Heisenberg q) :
    (unitaryAction q g a).scalar = a.scalar := rfl

theorem unitaryAction_lift (g : GU3 q) (v : Space q) :
    unitaryAction q g (lift q v) = lift q (unitaryVector q g v) := rfl

theorem unitaryAction_centre (g : GU3 q) (z : Multiplicative (ZMod q)) :
    unitaryAction q g (centre q z) = centre q z := by
  apply Heisenberg.ext
  · exact (unitaryVector q g).map_zero
  · rfl

theorem unitaryAction_mem_central (g : GU3 q) (a : Heisenberg q) :
    unitaryAction q g a ∈ central q ↔ a ∈ central q := by
  change unitaryVector q g a.vector = 0 ↔ a.vector = 0
  exact (unitaryVector q g).map_eq_zero_iff

def parity : MulAut (Heisenberg q) where
  toFun a := ⟨-a.vector, a.scalar⟩
  invFun a := ⟨-a.vector, a.scalar⟩
  left_inv a := Heisenberg.ext (neg_neg _) rfl
  right_inv a := Heisenberg.ext (neg_neg _) rfl
  map_mul' a b := by
    apply Heisenberg.ext
    · exact neg_add _ _
    · change a.scalar + b.scalar + symplectic q a.vector b.vector / 2 =
        a.scalar + b.scalar + symplectic q (-a.vector) (-b.vector) / 2
      simp

theorem unitaryAction_parity (g : GU3 q) (a : Heisenberg q) :
    unitaryAction q g (parity q a) = parity q (unitaryAction q g a) := by
  apply Heisenberg.ext
  · exact (unitaryVector q g).map_neg _
  · rfl

end Feit.ConductorWidthWeil
