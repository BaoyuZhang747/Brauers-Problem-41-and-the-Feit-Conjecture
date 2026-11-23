import Feit.FiniteFieldSpecialLinearDescent
import Feit.SL8ScalarSigns

/-! The actual central quotient SL8(algebraicClosure k)/{plus or minus I},
its induced q-Frobenius, and its fixed subgroup. The explicit central
quotient obstruction is instantiated with proved matrix centrality and
proved full SL8 finite-field descent. No algebraic E7 group is posited. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7CoordinateLattice
open Matrix
open CentralQuotientFixedObstruction

abbrev SL8SignQuotient (K : Type*) [Field K] :=
  SpecialLinearGroup (Fin 8) K ⧸ sl8Signs K

variable (k : Type*) [Field k] [Fintype k]

def sl8QuotientFrobenius : SL8SignQuotient (AlgebraicClosure k) →*
    SL8SignQuotient (AlgebraicClosure k) :=
  quotientEndomorphism (sl8Signs (AlgebraicClosure k))
    (specialLinearClosureFrobenius k (Fin 8))
    (sl8Signs_fixed (AlgebraicClosure k) (finiteFieldClosureFrobenius k))

abbrev sl8QuotientFixed : Subgroup (SL8SignQuotient (AlgebraicClosure k)) :=
  targetFixed (sl8Signs (AlgebraicClosure k)) (specialLinearClosureFrobenius k (Fin 8))
    (sl8Signs_fixed (AlgebraicClosure k) (finiteFieldClosureFrobenius k))

theorem sl8QuotientFrobenius_projection (g : SpecialLinearGroup (Fin 8) (AlgebraicClosure k)) :
    sl8QuotientFrobenius k (QuotientGroup.mk' (sl8Signs (AlgebraicClosure k)) g) =
      QuotientGroup.mk' (sl8Signs (AlgebraicClosure k))
        (specialLinearClosureFrobenius k (Fin 8) g) := rfl

def finiteSL8Projection : SpecialLinearGroup (Fin 8) k →* sl8QuotientFixed k :=
  (fixedProjection (sl8Signs (AlgebraicClosure k)) (specialLinearClosureFrobenius k (Fin 8))
    (sl8Signs_fixed (AlgebraicClosure k) (finiteFieldClosureFrobenius k))).comp
      (finiteSpecialLinearEquiv k (Fin 8)).toMonoidHom

@[simp] theorem finiteSL8Projection_apply (g : SpecialLinearGroup (Fin 8) k) :
    (finiteSL8Projection k g).1 = QuotientGroup.mk' (sl8Signs (AlgebraicClosure k))
      (SpecialLinearGroup.map (algebraMap k (AlgebraicClosure k)) g) := rfl

def sl8SignObstruction : sl8QuotientFixed k →* sl8Signs (AlgebraicClosure k) :=
  obstruction (sl8Signs (AlgebraicClosure k)) (specialLinearClosureFrobenius k (Fin 8))
    (sl8Signs_fixed (AlgebraicClosure k) (finiteFieldClosureFrobenius k))
    (sl8Signs_le_center (AlgebraicClosure k))

theorem sl8SignObstruction_representative (t : sl8QuotientFixed k)
    (g : SpecialLinearGroup (Fin 8) (AlgebraicClosure k))
    (hg : QuotientGroup.mk' (sl8Signs (AlgebraicClosure k)) g = t.1) :
    (sl8SignObstruction k t).1 = specialLinearClosureFrobenius k (Fin 8) g * g⁻¹ :=
  obstruction_eq_difference _ _ _ _ t g hg

theorem sl8SignObstruction_kernel :
    (sl8SignObstruction k).ker = (finiteSL8Projection k).range := by
  change (obstruction _ _ _ _).ker = _
  rw [obstruction_kernel]
  ext t
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨(finiteSpecialLinearEquiv k (Fin 8)).symm g, ?_⟩
    change fixedProjection _ _ _
      (finiteSpecialLinearEquiv k (Fin 8) ((finiteSpecialLinearEquiv k (Fin 8)).symm g)) = t
    rw [MulEquiv.apply_symm_apply]
    exact hg
  · rintro ⟨g, rfl⟩
    exact ⟨finiteSpecialLinearEquiv k (Fin 8) g, rfl⟩

def sl8SignsBaseMuTwoEquiv : sl8Signs (AlgebraicClosure k) ≃* muTwoUnits k :=
  (sl8SignsMuTwoEquiv (AlgebraicClosure k)).trans
    (muTwoFieldEquiv (algebraMap k (AlgebraicClosure k))).symm

def sl8MuTwoObstruction : sl8QuotientFixed k →* muTwoUnits k :=
  (sl8SignsBaseMuTwoEquiv k).toMonoidHom.comp (sl8SignObstruction k)

theorem sl8MuTwoObstruction_kernel :
    (sl8MuTwoObstruction k).ker = (finiteSL8Projection k).range := by
  ext t
  change sl8SignsBaseMuTwoEquiv k (sl8SignObstruction k t) = 1 ↔ _
  rw [MulEquiv.map_eq_one_iff, ← sl8SignObstruction_kernel k]
  rfl

theorem sl8MuTwoObstruction_one_iff (t : sl8QuotientFixed k) :
    sl8MuTwoObstruction k t = 1 ↔
      ∃ g : SpecialLinearGroup (Fin 8) k, finiteSL8Projection k g = t := by
  change t ∈ (sl8MuTwoObstruction k).ker ↔ _
  rw [sl8MuTwoObstruction_kernel]
  rfl

instance finiteSL8Image_normal : (finiteSL8Projection k).range.Normal := by
  rw [← sl8MuTwoObstruction_kernel k]
  infer_instance

end Feit.E7CoordinateLattice
