import Feit.TypeA4PairMatrixPointCentralizerR22
import Feit.TypeA4PairRootGeneratedFrobeniusR21

/-! The SAME corrected Frobenius restricts to the actual proper point
centralizer. Its fixed subgroup contains the original matrix point with
order five. Preservation is derived from the already-proved point equation;
no stable-subgroup, finite-E8 recognition or word-period premise is added. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairPointCentralizerFrobeniusR22
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRankOneFactorizationR21
open TypeA4PairRootGeneratedCoefficientsR21 TypeA4PairRootGeneratedFrobeniusR21
open TypeA4PairMatrixPointCentralizerR22

attribute [local instance] rootFintype

variable (k : Type*) [Field k] {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)

theorem mem_pointCentralizer_iff (u : rootGenerated k) :
    u ∈ pointCentralizer hζ ↔ Commute (matrixPointInRootGroup k hζ) u := by
  rw [mem_pointCentralizer]
  constructor
  · intro h
    exact Subtype.ext h.eq
  · intro h
    exact congrArg Subtype.val h.eq

def pointInCentralizer : pointCentralizer hζ :=
  ⟨matrixPointInRootGroup k hζ,
    (mem_pointCentralizer_iff k hζ _).mpr (Commute.refl _)⟩

theorem pointInCentralizer_order : orderOf (pointInCentralizer k hζ) = 5 := by
  have h := orderOf_injective (pointCentralizer hζ).subtype Subtype.val_injective
    (pointInCentralizer k hζ)
  exact h.symm.trans (matrixPointInRootGroup_order k hζ)

def fixedCentralizer (F : MulAut (pointCentralizer hζ)) :
    Subgroup (pointCentralizer hζ) :=
  F.toMonoidHom.eqLocus (MonoidHom.id _)

variable (p : ℕ) [ExpChar k p] [PerfectRing k p]

theorem exists_correctedCentralizerFrobenius
    (hp : orderOf (p : ZMod 5) = 4) :
    ∃ n : ℕ, (n = 1 ∨ n = 3) ∧
      coefficientAut k (iterateFrobeniusEquiv k p 1) (positiveLiftInRootGroup k ^ n) =
        positiveLiftInRootGroup k ^ n ∧
      ∃ F : MulAut (pointCentralizer hζ),
        (∀ u : pointCentralizer hζ,
          (F u).val = correctedRootFrobenius k p n u.val) ∧
        ∃ s : fixedCentralizer k hζ F,
          s.val = pointInCentralizer k hζ ∧ orderOf s = 5 := by
  obtain ⟨n, hn, hcoeff, hfixed⟩ :=
    exists_correctedRootFrobenius_fixed k p hζ hp
  let D := correctedRootFrobenius k p n
  have hD : D (matrixPointInRootGroup k hζ) = matrixPointInRootGroup k hζ := hfixed
  have hmap : ∀ u : rootGenerated k,
      u ∈ pointCentralizer hζ ↔ D u ∈ pointCentralizer hζ := by
    intro u
    rw [mem_pointCentralizer_iff, mem_pointCentralizer_iff]
    change matrixPointInRootGroup k hζ * u = u * matrixPointInRootGroup k hζ ↔
      matrixPointInRootGroup k hζ * D u = D u * matrixPointInRootGroup k hζ
    constructor
    · intro h
      simpa only [map_mul, hD] using congrArg D h
    · intro h
      apply D.injective
      simpa only [map_mul, hD] using h
  let F : MulAut (pointCentralizer hζ) :=
    { toFun := fun u => ⟨D u.val, (hmap u.val).mp u.property⟩
      invFun := fun u => ⟨D.symm u.val, (hmap (D.symm u.val)).mpr (by
        simpa only [D.apply_symm_apply] using u.property)⟩
      left_inv := fun u => Subtype.ext (D.symm_apply_apply u.val)
      right_inv := fun u => Subtype.ext (D.apply_symm_apply u.val)
      map_mul' := fun u v => Subtype.ext (D.map_mul u.val v.val) }
  have hF : F (pointInCentralizer k hζ) = pointInCentralizer k hζ :=
    Subtype.ext hD
  have hmem : pointInCentralizer k hζ ∈ fixedCentralizer k hζ F := hF
  let s : fixedCentralizer k hζ F := ⟨pointInCentralizer k hζ, hmem⟩
  have hs : orderOf s = 5 := by
    have h := orderOf_injective (fixedCentralizer k hζ F).subtype
      Subtype.val_injective s
    exact h.symm.trans (pointInCentralizer_order k hζ)
  exact ⟨n, hn, hcoeff, F, (fun _ => rfl), s, rfl, hs⟩

end Feit.TypeA4PairPointCentralizerFrobeniusR22
