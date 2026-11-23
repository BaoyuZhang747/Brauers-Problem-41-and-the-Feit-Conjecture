import Feit.E6CharacteristicTwoSameLangWitnessesR66
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.CharP.Basic

/-! The SAME original characteristic-two rank-one torus, before the chosen
Lang conjugation, has three points fixed by the actual inverse-square action.
Source152 input112[4] supplies the actual torus coordinates and point action;
cardinality and a selected generator are not input. Positive scheme Frobenius
is used only as an endomorphism, never inverted. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6CharacteristicTwoTorusCardR66
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

theorem original_torus_card (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
    (G : Grp (Over (Spec (CommRingCat.of k))))
    (Tminus : Subgroup (base k ⟶ G.X)) (psi : End G)
    (eT : Tminus ≃* kˣ)
    (hInverseSquare : ∀ t : Tminus,
      pointEnd k psi (t : base k ⟶ G.X) = (t : base k ⟶ G.X)⁻¹ ^ 2) :
    Nat.card ↥(Tminus ⊓ (pointEnd k psi).eqLocus (MonoidHom.id _)) = 3 := by
  have hfixed (t : Tminus) :
      pointEnd k psi (t : base k ⟶ G.X) = (t : base k ⟶ G.X) ↔
        (eT t) ^ 3 = 1 := by
    rw [hInverseSquare t, inv_pow]
    constructor
    · intro ht
      have hc : (t : base k ⟶ G.X) ^ 3 = 1 := by
        calc
          (t : base k ⟶ G.X) ^ 3 = (t : base k ⟶ G.X) ^ 2 * (t : base k ⟶ G.X) :=
            pow_succ _ 2
          _ = (t : base k ⟶ G.X) ^ 2 * ((t : base k ⟶ G.X) ^ 2)⁻¹ :=
            congrArg (fun v => (t : base k ⟶ G.X) ^ 2 * v) ht.symm
          _ = 1 := mul_inv_cancel _
      have hs : t ^ 3 = 1 := Subtype.ext hc
      simpa only [map_pow, map_one] using congrArg eT hs
    · intro ht
      have hs : t ^ 3 = 1 := eT.injective (by simpa only [map_pow, map_one] using ht)
      have hc := congrArg (fun v : Tminus => (v : base k ⟶ G.X)) hs
      change (t : base k ⟶ G.X) ^ 3 = 1 at hc
      exact inv_eq_of_mul_eq_one_right ((pow_succ (t : base k ⟶ G.X) 2).symm.trans hc)
  let E : ↥(Tminus ⊓ (pointEnd k psi).eqLocus (MonoidHom.id _)) ≃ rootsOfUnity 3 k :=
    { toFun := fun t => ⟨eT ⟨t.val, t.property.1⟩, by
        apply (mem_rootsOfUnity 3 _).mpr
        exact (hfixed ⟨t.val, t.property.1⟩).mp t.property.2⟩
      invFun := fun z => ⟨(eT.symm z.val : base k ⟶ G.X), by
        refine ⟨(eT.symm z.val).property, ?_⟩
        apply (hfixed (eT.symm z.val)).mpr
        simpa only [eT.apply_symm_apply] using (mem_rootsOfUnity 3 z.val).mp z.property⟩
      left_inv := by
        intro t
        apply Subtype.ext
        exact congrArg (fun v : Tminus => (v : base k ⟶ G.X))
          (eT.symm_apply_apply ⟨t.val, t.property.1⟩)
      right_inv := by
        intro z
        apply Subtype.ext
        exact eT.apply_symm_apply z.val }
  have hthree : (3 : k) = 1 := by simpa using CharP.natCast_eq_natCast_mod k 2 3
  letI : NeZero (3 : k) := ⟨fun hzero => one_ne_zero (hthree.symm.trans hzero)⟩
  calc
    Nat.card ↥(Tminus ⊓ (pointEnd k psi).eqLocus (MonoidHom.id _)) =
        Nat.card (rootsOfUnity 3 k) := Nat.card_congr E
    _ = 3 := HasEnoughRootsOfUnity.natCard_rootsOfUnity k 3

end Feit.E6CharacteristicTwoTorusCardR66
