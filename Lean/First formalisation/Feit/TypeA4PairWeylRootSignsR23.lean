import Feit.TypeA4PairWeylPermutationGenerationR23

/-! Signs on the original norm-two root index, measured by the actual rational
base. The same integral simple reflection permutes the positive roots other
than its own root. This is unrelated to positivity in a selected subsystem. -/
noncomputable section
namespace Feit.TypeA4PairWeylRootSignsR23
open TypeA4PairGlueLatticeR20 TypeA4PairRootDatumR21 TypeA4PairActualWeylR21
open TypeA4PairRationalRootPairingR21 TypeA4PairRationalRootBaseR21
open TypeA4PairRootWordCoverageR22

def Positive (r : Root) : Prop := base.IsPos r

def negRoot (r : Root) : Root := reflectionPerm r r

theorem negRoot_val (r : Root) : (negRoot r).val = -r.val :=
  rational_reflectionPerm_self_val r

theorem negRoot_involutive : Function.Involutive negRoot := by
  intro r
  apply Subtype.ext
  rw [negRoot_val, negRoot_val, neg_neg]

theorem positive_simple (i : Fin 8) : Positive (basisRoot i) :=
  base.isPos_of_mem_support (basisRoot_mem_support i)

theorem positive_negRoot_iff (r : Root) : Positive (negRoot r) ↔ ¬ Positive r := by
  exact RootPairing.Base.IsPos.neg_iff_not base r

theorem weyl_negRoot (w : datum.weylGroup) (r : Root) :
    datum.weylGroupToPerm w (negRoot r) = negRoot (datum.weylGroupToPerm w r) := by
  apply datum.root.injective
  rw [← datum.weylGroup_apply_root]
  change weight w (negRoot r).val = (negRoot (datum.weylGroupToPerm w r)).val
  rw [negRoot_val, negRoot_val, map_neg]
  congr 1
  exact datum.weylGroup_apply_root w r

theorem simple_reflection_positive (i : Fin 8) (r : Root)
    (hr : Positive r) (hne : r ≠ basisRoot i) :
    Positive (reflectionPerm (basisRoot i) r) := by
  letI : Finite Root := TypeA4PairRootFiniteR21.finite_root
  letI : pairing.IsCrystallographic := ⟨TypeA4PairRationalRootSystemR21.pairing_integer⟩
  letI : pairing.IsReduced := TypeA4PairRationalRootReducedR21.isReduced
  exact RootPairing.Base.IsPos.reflectionPerm hr (basisRoot_mem_support i) hne

theorem simple_reflection_ne_of_positive (i : Fin 8) (r : Root) (hr : Positive r) :
    reflectionPerm (basisRoot i) r ≠ basisRoot i := by
  intro he
  have he' := congrArg (reflectionPerm (basisRoot i)) he
  have hinv : reflectionPerm (basisRoot i) (reflectionPerm (basisRoot i) r) = r :=
    (reflectionPerm (basisRoot i)).apply_symm_apply r
  rw [hinv] at he'
  have hn : Positive (negRoot (basisRoot i)) := by
    change Positive (reflectionPerm (basisRoot i) (basisRoot i))
    rw [← he']
    exact hr
  exact (positive_negRoot_iff _).mp hn (positive_simple i)

def simplePositiveComplementEquiv (i : Fin 8) :
    {r : Root // Positive r ∧ r ≠ basisRoot i} ≃
      {r : Root // Positive r ∧ r ≠ basisRoot i} where
  toFun r := ⟨reflectionPerm (basisRoot i) r.val,
    simple_reflection_positive i r.val r.property.1 r.property.2,
    simple_reflection_ne_of_positive i r.val r.property.1⟩
  invFun r := ⟨reflectionPerm (basisRoot i) r.val,
    simple_reflection_positive i r.val r.property.1 r.property.2,
    simple_reflection_ne_of_positive i r.val r.property.1⟩
  left_inv r := Subtype.ext ((reflectionPerm (basisRoot i)).apply_symm_apply r.val)
  right_inv r := Subtype.ext ((reflectionPerm (basisRoot i)).apply_symm_apply r.val)

theorem simplePositiveComplementEquiv_apply (i : Fin 8)
    (r : {r : Root // Positive r ∧ r ≠ basisRoot i}) :
    (simplePositiveComplementEquiv i r).val = reflectionPerm (basisRoot i) r.val := rfl

end Feit.TypeA4PairWeylRootSignsR23
