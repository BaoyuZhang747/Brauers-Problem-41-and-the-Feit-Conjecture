import Feit.CarterTransportedBaseR15

/-! The opposite base is constructed by negating the actual roots and coroots.
Its positive roots are precisely the original negative roots, and negating a
simple subset preserves its actual rational root span. No chamber choice is
supplied. -/
noncomputable section
open scoped Classical
namespace Feit.CarterNegativeBaseR16

variable {I X Y : Type*} [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y] (P : RootPairing I ℚ X Y)

def negativeIndex : Equiv.Perm I where
  toFun i := P.reflectionPerm i i
  invFun i := P.reflectionPerm i i
  left_inv i := by
    letI := P.indexNeg
    change -(-i) = i
    exact neg_neg i
  right_inv i := by
    letI := P.indexNeg
    change -(-i) = i
    exact neg_neg i

theorem negativeIndex_involutive (i : I) :
    negativeIndex P (negativeIndex P i) = i :=
  (negativeIndex P).left_inv i

theorem negativeIndex_root (i : I) :
    P.root (negativeIndex P i) = -P.root i := by
  change P.root (P.reflectionPerm i i) = -P.root i
  simp only [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]

theorem negativeIndex_coroot (i : I) :
    P.coroot (negativeIndex P i) = -P.coroot i := by
  change P.coroot (P.reflectionPerm i i) = -P.coroot i
  simp only [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self]

def negativeAut : RootPairing.Aut P where
  weightMap := -LinearMap.id
  coweightMap := -LinearMap.id
  indexEquiv := negativeIndex P
  weight_coweight_transpose := by
    ext y x
    simp
  root_weightMap := by
    funext i
    simpa only [Function.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] using
      (negativeIndex_root P i).symm
  coroot_coweightMap := by
    funext i
    change -P.coroot i = P.coroot (negativeIndex P i)
    exact (negativeIndex_coroot P i).symm
  bijective_weightMap := by
    change Function.Bijective (fun x : X => -x)
    exact ⟨neg_injective, fun x => ⟨-x, neg_neg x⟩⟩
  bijective_coweightMap := by
    change Function.Bijective (fun y : Y => -y)
    exact ⟨neg_injective, fun y => ⟨-y, neg_neg y⟩⟩

def negativeBase (b : P.Base) : P.Base :=
  CarterTransportedBaseR15.transport (negativeAut P) b

def negativeSet (J : Finset I) : Finset I := J.map (negativeIndex P).toEmbedding

theorem negativeBase_support (b : P.Base) :
    (negativeBase P b).support = negativeSet P b.support := rfl

theorem negativeBase_isPos (b : P.Base) (i : I) :
    (negativeBase P b).IsPos i ↔ ¬b.IsPos i := by
  have ht := CarterTransportedBaseR15.transport_isPos (negativeAut P) b
    (negativeIndex P i)
  change (negativeBase P b).IsPos (negativeIndex P (negativeIndex P i)) ↔
    b.IsPos (negativeIndex P i) at ht
  rw [negativeIndex_involutive] at ht
  apply ht.trans
  letI := P.indexNeg
  change b.IsPos (-i) ↔ ¬b.IsPos i
  exact RootPairing.Base.IsPos.neg_iff_not b i

theorem negativeSet_span (J : Finset I) :
    Submodule.span ℚ (P.root '' (negativeSet P J : Set I)) =
      Submodule.span ℚ (P.root '' (J : Set I)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    change P.root (negativeIndex P j) ∈ Submodule.span ℚ (P.root '' (J : Set I))
    rw [negativeIndex_root]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    have hn : -P.root i ∈ Submodule.span ℚ (P.root '' (negativeSet P J : Set I)) := by
      rw [← negativeIndex_root P i]
      exact Submodule.subset_span ⟨negativeIndex P i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩
    change P.root i ∈ Submodule.span ℚ (P.root '' (negativeSet P J : Set I))
    have hnn := Submodule.neg_mem _ hn
    rw [neg_neg] at hnn
    exact hnn

open CarterSplitRootCarrierR14
variable {G : Type*} [Group G] [Fintype G] [Fintype I]
  [P.IsCrystallographic] [P.IsReduced] {b : P.Base} {D : BNSubgroups G}

theorem rootSpan_negativeSet (C : RootCoordinates P b D) (J : Finset I) :
    C.rootSpan (negativeSet P J) = C.rootSpan J := negativeSet_span P J

end Feit.CarterNegativeBaseR16
