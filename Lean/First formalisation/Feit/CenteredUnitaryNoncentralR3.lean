import Feit.CenteredUnitaryTransvectionsR3
import Feit.CenteredUnitaryFiniteCountsR3
import Feit.CentralSimplePSubgroupNormalizerR2

/-!
The original signed-unitary positive filtration embeds in the determinant-one
ambient group. A centered string of length at least two supplies an explicit
noncentral member of both U1 and U2. The proper normalizer and literal pair
stabilizer follow from the actual p-group theorem, with the perfectness and
simple central quotient of the ambient SU group still explicit.
-/

noncomputable section
namespace Feit.CenteredUnitaryNoncentralR3

open QuadraticFiniteFieldTraceOneR2 CenteredStringHermitianR2 CenteredUnitaryCayleyR2
open CenteredUnitaryFiltrationR2 CenteredUnitaryTransvectionsR3
open WeightedMatrixFiltrationR2 MatrixWeightTracePairingR2
open WeightedUnipotentSubgroupsR2 WeightedUnipotentSpecialLinearR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The actual positive filtration has determinant one by its nilpotent support. -/
def toSpecialUnitary (a : ℤ) (ha : 0 < a) :
    unitaryFiltration F K hquad lengths a ha →*
      specialUnitarySubgroup F K hquad lengths where
  toFun u := ⟨u.val, (mem_specialUnitarySubgroup F K hquad lengths u.val).2
    ⟨(mem_unitarySubgroup F K hquad lengths u.val).1 u.property.1,
      det_eq_one (CenteredJordanSumR2.weights lengths) a ha ⟨u.val, u.property.2⟩⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem toSpecialUnitary_val (a : ℤ) (ha : 0 < a)
    (u : unitaryFiltration F K hquad lengths a ha) :
    (toSpecialUnitary F K hquad lengths a ha u).val = u.val := rfl

theorem toSpecialUnitary_injective (a : ℤ) (ha : 0 < a) :
    Function.Injective (toSpecialUnitary F K hquad lengths a ha) :=
  fun _ _ h => Subtype.ext
    (congrArg (fun t : specialUnitarySubgroup F K hquad lengths => t.val) h)

/-- The same filtration viewed inside the actual determinant-one unitary group. -/
def specialUnitaryFiltration (a : ℤ) (ha : 0 < a) :
    Subgroup (specialUnitarySubgroup F K hquad lengths) :=
  (toSpecialUnitary F K hquad lengths a ha).range

theorem transvection_mem (a : ℤ) (ha : 0 < a)
    (i j : CenteredJordanSumR2.Index lengths) (hne : i ≠ j)
    (hrev : reversal lengths i = j)
    (hij : a ≤ CenteredJordanSumR2.weights lengths i - CenteredJordanSumR2.weights lengths j) :
    transvection F K hquad lengths i j hne hrev ∈
      specialUnitaryFiltration F K hquad lengths a ha := by
  let t := transvection F K hquad lengths i j hne hrev
  have ht : t.val ∈ unitaryFiltration F K hquad lengths a ha := by
    refine ⟨t.property.1, ?_⟩
    change (transvection F K hquad lengths i j hne hrev).val.val - 1 ∈
      filtration K (CenteredJordanSumR2.weights lengths) a
    rw [transvection_val, add_sub_cancel_left]
    exact grade_le_filtration _ a _ hij (single_mem_grade _ i j _)
  exact ⟨⟨t.val, ht⟩, rfl⟩

theorem not_le_center (a : ℤ) (ha : 0 < a)
    (i j : CenteredJordanSumR2.Index lengths) (hrev : reversal lengths i = j)
    (hij : a ≤ CenteredJordanSumR2.weights lengths i - CenteredJordanSumR2.weights lengths j) :
    ¬ specialUnitaryFiltration F K hquad lengths a ha ≤
      Subgroup.center (specialUnitarySubgroup F K hquad lengths) := by
  have hne : i ≠ j := by intro h; have hh := hij; rw [h, sub_self] at hh; omega
  intro hc
  exact transvection_not_mem_center F K hquad lengths i j hne hrev
    (hc (transvection_mem F K hquad lengths a ha i j hne hrev hij))

/-- Centered endpoints have positive weight difference at least two. -/
theorem centered_not_le_center (a : ℤ) (ha : 0 < a) (ha2 : a ≤ 2)
    (s : S) (hs : 2 ≤ lengths s) :
    ¬ specialUnitaryFiltration F K hquad lengths a ha ≤
      Subgroup.center (specialUnitarySubgroup F K hquad lengths) := by
  let i : CenteredJordanSumR2.Index lengths := ⟨s, ⟨0, by omega⟩⟩
  apply not_le_center F K hquad lengths a ha i (reversal lengths i) rfl
  rw [weights_reversal]
  dsimp [i, CenteredJordanSumR2.weights, CenteredJordanStringsR2.weight]
  omega

theorem isPGroup (p : ℕ) [CharP F p] (a : ℤ) (ha : 0 < a) :
    IsPGroup p (specialUnitaryFiltration F K hquad lengths a ha) :=
  (isPGroup_unitaryFiltration F K hquad lengths p a ha).of_surjective
    (toSpecialUnitary F K hquad lengths a ha).rangeRestrict
    (toSpecialUnitary F K hquad lengths a ha).rangeRestrict_surjective

theorem centered_normalizer_lt_top (p : ℕ) [Fact p.Prime] [CharP F p]
    [Group.IsPerfect (specialUnitarySubgroup F K hquad lengths)]
    [IsSimpleGroup (specialUnitarySubgroup F K hquad lengths ⧸
      Subgroup.center (specialUnitarySubgroup F K hquad lengths))]
    (a : ℤ) (ha : 0 < a) (ha2 : a ≤ 2) (s : S) (hs : 2 ≤ lengths s) :
    Subgroup.normalizer
      (specialUnitaryFiltration F K hquad lengths a ha :
        Set (specialUnitarySubgroup F K hquad lengths)) < ⊤ := by
  let : Finite K := finite_extension F K hquad
  exact CentralSimplePSubgroupNormalizerR2.normalizer_lt_top p _
    (isPGroup F K hquad lengths p a ha)
    (centered_not_le_center F K hquad lengths a ha ha2 s hs)

section Character

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

theorem centered_pair_stabilizer_lt_top (p : ℕ) [Fact p.Prime] [CharP F p]
    [Group.IsPerfect (specialUnitarySubgroup F K hquad lengths)]
    [IsSimpleGroup (specialUnitarySubgroup F K hquad lengths ⧸
      Subgroup.center (specialUnitarySubgroup F K hquad lengths))]
    (a : ℤ) (ha : 0 < a) (ha2 : a ≤ 2) (s : S) (hs : 2 ≤ lengths s)
    (η : Irr (specialUnitaryFiltration F K hquad lengths a ha)) :
    (IsotypicStabilizerTraceR2.inclusion _ η).range < ⊤ := by
  let : Finite K := finite_extension F K hquad
  exact CentralSimplePSubgroupNormalizerR2.pair_stabilizer_lt_top _ η p
    (isPGroup F K hquad lengths p a ha)
    (centered_not_le_center F K hquad lengths a ha ha2 s hs)

end Character
end Feit.CenteredUnitaryNoncentralR3
