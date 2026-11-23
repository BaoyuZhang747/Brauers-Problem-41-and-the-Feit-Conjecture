import Feit.CarterLongestConjugationR15
import Feit.RootInversionLengthR15

/-! An actual shortest representative in each standard parabolic Weyl
 double coset. Positivity of both simple-root images is derived from
 minimality and the proved root/length dictionary. -/
noncomputable section
open scoped Classical
namespace Feit.CarterDistinguishedDoubleCosetR17
open CarterSplitRootCarrierR14 CarterLongestConjugationR15 RootCoxeterLengthR14

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G} (C : RootCoordinates P b D)

def inDoubleCoset (J K : Finset I) (w x : D.W) : Prop :=
  ∃ u ∈ subsystem C J, ∃ v ∈ subsystem C K, x = u * w * v

theorem self_mem (J K : Finset I) (w : D.W) : inDoubleCoset C J K w w := by
  exact ⟨1, (subsystem C J).one_mem, 1, (subsystem C K).one_mem,
    by simp only [one_mul, mul_one]⟩

theorem mul_left_mem (J K : Finset I) (w x u : D.W)
    (hu : u ∈ subsystem C J) (hx : inDoubleCoset C J K w x) :
    inDoubleCoset C J K w (u * x) := by
  obtain ⟨v, hv, z, hz, rfl⟩ := hx
  exact ⟨u * v, (subsystem C J).mul_mem hu hv, z, hz, by simp only [mul_assoc]⟩

theorem mul_right_mem (J K : Finset I) (w x v : D.W)
    (hv : v ∈ subsystem C K) (hx : inDoubleCoset C J K w x) :
    inDoubleCoset C J K w (x * v) := by
  obtain ⟨u, hu, z, hz, rfl⟩ := hx
  exact ⟨u, hu, z * v, (subsystem C K).mul_mem hz hv, by simp only [mul_assoc]⟩

theorem reflection_mem (J : Finset I) (a : I) (ha : a ∈ J) :
    rootReflection P C.rootWeyl a ∈ subsystem C J :=
  Subgroup.subset_closure ⟨a, ha, rfl⟩

theorem exists_minimal_positive (J K : Finset I)
    (hJ : J ⊆ b.support) (hK : K ⊆ b.support) (w : D.W) :
    ∃ x : D.W, inDoubleCoset C J K w x ∧
      (∀ y : D.W, inDoubleCoset C J K w y → C.coxeter.length x ≤ C.coxeter.length y) ∧
      (∀ a ∈ K, b.IsPos (C.act x a)) ∧
      (∀ a ∈ J, b.IsPos (C.act x⁻¹ a)) := by
  have hex : ∃ n : ℕ, ∃ x : D.W,
      inDoubleCoset C J K w x ∧ C.coxeter.length x = n :=
    ⟨C.coxeter.length w, w, self_mem C J K w, rfl⟩
  obtain ⟨x, hx, hlen⟩ := Nat.find_spec hex
  have hmin (y : D.W) (hy : inDoubleCoset C J K w y) :
      C.coxeter.length x ≤ C.coxeter.length y := by
    rw [hlen]
    exact Nat.find_min' hex ⟨y, hy, rfl⟩
  refine ⟨x, hx, hmin, ?_, ?_⟩
  · intro a ha
    by_contra hn
    have hlt := length_mul_reflection_lt_of_negative P b C.coxeter C.rootWeyl
      C.simple_compat x a (b.isPos_of_mem_support (hK ha)) hn
    exact (not_lt_of_ge (hmin _ (mul_right_mem C J K w x _
      (reflection_mem C K a ha) hx))) hlt
  · intro a ha
    by_contra hn
    let i : b.support := ⟨a, hJ ha⟩
    have hd := (RootInversionLengthR15.negative_inverse_iff_left_descent
      P b C.coxeter C.rootWeyl C.simple_compat x i).mp hn
    have hlt := C.coxeter.isLeftDescent_iff.mp hd
    have hs : C.coxeter.simple i ∈ subsystem C J := by
      rw [← rootReflection_simple P b C.coxeter C.rootWeyl C.simple_compat i]
      exact reflection_mem C J a ha
    have hm := hmin _ (mul_left_mem C J K w x _ hs hx)
    omega

end Feit.CarterDistinguishedDoubleCosetR17
