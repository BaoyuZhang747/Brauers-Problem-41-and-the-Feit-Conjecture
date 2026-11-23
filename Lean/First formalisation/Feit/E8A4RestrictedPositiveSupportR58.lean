import Feit.RootPositiveSpanSummandsR15
import Feit.TypeA4LatticeRationalFormR20

/-! The eight adjacent roots of the SAME restricted positive base.

The root-coordinate map and its positive-root dictionary refer to the actual
restricted root pairing. They contain no selected Carter family, labeling,
wall, Hecke matrix or operator outcome. Positive-root indecomposability is
reused from R15. Only the literal A4 pair coordinate calculation is new.
The center_root identity binds these rational coordinates to the existing
integral character quotient. Actual original root/coroot and rational Borel
interpretation must be supplied when applying this theorem. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators Classical
namespace Feit.E8A4RestrictedPositiveSupportR58

abbrev V := (Fin 5 → ℚ) × (Fin 5 → ℚ)
abbrev Label := Fin 4 ⊕ Fin 4

def rootVector (i j : Fin 5) : Fin 5 → ℚ := Pi.single i 1 - Pi.single j 1

def adjacent : Label → V
  | .inl i => (rootVector i.castSucc i.succ, 0)
  | .inr i => (0, rootVector i.castSucc i.succ)

def Positive (x : V) : Prop :=
  (∃ i j : Fin 5, i < j ∧ x = (rootVector i j, 0)) ∨
    (∃ i j : Fin 5, i < j ∧ x = (0, rootVector i j))

/-- The literal rational roots are the centered images of the original
integral A4 character roots, not an independently chosen root model. -/
theorem center_root (i j : Fin 5) :
    TypeA4LatticeRationalFormR20.center (TypeADiagonalLatticesR8.root (Fin 5) i j) =
      rootVector i j := by
  rw [← TypeA4LatticeDiscriminantR20.rootInclusion_coroot]
  funext a
  rw [TypeA4LatticeRationalFormR20.center_rootInclusion]
  simp [TypeADiagonalLatticesR8.coroot, rootVector, Pi.single_apply]

private def height : V →+ ℚ where
  toFun x := (∑ i : Fin 5, -(i.val : ℚ) * x.1 i) +
    ∑ i : Fin 5, -(i.val : ℚ) * x.2 i
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring

private theorem height_left (i j : Fin 5) :
    height (rootVector i j, 0) = (j.val : ℚ) - (i.val : ℚ) := by
  simp [height, rootVector, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib, Pi.single_apply]
  <;> ring

private theorem height_right (i j : Fin 5) :
    height (0, rootVector i j) = (j.val : ℚ) - (i.val : ℚ) := by
  simp [height, rootVector, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib, Pi.single_apply]
  <;> ring

private theorem height_positive (x : V) (hx : Positive x) : 1 ≤ height x := by
  rcases hx with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · rw [height_left]
    have hn : i.val + 1 ≤ j.val := hij
    have hq : (i.val : ℚ) + 1 ≤ (j.val : ℚ) := by exact_mod_cast hn
    linarith
  · rw [height_right]
    have hn : i.val + 1 ≤ j.val := hij
    have hq : (i.val : ℚ) + 1 ≤ (j.val : ℚ) := by exact_mod_cast hn
    linarith

private theorem height_adjacent (i : Label) : height (adjacent i) = 1 := by
  cases i with
  | inl i =>
    rw [adjacent, height_left]
    change (((i.val + 1 : ℕ) : ℚ) - (i.val : ℚ)) = 1
    push_cast
    ring
  | inr i =>
    rw [adjacent, height_right]
    change (((i.val + 1 : ℕ) : ℚ) - (i.val : ℚ)) = 1
    push_cast
    ring

private theorem adjacent_positive (i : Label) : Positive (adjacent i) := by
  cases i with
  | inl i => exact Or.inl ⟨i.castSucc, i.succ, by change i.val < i.val + 1; omega, rfl⟩
  | inr i => exact Or.inr ⟨i.castSucc, i.succ, by change i.val < i.val + 1; omega, rfl⟩

private theorem adjacent_indecomposable (i : Label) (x y : V)
    (hx : Positive x) (hy : Positive y) (he : adjacent i = x + y) : False := by
  have h := congrArg height he
  rw [height_adjacent, map_add] at h
  have hx' := height_positive x hx
  have hy' := height_positive y hy
  linarith

private theorem adjacent_injective : Function.Injective adjacent := by
  have hstart (i : Fin 4) : rootVector i.castSucc i.succ i.castSucc = 1 := by
    have hn : i.castSucc ≠ i.succ := by
      intro h
      have hv := congrArg Fin.val h
      change i.val = i.val + 1 at hv
      omega
    simp [rootVector, Pi.single_apply, hn, hn.symm]
  have hinj : Function.Injective (fun i : Fin 4 => rootVector i.castSucc i.succ) := by
    intro i j h
    by_contra hij
    have hn : j.castSucc ≠ i.castSucc := by
      intro he
      exact hij ((Fin.castSucc_injective 4) he.symm)
    have hv := congrFun h i.castSucc
    change rootVector i.castSucc i.succ i.castSucc =
      rootVector j.castSucc j.succ i.castSucc at hv
    rw [hstart] at hv
    by_cases hs : j.succ = i.castSucc
    · norm_num [rootVector, Pi.single_apply, hn, hs] at hv
    · norm_num [rootVector, Pi.single_apply, hn, hs] at hv
  intro a b h
  rcases a with i | i <;> rcases b with j | j
  · exact congrArg Sum.inl (hinj (congrArg Prod.fst h))
  · have hv := congrArg (fun x : V => x.1 i.castSucc) h
    change rootVector i.castSucc i.succ i.castSucc = 0 at hv
    exact (one_ne_zero ((hstart i).symm.trans hv)).elim
  · have hv := congrArg (fun x : V => x.2 i.castSucc) h
    change rootVector i.castSucc i.succ i.castSucc = 0 at hv
    exact (one_ne_zero ((hstart i).symm.trans hv)).elim
  · exact congrArg Sum.inr (hinj (congrArg Prod.snd h))

private theorem root_decomposition (i j : Fin 5) (hij : i < j) :
    (∃ a : Fin 4, i = a.castSucc ∧ j = a.succ) ∨
      ∃ k : Fin 5, i < k ∧ k < j ∧
        rootVector i j = rootVector i k + rootVector k j := by
  by_cases he : j.val = i.val + 1
  · let a : Fin 4 := ⟨i.val, by omega⟩
    exact Or.inl ⟨a, Fin.ext rfl, Fin.ext he⟩
  · let k : Fin 5 := ⟨i.val + 1, by omega⟩
    refine Or.inr ⟨k, ?_, ?_, ?_⟩
    · change i.val < i.val + 1
      omega
    · change i.val + 1 < j.val
      omega
    · unfold rootVector
      abel

private theorem positive_adjacent_or_sum (x : V) (hx : Positive x) :
    (∃ i : Label, x = adjacent i) ∨
      ∃ y z : V, Positive y ∧ Positive z ∧ x = y + z := by
  rcases hx with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · rcases root_decomposition i j hij with ⟨a, rfl, rfl⟩ | ⟨k, hik, hkj, he⟩
    · exact Or.inl ⟨.inl a, rfl⟩
    · refine Or.inr ⟨(rootVector i k, 0), (rootVector k j, 0),
        Or.inl ⟨i, k, hik, rfl⟩, Or.inl ⟨k, j, hkj, rfl⟩, ?_⟩
      exact Prod.ext he (zero_add 0).symm
  · rcases root_decomposition i j hij with ⟨a, rfl, rfl⟩ | ⟨k, hik, hkj, he⟩
    · exact Or.inl ⟨.inr a, rfl⟩
    · refine Or.inr ⟨(0, rootVector i k), (0, rootVector k j),
        Or.inr ⟨i, k, hik, rfl⟩, Or.inr ⟨k, j, hkj, rfl⟩, ?_⟩
      exact Prod.ext (zero_add 0).symm he

variable {I X Y : Type*} [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {Q : RootPairing I ℚ X Y} [Q.IsCrystallographic] [Q.IsReduced]
  (beta : Q.Base) (coordinate : X →ₗ[ℚ] V)
  (hinj : Function.Injective coordinate)
  (hpositive : ∀ a, beta.IsPos a ↔ Positive (coordinate (Q.root a)))
  (hcoverage : ∀ x, Positive x → ∃ a, coordinate (Q.root a) = x)

include hinj hpositive hcoverage in
/-- The eight-root support is derived from the actual positive-root
dictionary, before any Carter T or normalization tuple is considered. -/
theorem mem_support_iff_adjacent (a : I) :
    a ∈ beta.support ↔ ∃ i : Label, coordinate (Q.root a) = adjacent i := by
  constructor
  · intro ha
    have hpos := (hpositive a).mp (beta.isPos_of_mem_support ha)
    rcases positive_adjacent_or_sum _ hpos with h | ⟨y, z, hy, hz, he⟩
    · exact h
    · obtain ⟨b, hb⟩ := hcoverage y hy
      obtain ⟨c, hc⟩ := hcoverage z hz
      have hroot : Q.root a = Q.root b + Q.root c := by
        apply hinj
        rw [map_add, hb, hc]
        exact he
      have hbpos : beta.IsPos b := (hpositive b).mpr (hb.symm ▸ hy)
      have hcpos : beta.IsPos c := (hpositive c).mpr (hc.symm ▸ hz)
      exact (RootPositiveSpanSummandsR15.simple_indecomposable
        beta a ha b c hbpos hcpos hroot).elim
  · rintro ⟨i, hi⟩
    apply RootPositiveSpanSummandsR15.mem_support_of_indecomposable beta a
      ((hpositive a).mpr (hi.symm ▸ adjacent_positive i))
    intro b c hb hc he
    apply adjacent_indecomposable i (coordinate (Q.root b))
      (coordinate (Q.root c)) ((hpositive b).mp hb) ((hpositive c).mp hc)
    rw [← hi, he, map_add]

include hinj hpositive hcoverage in
/-- Construct the finite support labeling from the literal eight roots.
No labeling of a selected Carter family is an input. -/
theorem exists_support_equiv :
    ∃ e : Label ≃ beta.support,
      ∀ i, coordinate (Q.root (e i).val) = adjacent i := by
  let f : beta.support → Label := fun a =>
    Classical.choose ((mem_support_iff_adjacent beta coordinate hinj hpositive hcoverage a.val).mp
      a.property)
  have hf (a : beta.support) : coordinate (Q.root a.val) = adjacent (f a) :=
    Classical.choose_spec
      ((mem_support_iff_adjacent beta coordinate hinj hpositive hcoverage a.val).mp a.property)
  have hfinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Q.root.injective
    apply hinj
    rw [hf, hf, h]
  have hfsurj : Function.Surjective f := by
    intro i
    obtain ⟨a, ha⟩ := hcoverage (adjacent i) (adjacent_positive i)
    have hmem := (mem_support_iff_adjacent beta coordinate hinj hpositive hcoverage a).mpr ⟨i, ha⟩
    refine ⟨⟨a, hmem⟩, adjacent_injective ?_⟩
    exact (hf ⟨a, hmem⟩).symm.trans ha
  let e : beta.support ≃ Label := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  refine ⟨e.symm, ?_⟩
  intro i
  have h := hf (e.symm i)
  change coordinate (Q.root (e.symm i).val) = adjacent (e (e.symm i)) at h
  rw [Equiv.apply_symm_apply] at h
  exact h

end Feit.E8A4RestrictedPositiveSupportR58
