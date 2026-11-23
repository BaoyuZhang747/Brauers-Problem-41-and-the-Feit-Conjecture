import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Order.WellFounded

/-! Unitriangular inversion for actual module elements over a ring. A strictly
lower span relation is inverted by well-founded induction; diagonal and support
statements are deduced for actual basis coordinates, not supplied as data.
-/
noncomputable section
namespace Feit.TriangularBasisChangeR3
variable {R M I : Type*} [Ring R] [AddCommGroup M] [Module R M]
variable (r : I → I → Prop)

def lowerSpan (a : I → M) (i : I) : Submodule R M :=
  Submodule.span R (a '' {j | r j i})

theorem inverse_lower_span (hw : WellFounded r)
    (ht : ∀ {i j k}, r i j → r j k → r i k) (a b : I → M)
    (h : ∀ i, b i - a i ∈ lowerSpan (R:=R) r a i) :
    ∀ i, a i - b i ∈ lowerSpan (R:=R) r b i := by
  intro i
  induction i using hw.induction with
  | h i ih =>
    have hle : lowerSpan (R:=R) r a i ≤ lowerSpan (R:=R) r b i := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, hji, rfl⟩
      have hd : a j - b j ∈ lowerSpan (R:=R) r b i := by
        apply (Submodule.span_mono ?_) (ih j hji)
        rintro _ ⟨k, hkj, rfl⟩
        exact ⟨k, ht hkj hji, rfl⟩
      have hb : b j ∈ lowerSpan (R:=R) r b i :=
        Submodule.subset_span ⟨j,hji,rfl⟩
      change a j ∈ lowerSpan (R:=R) r b i
      simpa only [sub_add_cancel] using (lowerSpan (R:=R) r b i).add_mem hd hb
    simpa only [neg_sub] using (lowerSpan (R:=R) r b i).neg_mem (hle (h i))

variable (b : Module.Basis I R M) (a : I → M)

theorem coordinate_zero_of_lower_span {i j : I}
    (hx : a i - b i ∈ lowerSpan (R:=R) r b i) (hj : ¬ r j i) (hji : j ≠ i) :
    b.repr (a i) j = 0 := by
  classical
  have hs := b.repr_support_subset_of_mem_span {j | r j i} hx
  have hn : j ∉ (b.repr (a i - b i)).support := fun hjmem => hj (hs hjmem)
  have hz := Finsupp.notMem_support_iff.mp hn
  simpa [map_sub, b.repr_self, Finsupp.single_apply, Ne.symm hji] using hz

theorem coordinate_self_of_lower_span {i : I}
    (hx : a i - b i ∈ lowerSpan (R:=R) r b i) (hi : ¬ r i i) :
    b.repr (a i) i = 1 := by
  classical
  have hs := b.repr_support_subset_of_mem_span {j | r j i} hx
  have hn : i ∉ (b.repr (a i - b i)).support := fun himem => hi (hs himem)
  have hz := Finsupp.notMem_support_iff.mp hn
  have he : b.repr (a i) i - 1 = 0 := by
    simpa [map_sub, b.repr_self, Finsupp.single_apply] using hz
  exact sub_eq_zero.mp he

theorem coordinates_unitriangular (hw : WellFounded r)
    (ht : ∀ {i j k}, r i j → r j k → r i k)
    (h : ∀ i, b i - a i ∈ lowerSpan (R:=R) r a i) :
    (∀ i, b.repr (a i) i = 1) ∧
      (∀ i j, ¬ r j i → j ≠ i → b.repr (a i) j = 0) := by
  have hinv := inverse_lower_span r hw ht a b h
  exact ⟨fun i => coordinate_self_of_lower_span r b a (hinv i) (hw.irrefl.irrefl i),
    fun i j hj hji => coordinate_zero_of_lower_span r b a (hinv i) hj hji⟩

end Feit.TriangularBasisChangeR3
