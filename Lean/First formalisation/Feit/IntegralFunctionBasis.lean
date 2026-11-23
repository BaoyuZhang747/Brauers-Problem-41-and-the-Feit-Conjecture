import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Module.BigOperators

/-! A basis of actual functions determines both support and the integral
coefficient isomorphism. This algebra lemma never assumes those conclusions
as part of the meaning of a function basis. -/

noncomputable section
namespace Feit.IntegralFunctionBasis

universe u v w x
variable {I : Type u} {C : Type v} {J : Type w} {M : Type x}
  [Fintype I] [Fintype C] [Fintype J] [AddCommGroup M]

/-- Being a Z-basis of the lattice spanned by the specified functions. -/
def IsBasisOfLattice (a : I → M) (b : J → M) : Prop :=
  LinearIndependent ℤ a ∧ Submodule.span ℤ (Set.range a) = Submodule.span ℤ (Set.range b)

def coefficientMap (d : I → C → ℤ) : (I → ℤ) →ₗ[ℤ] (C → ℤ) where
  toFun f c := ∑ i, f i * d i c
  map_add' f g := by ext c; simp [add_mul, Finset.sum_add_distrib]
  map_smul' z f := by ext c; simp [Finset.mul_sum, mul_assoc]

def selectedCoefficientMap (d : I → C → ℤ) (e : J → C) :
    (I → ℤ) →ₗ[ℤ] (J → ℤ) where
  toFun f j := coefficientMap d f (e j)
  map_add' f g := by ext j; exact congrFun (map_add (coefficientMap d) f g) (e j)
  map_smul' z f := by ext j; exact congrFun (map_smul (coefficientMap d) z f) (e j)

private def push (e : J → C) (z : J → ℤ) (c : C) : ℤ := by
  classical
  exact ∑ j, if e j = c then z j else 0

omit [Fintype C] in
private theorem push_apply (e : J → C) (he : Function.Injective e) (z : J → ℤ) (j : J) :
    push e z (e j) = z j := by
  classical
  simp [push, he.eq_iff]

private theorem sum_push (b : C → M) (e : J → C) (z : J → ℤ) :
    Fintype.linearCombination ℤ b (push e z) =
      Fintype.linearCombination ℤ (fun j => b (e j)) z := by
  classical
  simp only [Fintype.linearCombination_apply, push, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_smul, zero_smul]
  simp

theorem linearCombination_coefficientMap (a : I → M) (b : C → M) (d : I → C → ℤ)
    (hcol : ∀ i, a i = ∑ c, d i c • b c) (f : I → ℤ) :
    Fintype.linearCombination ℤ b (coefficientMap d f) = Fintype.linearCombination ℤ a f := by
  classical
  change (∑ c, (∑ i, f i * d i c) • b c) = ∑ i, f i • a i
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [hcol i, Finset.smul_sum]

/-- A source-shaped function basis forces the actual coefficient map to be
bijective and forces every coefficient outside the selected family to vanish. -/
theorem bijective_and_supported (a : I → M) (b : C → M) (d : I → C → ℤ)
    (e : J → C) (he : Function.Injective e) (hb : LinearIndependent ℤ b)
    (hcol : ∀ i, a i = ∑ c, d i c • b c)
    (hbase : IsBasisOfLattice a (fun j => b (e j))) :
    Function.Bijective (selectedCoefficientMap d e) ∧
      ∀ i c, c ∉ Set.range e → d i c = 0 := by
  classical
  have hrecover (f : I → ℤ) (z : J → ℤ)
      (hz : Fintype.linearCombination ℤ (fun j => b (e j)) z =
        Fintype.linearCombination ℤ a f) : coefficientMap d f = push e z := by
    apply hb.fintypeLinearCombination_injective
    rw [linearCombination_coefficientMap a b d hcol, sum_push, hz]
  have hex (f : I → ℤ) : ∃ z : J → ℤ,
      Fintype.linearCombination ℤ (fun j => b (e j)) z =
        Fintype.linearCombination ℤ a f := by
    have hm : Fintype.linearCombination ℤ a f ∈ Submodule.span ℤ (Set.range a) := by
      rw [← Fintype.range_linearCombination]
      exact ⟨f, rfl⟩
    rw [hbase.2, ← Fintype.range_linearCombination] at hm
    exact hm
  have hcomm (f : I → ℤ) :
      Fintype.linearCombination ℤ (fun j => b (e j)) (selectedCoefficientMap d e f) =
        Fintype.linearCombination ℤ a f := by
    obtain ⟨z, hz⟩ := hex f
    have hf : selectedCoefficientMap d e f = z := by
      ext j
      change coefficientMap d f (e j) = z j
      rw [hrecover f z hz, push_apply e he]
    rw [hf, hz]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro f g hfg
    apply hbase.1.fintypeLinearCombination_injective
    rw [← hcomm f, ← hcomm g, hfg]
  · intro z
    have hm : Fintype.linearCombination ℤ (fun j => b (e j)) z ∈
        Submodule.span ℤ (Set.range (fun j => b (e j))) := by
      rw [← Fintype.range_linearCombination]
      exact ⟨z, rfl⟩
    rw [← hbase.2, ← Fintype.range_linearCombination] at hm
    obtain ⟨f, hf⟩ := hm
    refine ⟨f, ?_⟩
    ext j
    change coefficientMap d f (e j) = z j
    rw [hrecover f z hf.symm, push_apply e he]
  · intro i c hc
    obtain ⟨z, hz⟩ := hex (Pi.single i 1)
    have h := congrFun (hrecover (Pi.single i 1) z hz) c
    have hne : ∀ j, e j ≠ c := fun j hj => hc ⟨j, hj⟩
    simpa [coefficientMap, Pi.single_apply, push, hne] using h

end Feit.IntegralFunctionBasis
