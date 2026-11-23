import Feit.TypeA4PairTorusInnerCoefficientsR22
import Feit.CyclicAutomorphismAmbient
import Mathlib.Algebra.Ring.Aut

/-! The centralizer of the SAME root-generated matrix group in its actual
cyclic coefficient ambient has trivial intersection with elements whose
left matrix coordinate lies in the literal torus. Cyclic coefficient powers
and their innerness equation are derived, not supplied. No reduction of an
arbitrary inner implementer to this torus, or original Carter identification,
is asserted. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairTorusCoefficientCentralizerR22
open TypeA4PairGlueLatticeR20 TypeA4PairIntegralRootMatricesR21
open TypeA4PairRankOneFactorizationR21 TypeA4PairTorusMatricesR21
open TypeA4PairTorusGenerationR21 TypeA4PairRootGeneratedCoefficientsR21
open TypeA4PairTorusInnerCoefficientsR22 CyclicAutomorphismAmbient

attribute [local instance] rootFintype

variable (k : Type*) [Field k]

def coefficientAction : RingAut k →* MulAut (rootGenerated k) where
  toFun := coefficientAut k
  map_one' := by
    apply MulEquiv.ext
    intro u
    apply Subtype.ext
    apply Units.ext
    ext i j
    rfl
  map_mul' σ τ := by
    apply MulEquiv.ext
    intro u
    apply Subtype.ext
    apply Units.ext
    ext i j
    rfl

theorem exists_coefficient_of_cyclic (σ : k ≃+* k)
    (a : Subgroup.zpowers (coefficientAut k σ)) :
    ∃ τ : k ≃+* k, coefficientAut k τ = a.val := by
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp a.property
  refine ⟨σ ^ z, ?_⟩
  exact (map_zpow (coefficientAction k) σ z).trans hz

theorem eq_one_of_centralizes_with_torus_left (σ : k ≃+* k)
    (c : Ambient (coefficientAut k σ))
    (hc : c ∈ Subgroup.centralizer (normal (coefficientAut k σ) : Set _))
    (ht : ∃ t : glued →+ Additive kˣ,
      (c.left : (Matrix Index Index k)ˣ) = torusUnit k t) : c = 1 := by
  obtain ⟨t, ht⟩ := ht
  obtain ⟨τ, hτ⟩ := exists_coefficient_of_cyclic k σ c.right
  have hcomm (u : rootGenerated k) : u * c.left = c.left * c.right.val u := by
    have hu : SemidirectProduct.inl u ∈ normal (coefficientAut k σ) := by
      change (SemidirectProduct.inl u : Ambient (coefficientAut k σ)).right = 1
      rfl
    have h := congrArg SemidirectProduct.left
      ((Subgroup.mem_centralizer_iff.mp hc) (SemidirectProduct.inl u) hu)
    simpa only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, Subgroup.subtype_apply] using h
  have hinner : coefficientAut k τ = MulAut.conj c.left⁻¹ := by
    rw [hτ]
    apply MulEquiv.ext
    intro u
    rw [MulAut.conj_apply, inv_inv]
    calc
      c.right.val u = c.left⁻¹ * (c.left * c.right.val u) :=
        (inv_mul_cancel_left c.left (c.right.val u)).symm
      _ = c.left⁻¹ * (u * c.left) := congrArg (fun v => c.left⁻¹ * v) (hcomm u).symm
      _ = c.left⁻¹ * u * c.left := (mul_assoc _ _ _).symm
  have hT : (⟨torusUnit k (-t), torusUnit_mem k (-t)⟩ : rootGenerated k) =
      c.left⁻¹ := by
    apply Subtype.ext
    change torusUnit k (-t) = (c.left : (Matrix Index Index k)ˣ)⁻¹
    rw [ht, torusUnit_neg]
  have hrigid := eq_refl_and_torusUnit_eq_one_of_inner k τ (-t) (by
    rw [hT]
    exact hinner)
  have hright : c.right = 1 := by
    apply Subtype.ext
    change c.right.val = 1
    rw [← hτ, hrigid.1]
    change coefficientAction k (1 : RingAut k) = 1
    exact map_one _
  have hleft : c.left = 1 := by
    have hi : c.left⁻¹ = 1 := by
      rw [← hT]
      apply Subtype.ext
      exact hrigid.2
    exact inv_eq_one.mp hi
  exact SemidirectProduct.ext hleft hright

end Feit.TypeA4PairTorusCoefficientCentralizerR22
