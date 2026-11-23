import Feit.ModularBlockQuotientInflationR2
import Feit.RepresentationIdempotentCornerR2

/-! The actual ambient field operator in the split E6 argument.
The weighted Borel average is fixed by reindexing its original subgroup sum.
On the literal principal ideal K[G]e, the group automorphism then commutes
with right multiplication by e*n_w*e for every fixed representative n_w.
No linear independence on a selected simple component is assumed.
The original Borel/character stability, representative fixedness and the
Hecke-generator identification remain the precise geometric inputs. -/

noncomputable section
open scoped BigOperators
namespace Feit.E6AmbientHeckeFieldR44

section Algebra
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

abbrev PrincipalSpace (e : A) := LinearMap.range (LinearMap.mulRight K e)

/-- The actual image of multiplication by e, with no chosen model. -/
def onPrincipalSpace (f : A ≃ₐ[K] A) (e : A) (he : f e = e) :
    PrincipalSpace (K := K) e ≃ₗ[K] PrincipalSpace (K := K) e where
  toFun x := ⟨f x.val, by
    obtain ⟨y, hy⟩ := x.property
    refine ⟨f y, ?_⟩
    change f y * e = f x.val
    change y * e = x.val at hy
    simpa only [map_mul, he] using congrArg f hy⟩
  invFun x := ⟨f.symm x.val, by
    obtain ⟨y, hy⟩ := x.property
    refine ⟨f.symm y, ?_⟩
    change f.symm y * e = f.symm x.val
    have hs : f.symm e = e := by
      simpa only [f.symm_apply_apply] using (congrArg f.symm he).symm
    change y * e = x.val at hy
    simpa only [map_mul, hs] using congrArg f.symm hy⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv x := Subtype.ext (f.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add f x.val y.val)
  map_smul' c x := Subtype.ext (map_smul f c x.val)

/-- The literal sandwich operator on the original induced space. -/
def sandwichOperator (e a : A) : Module.End K (PrincipalSpace (K := K) e) where
  toFun x := ⟨x.val * (e * a * e), x.val * (e * a), by simp only [
    LinearMap.mulRight_apply, mul_assoc]⟩
  map_add' x y := Subtype.ext (add_mul x.val y.val _)
  map_smul' c x := Subtype.ext (smul_mul_assoc c x.val _)

theorem sandwich_fixed (f : A ≃ₐ[K] A) (e a : A)
    (he : f e = e) (ha : f a = a) : f (e * a * e) = e * a * e := by
  rw [map_mul, map_mul, he, ha]

/-- Equality on the full principal ideal, before simple-component restriction. -/
theorem field_sandwich_commutes (f : A ≃ₐ[K] A) (e a : A)
    (he : f e = e) (ha : f a = a) :
    Commute (onPrincipalSpace f e he).toLinearMap (sandwichOperator e a) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change f (x.val * (e * a * e)) = f x.val * (e * a * e)
  rw [map_mul, sandwich_fixed f e a he ha]

theorem principal_ideal_eq_fixed (e : A) (he : IsIdempotentElem e) (x : A) :
    x ∈ PrincipalSpace (K := K) e ↔ x * e = x := by
  constructor
  · rintro ⟨y, rfl⟩
    change (y * e) * e = y * e
    rw [mul_assoc, he.eq]
  · intro hx
    exact ⟨x, hx⟩

end Algebra

section GroupAlgebra
variable {K G : Type*} [Field K] [Group G] (B : Subgroup G) [Fintype B]

def weightedAverage (theta : B → K) : MonoidAlgebra K G :=
  (Fintype.card B : K)⁻¹ • ∑ b : B, MonoidAlgebra.single (b : G) (theta (b⁻¹))

variable (a : MulAut G) (aB : MulAut B)
  (hB : ∀ b : B, a (b : G) = (aB b : G))
  (theta : B → K) (htheta : ∀ b, theta (aB b) = theta b)

include hB htheta in
/-- The field-fixed inducing character fixes the original weighted sum. -/
theorem weightedAverage_fixed :
    MonoidAlgebra.domCongr K K a (weightedAverage B theta) = weightedAverage B theta := by
  unfold weightedAverage
  rw [map_smul, map_sum]
  congr 1
  apply Fintype.sum_equiv aB.toEquiv
  intro b
  rw [MonoidAlgebra.domCongr_single, hB]
  congr 1
  change theta b⁻¹ = theta (aB b)⁻¹
  rw [← map_inv aB, htheta]

/-- The induced field operator on the literal K[G]e of the manuscript. -/
def fieldOperator :
    PrincipalSpace (K := K) (weightedAverage B theta) ≃ₗ[K]
      PrincipalSpace (K := K) (weightedAverage B theta) :=
  onPrincipalSpace (MonoidAlgebra.domCongr K K a) (weightedAverage B theta)
    (weightedAverage_fixed B a aB hB theta htheta)

/-- Fixed rational normalizer representatives yield actual ambient commutation. -/
theorem fixed_representative_commutes (n : G) (hn : a n = n) :
    Commute (fieldOperator B a aB hB theta htheta).toLinearMap
      (sandwichOperator (weightedAverage B theta) (MonoidAlgebra.single n (1 : K))) := by
  apply field_sandwich_commutes
  simp only [MonoidAlgebra.domCongr_single, hn]

/-- The same conclusion holds for any actual rational normalization. -/
theorem normalized_representative_commutes (n : G) (hn : a n = n) (c : K) :
    Commute (fieldOperator B a aB hB theta htheta).toLinearMap
      (c • sandwichOperator (weightedAverage B theta) (MonoidAlgebra.single n (1 : K))) := by
  change _ * (c • _) = (c • _) * _
  rw [mul_smul_comm, smul_mul_assoc,
    (fixed_representative_commutes B a aB hB theta htheta n hn).eq]

end GroupAlgebra
end Feit.E6AmbientHeckeFieldR44
