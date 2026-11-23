import Feit.E6AmbientHeckeFieldR44

/-! Actual permutation operators on the original space K[G]e in E6 Step 2.
Their orders, commutation and covariance with the literal left G action
are deduced from the corresponding group automorphisms. The original Borel
and inducing-character stability supply fixedness of e via the parent file.
No constituent identification or Hecke presentation is asserted here. -/
noncomputable section
namespace Feit.E6AmbientPermutationActionsR44
open E6AmbientHeckeFieldR44

section Algebra
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

def leftOperator (e a : A) : Module.End K (PrincipalSpace (K := K) e) where
  toFun x := ⟨a * x.val, by
    obtain ⟨y, hy⟩ := x.property
    refine ⟨a * y, ?_⟩
    change (a * y) * e = a * x.val
    change y * e = x.val at hy
    rw [mul_assoc, hy]⟩
  map_add' x y := Subtype.ext (mul_add a x.val y.val)
  map_smul' c x := Subtype.ext (mul_smul_comm c a x.val)

theorem permutation_pow_apply (f : A ≃ₐ[K] A) (e : A) (he : f e = e)
    (n : ℕ) (x : PrincipalSpace (K := K) e) :
    (((onPrincipalSpace f e he) ^ n) x : A) = (f ^ n) x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change f (((onPrincipalSpace f e he) ^ n) x : A) = f ((f ^ n) x.val)
    exact congrArg f ih

theorem permutation_order (f : A ≃ₐ[K] A) (e : A) (he : f e = e)
    (n : ℕ) (hn : f ^ n = 1) : (onPrincipalSpace f e he) ^ n = 1 := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  rw [permutation_pow_apply, hn]
  rfl

theorem permutation_commute (f g : A ≃ₐ[K] A) (e : A)
    (hf : f e = e) (hg : g e = e) (hfg : Commute f g) :
    Commute (onPrincipalSpace f e hf) (onPrincipalSpace g e hg) := by
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun h : A ≃ₐ[K] A => h x.val) hfg.eq

theorem permutation_left_covariance (f : A ≃ₐ[K] A) (e : A) (he : f e = e)
    (a : A) (x : PrincipalSpace (K := K) e) :
    onPrincipalSpace f e he (leftOperator e a x) =
      leftOperator e (f a) (onPrincipalSpace f e he x) := by
  apply Subtype.ext
  exact map_mul f a x.val
end Algebra

section GroupAlgebra
variable {K G : Type*} [Field K] [Group G] (e : MonoidAlgebra K G)

/-- The literal left group action on K[G]e. -/
def originalRepresentation : Representation K G (PrincipalSpace (K := K) e) where
  toFun g := leftOperator e (MonoidAlgebra.single g (1 : K))
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change MonoidAlgebra.single 1 (1 : K) * x.val = x.val
    rw [← MonoidAlgebra.one_def, one_mul]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change MonoidAlgebra.single (g * h) (1 : K) * x.val =
      MonoidAlgebra.single g 1 * (MonoidAlgebra.single h 1 * x.val)
    rw [← mul_assoc, MonoidAlgebra.single_mul_single, one_mul]

variable (a b : MulAut G)
  (ha : MonoidAlgebra.domCongr K K a e = e)
  (hb : MonoidAlgebra.domCongr K K b e = e)

theorem original_permutation_order (n : ℕ) (hn : a ^ n = 1) :
    (onPrincipalSpace (MonoidAlgebra.domCongr K K a) e ha) ^ n = 1 := by
  apply permutation_order
  change (MonoidAlgebra.domCongrAut (R := K) (A := K) a) ^ n = 1
  rw [← map_pow, hn, map_one]

theorem original_permutations_commute (hab : Commute a b) :
    Commute (onPrincipalSpace (MonoidAlgebra.domCongr K K a) e ha)
      (onPrincipalSpace (MonoidAlgebra.domCongr K K b) e hb) := by
  apply permutation_commute
  exact hab.map (MonoidAlgebra.domCongrAut (R := K) (A := K))

theorem original_covariance (g : G) (x : PrincipalSpace (K := K) e) :
    onPrincipalSpace (MonoidAlgebra.domCongr K K a) e ha
      (originalRepresentation e g x) =
    originalRepresentation e (a g)
      (onPrincipalSpace (MonoidAlgebra.domCongr K K a) e ha x) := by
  change onPrincipalSpace (MonoidAlgebra.domCongr K K a) e ha
    (leftOperator e (MonoidAlgebra.single g (1 : K)) x) =
    leftOperator e (MonoidAlgebra.single (a g) (1 : K))
      (onPrincipalSpace (MonoidAlgebra.domCongr K K a) e ha x)
  simpa only [MonoidAlgebra.domCongr_single] using
    permutation_left_covariance (MonoidAlgebra.domCongr K K a) e ha
      (MonoidAlgebra.single g (1 : K)) x

end GroupAlgebra
end Feit.E6AmbientPermutationActionsR44
