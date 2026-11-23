import Feit.CyclotomicMatchedPairs
import Feit.WreathMatchedGeometry
import Feit.WreathMatchedCharacters
import Feit.WreathCoefficientRepresentation

/-!
# Actual cyclotomic matched pairs on full symmetric wreath products

The representations, ordinary normal characters, centralizer scalar and
common coefficient returns are constructed from the original matched pair.
No tensor irreducibility, scalar identity or wreath return is an input.
-/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace Feit.CyclotomicWreathMatchedPair
open PermutationWreathProduct

variable {Ω : Type*} [Group Ω] [Finite Ω] {N H : Subgroup Ω} [N.Normal]
  {θ : OrdinaryIrreducibleCharacter N} {A : Subgroup (MulAut N)}
  (P : CyclotomicMatchedPairData N H θ A) (n : ℕ)

abbrev permutationAction : Equiv.Perm (Fin n) →* Equiv.Perm (Fin n) := MonoidHom.id _
abbrev wreathGroup := PermutationWreathProduct Ω (permutationAction n)
abbrev normalSubgroup := baseSubgroup (rho := permutationAction n) N
abbrev lowerSubgroup := coefficientSubgroup (rho := permutationAction n) H

local instance wreathMatchedNormal : (normalSubgroup (N := N) n).Normal :=
  baseSubgroup_normal (permutationAction n) N

def theta : OrdinaryIrreducibleCharacter (normalSubgroup (N := N) n) :=
  WreathMatchedCharacters.upper (permutationAction n) N θ

def alpha : OrdinaryIrreducibleCharacter
    (normalSubgroup (N := N) n ⊓ lowerSubgroup (H := H) n : Subgroup (wreathGroup (Ω := Ω) n)) :=
  WreathMatchedCharacters.lower (permutationAction n) N H P.alpha

def upper : Representation cyclotomicClosure (wreathGroup (Ω := Ω) n)
    (Fin (Fintype.card (Fin n → Fin P.upperDimension)) → cyclotomicClosure) :=
  WreathTensor.finRepresentation (permutationAction n) P.upper

def lower : Representation cyclotomicClosure (lowerSubgroup (H := H) n)
    (Fin (Fintype.card (Fin n → Fin P.lowerDimension)) → cyclotomicClosure) :=
  (WreathTensor.finRepresentation (permutationAction n) P.lower).comp
    (coefficientSubgroupEquiv (permutationAction n) H).symm.toMonoidHom

theorem upper_affords (x : normalSubgroup (N := N) n) :
    ((upper P n).character (x : wreathGroup (Ω := Ω) n) : ℂ) = (theta (θ := θ) n).character x := by
  have hx : baseEmbedding (rho := permutationAction n) x.val.left = x.val := by
    apply PermutationWreathProduct.ext
    · rfl
    · exact ((mem_baseSubgroup_iff N x.val).mp x.property).1.symm
  change ((WreathTensor.finRepresentation (permutationAction n) P.upper).character x.val : ℂ) = _
  rw [← hx, WreathTensor.finRepresentation_character_base]
  change cyclotomicClosure.subtype (∏ i, P.upper.character (x.val.left i)) = _
  rw [map_prod, theta, WreathMatchedCharacters.upper_character]
  apply Finset.prod_congr rfl
  intro i _
  exact P.upper_affords ((baseSubgroupEquiv (permutationAction n) N).symm x i)

theorem lower_affords
    (x : (normalSubgroup (N := N) n ⊓ lowerSubgroup (H := H) n : Subgroup (wreathGroup (Ω := Ω) n))) :
    ((lower P n).character ⟨x.val, x.property.2⟩ : ℂ) = (alpha P n).character x := by
  let y := (coefficientSubgroupEquiv (permutationAction n) H).symm ⟨x.val, x.property.2⟩
  have hy : baseEmbedding (rho := permutationAction n) y.left = y := by
    apply PermutationWreathProduct.ext
    · rfl
    · exact ((mem_baseSubgroup_iff N x.val).mp x.property.1).1.symm
  change ((WreathTensor.finRepresentation (permutationAction n) P.lower).character y : ℂ) = _
  rw [← hy, WreathTensor.finRepresentation_character_base]
  change cyclotomicClosure.subtype (∏ i, P.lower.character (y.left i)) = _
  rw [map_prod, alpha, WreathMatchedCharacters.lower_character]
  apply Finset.prod_congr rfl
  intro i _
  exact P.lower_affords ((baseIntersectionEquiv (permutationAction n) N H).symm x i)

theorem theta_field (hn : 0 < n) : (theta (θ := θ) n).field = θ.field :=
  WreathMatchedCharacters.upper_field (permutationAction n) N θ hn

theorem alpha_field (hn : 0 < n) : (alpha P n).field = P.alpha.field :=
  WreathMatchedCharacters.lower_field (permutationAction n) N H P.alpha hn

abbrev centralizer := Subgroup.centralizer
  (normalSubgroup (N := N) n : Set (wreathGroup (Ω := Ω) n))

include P in
theorem centralizer_right (d : centralizer (N := N) n) : d.val.right = 1 :=
  centralizer_base_right_eq_one N P.geometry.normal_ne_bot (fun _ _ h => h) d.property

def centralizerCoordinates : centralizer (N := N) n →* (Fin n → Subgroup.centralizer (N : Set Ω)) where
  toFun d i := ⟨d.val.left i, centralizer_base_coordinates d.property i⟩
  map_one' := rfl
  map_mul' d e := by
    funext i
    apply Subtype.ext
    change d.val.left (permutationAction n e.val.right i) * e.val.left i = _
    rw [centralizer_right P n e]
    rfl

/-- The shared scalar is the product of the original centralizer scalars. -/
def scalarCharacter : centralizer (N := N) n →* cyclotomicClosureˣ where
  toFun d := ∏ i, P.scalarCharacter (centralizerCoordinates P n d i)
  map_one' := by simp
  map_mul' d e := by simp [map_mul, Finset.prod_mul_distrib]

theorem upper_scalar (d : centralizer (N := N) n)
    (v : Fin (Fintype.card (Fin n → Fin P.upperDimension)) → cyclotomicClosure) :
    upper P n d.val v = (scalarCharacter P n d : cyclotomicClosure) • v := by
  have hd : baseEmbedding (rho := permutationAction n) d.val.left = d.val := by
    apply PermutationWreathProduct.ext
    · rfl
    · exact (centralizer_right P n d).symm
  change WreathTensor.finRepresentation (permutationAction n) P.upper d.val v = _
  rw [← hd]
  have hs := WreathTensor.finRepresentation_base_scalar (permutationAction n) P.upper
    d.val.left (fun i => (P.scalarCharacter (centralizerCoordinates P n d i) : cyclotomicClosure))
    (fun i => LinearMap.ext (fun w => P.upper_scalar (centralizerCoordinates P n d i) w)) v
  simpa [scalarCharacter] using hs

theorem lower_scalar (d : centralizer (N := N) n)
    (v : Fin (Fintype.card (Fin n → Fin P.lowerDimension)) → cyclotomicClosure) :
    lower P n ⟨d.val, fun i => P.geometry.centralizer_le (centralizer_base_coordinates d.property i)⟩ v =
      (scalarCharacter P n d : cyclotomicClosure) • v := by
  let y : PermutationWreathProduct H (permutationAction n) :=
    (coefficientSubgroupEquiv (permutationAction n) H).symm
      ⟨d.val, fun i => P.geometry.centralizer_le (centralizer_base_coordinates d.property i)⟩
  have hy : baseEmbedding (rho := permutationAction n) y.left = y := by
    apply PermutationWreathProduct.ext
    · rfl
    · exact (centralizer_right P n d).symm
  change WreathTensor.finRepresentation (permutationAction n) P.lower y v = _
  rw [← hy]
  have hs := WreathTensor.finRepresentation_base_scalar (permutationAction n) P.lower
    y.left (fun i => (P.scalarCharacter (centralizerCoordinates P n d i) : cyclotomicClosure))
    (fun i => LinearMap.ext (fun w => P.lower_scalar (centralizerCoordinates P n d i) w)) v
  simpa [scalarCharacter] using hs

/-- A single original quotient return yields both actual wreath matrix returns. -/
theorem coefficient_returns (hn : 0 < n)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hσ : FixesFieldInCyclotomicClosure (alpha P n).field σ) :
    Nonempty (CyclotomicCommonReturn (normalSubgroup (N := N) n)
      (lowerSubgroup (H := H) n) (upper P n) (lower P n) σ) := by
  have hσ₀ : FixesFieldInCyclotomicClosure P.alpha.field σ := by
    rwa [alpha_field P n hn] at hσ
  let Q := P.coefficientReturn σ hσ₀
  let b : Ω →* cyclotomicClosureˣ := Q.returnCharacter.comp (QuotientGroup.mk' N)
  have hb : N ≤ b.ker := by
    intro x hx
    exact Q.return_trivial_on_normal ⟨x, hx⟩
  refine ⟨{
    returnCharacter := WreathTensor.quotientScalarCharacter (permutationAction n) N b hb
      (normalSubgroup (N := N) n) le_rfl
    upperConjugator := CoordinateReturns.finUnit (WreathTensor.tensorReturnMatrix (I := Fin n) Q.upperConjugator)
    lowerConjugator := CoordinateReturns.finUnit (WreathTensor.tensorReturnMatrix (I := Fin n) Q.lowerConjugator)
    upper_return := ?_
    lower_return := ?_
  }⟩
  · intro x
    exact WreathTensor.finRepresentation_return (permutationAction n) P.upper
      σ.toRingEquiv b Q.upperConjugator Q.upper_return x
  · intro x
    exact WreathTensor.finRepresentation_return (permutationAction n) P.lower
      σ.toRingEquiv (b.comp H.subtype) Q.lowerConjugator Q.lower_return
      ((coefficientSubgroupEquiv (permutationAction n) H).symm x)

end Feit.CyclotomicWreathMatchedPair
