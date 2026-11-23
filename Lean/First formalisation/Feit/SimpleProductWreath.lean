import Feit.SimpleProductAutomorphisms
import Feit.WreathProduct

/-! The derived simple-product coordinate action is an injective homomorphism into the actual wreath group. -/
noncomputable section
namespace Feit.SimpleProductAutomorphisms

variable {S I : Type*} [Group S] [Finite S] [IsSimpleGroup S]
  [DecidableEq I] [Finite I]
  (hna : ∃ x y : S, x * y ≠ y * x)

private theorem single_index_eq {i j : I} {s t : S} (hs : s ≠ 1)
    (h : (Pi.mulSingle i s : I → S) = Pi.mulSingle j t) : i = j := by
  by_contra hij
  have he := congrFun h i
  simp only [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij] at he
  exact hs he

@[simp] theorem permutation_one : permutation (I := I) hna 1 = 1 := by
  ext i
  obtain ⟨s,hs⟩ := exists_ne (1 : S)
  have h := map_mulSingle hna (1 : MulAut (I → S)) i s
  exact (single_index_eq hs h).symm

@[simp] theorem permutation_mul (a b : MulAut (I → S)) :
    permutation hna (a * b) = permutation hna a * permutation hna b := by
  ext i
  obtain ⟨s,hs⟩ := exists_ne (1 : S)
  have h := map_mulSingle hna (a * b) i s
  change a (b (Pi.mulSingle i s)) = _ at h
  rw [map_mulSingle hna b, map_mulSingle hna a] at h
  have hn : componentAut a (permutation hna b i) (componentAut b i s) ≠ 1 := by
    intro he
    have h1 : componentAut b i s = 1 := (componentAut a _).injective (he.trans (map_one _).symm)
    exact hs ((componentAut b i).injective (h1.trans (map_one _).symm))
  exact (single_index_eq hn h).symm

include hna in
@[simp] theorem componentAut_one (i : I) : componentAut (1 : MulAut (I → S)) i = 1 := by
  ext s
  have h := permutation_apply hna (1 : MulAut (I → S)) (Pi.mulSingle i s) i
  rw [permutation_one] at h
  simpa using h.symm

@[simp] theorem componentAut_mul (a b : MulAut (I → S)) (i : I) :
    componentAut (a * b) i = componentAut a (permutation hna b i) * componentAut b i := by
  ext s
  have h := permutation_apply hna (a * b) (Pi.mulSingle i s) i
  rw [permutation_mul] at h
  change a (b (Pi.mulSingle i s)) (permutation hna a (permutation hna b i)) = _ at h
  rw [permutation_apply hna a, permutation_apply hna b] at h
  simpa using h.symm

/-- The actual coordinate permutation is a homomorphism on the full automorphism group. -/
def permutationHom : MulAut (I → S) →* Equiv.Perm I where
  toFun := permutation hna
  map_one' := permutation_one hna
  map_mul' := permutation_mul hna

/-- The wreath components are actual factor automorphisms, with the existing right-action convention. -/
def wreathHom : MulAut (I → S) →* PermutationWreathProduct (MulAut S) (MonoidHom.id (Equiv.Perm I)) where
  toFun a := ⟨componentAut a, permutation hna a⟩
  map_one' := by
    apply PermutationWreathProduct.ext
    · funext i; exact componentAut_one hna i
    · exact permutation_one hna
  map_mul' a b := by
    apply PermutationWreathProduct.ext
    · funext i; exact componentAut_mul hna a b i
    · exact permutation_mul hna a b

@[simp] theorem wreathHom_right (a : MulAut (I → S)) : (wreathHom hna a).right = permutation hna a := rfl
@[simp] theorem wreathHom_left (a : MulAut (I → S)) (i : I) : (wreathHom hna a).left i = componentAut a i := rfl

/-- No automorphism is lost: its actual action is recovered from the coordinate data. -/
theorem wreathHom_injective : Function.Injective (wreathHom (I := I) hna) := by
  intro a b hab
  have hp : permutation hna a = permutation hna b := congrArg PermutationWreathProduct.right hab
  have hc : componentAut a = componentAut b := congrArg PermutationWreathProduct.left hab
  ext x j
  obtain ⟨i,rfl⟩ := (permutation hna a).surjective j
  rw [permutation_apply hna a, hp, permutation_apply hna b, hc]

/-- Literal coordinate action of the wreath encoding. -/
theorem wreathHom_action (a : MulAut (I → S)) (x : I → S) (j : I) :
    a x j = (wreathHom hna a).left ((wreathHom hna a).right.symm j)
      (x ((wreathHom hna a).right.symm j)) := by
  simpa using permutation_apply hna a x ((permutation hna a).symm j)

end Feit.SimpleProductAutomorphisms
