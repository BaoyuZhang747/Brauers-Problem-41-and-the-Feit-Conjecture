import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Fintype.Card

/-! Automorphisms of a finite direct power of a nonabelian finite simple group permute its factors. -/
noncomputable section
namespace Feit.SimpleProductAutomorphisms

variable {S I : Type*} [Group S] [Finite S] [IsSimpleGroup S]
  [DecidableEq I] [Finite I]
  (hna : ∃ x y : S, x * y ≠ y * x)

include hna in
/-- Nonabelian simplicity forces the literal group center to be trivial. -/
theorem center_eq_bot : Subgroup.center S = ⊥ := by
  rcases (inferInstance : (Subgroup.center S).Normal).eq_bot_or_eq_top with h | h
  · exact h
  · obtain ⟨x,y,hxy⟩ := hna
    have hx : x ∈ Subgroup.center S := by rw [h]; trivial
    exact False.elim (hxy (Subgroup.mem_center_iff.mp hx y).symm)

/-- A nontrivial component homomorphism is an actual automorphism by finiteness and simplicity. -/
theorem bijective_of_nontrivial (f : S →* S) (hf : ∃ s, f s ≠ 1) : Function.Bijective f := by
  have hinj : Function.Injective f := by
    rcases (inferInstance : f.ker.Normal).eq_bot_or_eq_top with h | h
    · exact f.ker_eq_bot_iff.mp h
    · obtain ⟨s,hs⟩ := hf
      have hm : s ∈ f.ker := by rw [h]; trivial
      exact False.elim (hs hm)
  exact ⟨hinj, Finite.surjective_of_injective hinj⟩

/-- The literal component map from factor i to output coordinate j. -/
def component (a : MulAut (I → S)) (i j : I) : S →* S :=
  (Pi.evalMonoidHom (fun _ : I => S) j).comp
    (a.toMonoidHom.comp (MonoidHom.mulSingle (fun _ : I => S) i))

@[simp] theorem component_apply (a : MulAut (I → S)) (i j : I) (s : S) :
    component a i j s = a (Pi.mulSingle i s) j := rfl

theorem exists_bijective_component (a : MulAut (I → S)) (i : I) :
    ∃ j, Function.Bijective (component a i j) := by
  obtain ⟨s,hs⟩ := exists_ne (1 : S)
  have hn : a (Pi.mulSingle i s) ≠ 1 := by
    intro h
    have he : Pi.mulSingle i s = (1 : I → S) := a.injective (h.trans (map_one a).symm)
    exact hs (by simpa using congrFun he i)
  have hex : ∃ j, a (Pi.mulSingle i s) j ≠ 1 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨j,hj⟩ := hex
  exact ⟨j, bijective_of_nontrivial (component a i j) ⟨s,hj⟩⟩

include hna in
/-- A surjective component forces the whole output coordinate to depend only on that input. -/
theorem coordinate_eq_of_surjective (a : MulAut (I → S)) (i j : I)
    (hsurj : Function.Surjective (component a i j)) (x : I → S) :
    a x j = component a i j (x i) := by
  let r : I → S := (Pi.mulSingle i (x i))⁻¹ * x
  have hr : r i = 1 := by simp [r]
  have hcomm (s : S) : Pi.mulSingle i s * r = r * Pi.mulSingle i s := by
    funext k
    by_cases hk : k = i
    · subst k; simp [hr]
    · simp [Pi.mulSingle_eq_of_ne hk]
  have hcentral : a r j ∈ Subgroup.center S := by
    apply Subgroup.mem_center_iff.mpr
    intro s
    obtain ⟨t,rfl⟩ := hsurj s
    have h := congrArg (fun y : I → S => y j) (congrArg a (hcomm t))
    simpa only [map_mul, Pi.mul_apply, component_apply] using h
  have har : a r j = 1 := by
    have h := hcentral
    rw [center_eq_bot hna] at h
    exact h
  have hxr : x = Pi.mulSingle i (x i) * r := by simp [r]
  have hmap := congrArg (fun y : I → S => a y j) hxr
  simpa only [map_mul, Pi.mul_apply, har, mul_one, component_apply] using hmap

/-- The image coordinate is chosen from a proved existence theorem, not supplied as input. -/
def coordinate (a : MulAut (I → S)) (i : I) : I :=
  (exists_bijective_component a i).choose

theorem component_bijective (a : MulAut (I → S)) (i : I) :
    Function.Bijective (component a i (coordinate a i)) :=
  (exists_bijective_component a i).choose_spec

include hna in
theorem coordinate_apply (a : MulAut (I → S)) (x : I → S) (i : I) :
    a x (coordinate a i) = component a i (coordinate a i) (x i) :=
  coordinate_eq_of_surjective hna a i _ (component_bijective a i).2 x

include hna in
theorem coordinate_injective (a : MulAut (I → S)) : Function.Injective (coordinate a) := by
  intro i k hik
  by_contra hne
  obtain ⟨s,hs⟩ := exists_ne (1 : S)
  have h := coordinate_apply hna a (Pi.mulSingle k s) i
  have he : component a k (coordinate a k) s = 1 := by
    simpa only [hik, Pi.mulSingle_eq_of_ne hne, map_one, component_apply] using h
  exact hs ((component_bijective a k).1 (he.trans (map_one _).symm))

/-- The actual permutation of the factors. -/
def permutation (a : MulAut (I → S)) : Equiv.Perm I :=
  Equiv.ofBijective (coordinate a)
    ⟨coordinate_injective hna a, Finite.surjective_of_injective (coordinate_injective hna a)⟩

/-- The actual automorphism on the input factor, before moving it to the image coordinate. -/
def componentAut (a : MulAut (I → S)) (i : I) : MulAut S :=
  MulEquiv.ofBijective (component a i (coordinate a i)) (component_bijective a i)

@[simp] theorem componentAut_apply (a : MulAut (I → S)) (i : I) (s : S) :
    componentAut a i s = component a i (coordinate a i) s := rfl

theorem permutation_apply (a : MulAut (I → S)) (x : I → S) (i : I) :
    a x (permutation hna a i) = componentAut a i (x i) := coordinate_apply hna a x i

/-- Each coordinate subgroup is mapped to exactly the permuted coordinate subgroup. -/
theorem map_mulSingle (a : MulAut (I → S)) (i : I) (s : S) :
    a (Pi.mulSingle i s) = Pi.mulSingle (permutation hna a i) (componentAut a i s) := by
  funext j
  obtain ⟨k,rfl⟩ := (permutation hna a).surjective j
  rw [permutation_apply hna]
  by_cases hk : k = i
  · subst k; simp
  · have hki : permutation hna a k ≠ permutation hna a i := (permutation hna a).injective.ne hk
    simp [Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne hki]

end Feit.SimpleProductAutomorphisms
