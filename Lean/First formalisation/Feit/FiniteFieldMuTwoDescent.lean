import Feit.FiniteFieldCharacterDescent

/-! Literal square-one units descend across a field embedding: each is 1
or -1. This identifies the closure-valued obstruction group with the
actual base-field-valued group, including characteristic two. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7CoordinateLattice

variable {K L : Type*} [Field K] [Field L]

def muTwoFieldMap (f : K →+* L) : muTwoUnits K →* muTwoUnits L where
  toFun u := ⟨Units.map f.toMonoidHom u.1, by
    change (Units.map f.toMonoidHom u.1) ^ 2 = 1
    rw [← map_pow, show u.1 ^ 2 = 1 from u.2, map_one]⟩
  map_one' := by apply Subtype.ext; exact map_one _
  map_mul' u v := by apply Subtype.ext; exact map_mul _ _ _

theorem muTwoFieldMap_injective (f : K →+* L) :
    Function.Injective (muTwoFieldMap f) := by
  intro u v h
  apply Subtype.ext
  apply Units.ext
  apply f.injective
  exact congrArg (fun w : muTwoUnits L => (w.1 : L)) h

theorem muTwoFieldMap_surjective (f : K →+* L) :
    Function.Surjective (muTwoFieldMap f) := by
  intro u
  have hs : (u.1 : L) ^ 2 = 1 :=
    congrArg (fun w : Lˣ => (w : L)) (show u.1 ^ 2 = 1 from u.2)
  rcases sq_eq_one_iff.mp hs with hp | hn
  · refine ⟨⟨1, by change (1 : Kˣ) ^ 2 = 1; exact one_pow 2⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change f 1 = (u.1 : L)
    rw [map_one]
    exact hp.symm
  · refine ⟨⟨-1, by change (-1 : Kˣ) ^ 2 = 1; ext; simp⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change f (-1) = (u.1 : L)
    rw [map_neg, map_one]
    exact hn.symm

def muTwoFieldEquiv (f : K →+* L) : muTwoUnits K ≃* muTwoUnits L :=
  MulEquiv.ofBijective (muTwoFieldMap f)
    ⟨muTwoFieldMap_injective f, muTwoFieldMap_surjective f⟩

@[simp] theorem muTwoFieldEquiv_apply (f : K →+* L) (u : muTwoUnits K) :
    (muTwoFieldEquiv f u).1 = Units.map f.toMonoidHom u.1 := rfl

variable (k : Type*) [Field k]

def closureKernelMuTwoDescentEquiv :
    (characterPointMap (A := Additive (AlgebraicClosure k)ˣ)).ker ≃+
      Additive (muTwoUnits k) :=
  (kernelMuTwoEquiv (AlgebraicClosure k)).trans
    (muTwoFieldEquiv (algebraMap k (AlgebraicClosure k))).symm.toAdditive

end Feit.E7CoordinateLattice
