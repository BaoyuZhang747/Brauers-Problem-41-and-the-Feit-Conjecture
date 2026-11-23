import Feit.A7CharacterUnitTorus

/-! The units-valued A7 character-lattice point functor is isomorphic to the
literal diagonal determinant-one subgroup of SL8. Under this actual matrix
identification the checked character-restriction point kernel is exactly
the scalar matrices I and -I. There is no algebraic E7 realization here. -/

noncomputable section
namespace Feit.E7CoordinateLattice
open Matrix
open scoped BigOperators

variable (K : Type*) [Field K]

instance finEightCardEven : Fact (Even (Fintype.card (Fin 8))) := ⟨by decide⟩

def diagonalSLHom : determinantOneUnits K →* SpecialLinearGroup (Fin 8) K where
  toFun u := ⟨diagonal (fun i => (u.1 i : K)), by
    rw [det_diagonal]
    have h : (∏ i : Fin 8, u.1 i) = 1 := u.2
    simpa using congrArg (fun x : Kˣ => (x : K)) h⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' u v := by
    apply Subtype.ext
    change diagonal (fun i => ((u.1 i * v.1 i : Kˣ) : K)) =
      diagonal (fun i => (u.1 i : K)) * diagonal (fun i => (v.1 i : K))
    rw [diagonal_mul_diagonal]
    rfl

theorem diagonalSLHom_injective : Function.Injective (diagonalSLHom K) := by
  intro u v h
  apply Subtype.ext
  funext i
  apply Units.ext
  have hi := congrArg (fun g : SpecialLinearGroup (Fin 8) K => g i i) h
  change diagonal (fun j => (u.1 j : K)) i i =
    diagonal (fun j => (v.1 j : K)) i i at hi
  simpa only [diagonal_apply_eq] using hi

/-- An actual subgroup of the matrix special linear group. -/
def diagonalSL : Subgroup (SpecialLinearGroup (Fin 8) K) := (diagonalSLHom K).range

theorem mem_diagonalSL_iff (g : SpecialLinearGroup (Fin 8) K) :
    g ∈ diagonalSL K ↔ ∀ i j : Fin 8, i ≠ j → g i j = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ i j hij
    exact diagonal_apply_ne _ hij
  · intro hg
    have he : (g : Matrix (Fin 8) (Fin 8) K) = diagonal (fun i => g i i) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp
      · simp [diagonal_apply_ne _ hij, hg i j hij]
    have hd : det (diagonal (fun i => g i i)) = 1 := by rw [← he]; exact g.2
    let u : Fin 8 → Kˣ := fun i =>
      Units.mk0 (g i i) (SpecialLinearGroup.diagonal_neZero _ hd i)
    have hu : ∏ i : Fin 8, u i = 1 := by
      apply Units.ext
      simpa [u, det_diagonal] using hd
    refine ⟨⟨u, hu⟩, ?_⟩
    apply Subtype.ext
    exact he.symm

def unitsDiagonalEquiv : determinantOneUnits K ≃* diagonalSL K :=
  MulEquiv.ofBijective (diagonalSLHom K).rangeRestrict
    ⟨fun _ _ h => diagonalSLHom_injective K (congrArg Subtype.val h),
      (diagonalSLHom K).rangeRestrict_surjective⟩

def characterDiagonalEquiv :
    Multiplicative (ACharacterTorus K) ≃* diagonalSL K :=
  (characterUnitsEquiv K).trans (unitsDiagonalEquiv K)

theorem characterDiagonalEquiv_matrix (t : Multiplicative (ACharacterTorus K)) :
    ((characterDiagonalEquiv K t).1 : Matrix (Fin 8) (Fin 8) K) =
      diagonal (fun i => ((t.toAdd (coordinateCharacter i)).toMul : K)) := rfl

theorem characterDiagonalEquiv_sign :
    (characterDiagonalEquiv K (Multiplicative.ofAdd (signCharacterPoint K))).1 =
      (-1 : SpecialLinearGroup (Fin 8) K) := by
  apply SpecialLinearGroup.ext
  intro i j
  change diagonal (fun k => ((signCharacterPoint K (coordinateCharacter k)).toMul : K)) i j =
    -(1 : Matrix (Fin 8) (Fin 8) K) i j
  simp only [signCharacterPoint_coordinate, toMul_ofMul]
  by_cases hij : i = j <;> simp [diagonal_apply, Matrix.one_apply, hij]

/-- The proved character point map, transported to the actual diagonal SL8 subgroup. -/
def diagonalCharacterMap : diagonalSL K →* Multiplicative (ECharacterTorus K) :=
  (characterPointMap (A := Additive Kˣ)).toMultiplicative.comp
    (characterDiagonalEquiv K).symm.toMonoidHom

theorem diagonalCharacterMap_kernel (g : diagonalSL K) :
    diagonalCharacterMap K g = 1 ↔
      g.1 = 1 ∨ g.1 = (-1 : SpecialLinearGroup (Fin 8) K) := by
  change characterPointMap ((characterDiagonalEquiv K).symm g).toAdd = 0 ↔ _
  rw [field_point_kernel_iff]
  constructor
  · rintro (h | h)
    · left
      have he : (characterDiagonalEquiv K).symm g = 1 :=
        Multiplicative.toAdd.injective h
      have hg : g = 1 := by
        apply (characterDiagonalEquiv K).symm.injective
        simpa using he
      exact congrArg Subtype.val hg
    · right
      have he : (characterDiagonalEquiv K).symm g =
          Multiplicative.ofAdd (signCharacterPoint K) := Multiplicative.toAdd.injective h
      have hg := congrArg (characterDiagonalEquiv K) he
      rw [MulEquiv.apply_symm_apply] at hg
      exact (congrArg Subtype.val hg).trans (characterDiagonalEquiv_sign K)
  · rintro (h | h)
    · left
      have hg : g = 1 := Subtype.ext h
      rw [hg, map_one]
      rfl
    · right
      have hg : g = characterDiagonalEquiv K
          (Multiplicative.ofAdd (signCharacterPoint K)) := by
        apply Subtype.ext
        exact h.trans (characterDiagonalEquiv_sign K).symm
      rw [hg, MulEquiv.symm_apply_apply]
      rfl

end Feit.E7CoordinateLattice
