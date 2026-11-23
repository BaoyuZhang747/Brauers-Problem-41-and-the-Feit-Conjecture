import Feit.SL8DiagonalQuotientCharacter

/-! Coefficient-field and Frobenius compatibility of the actual A7
quotient diagonal-torus bridge, with the resulting embedding on genuine
fixed-point groups. All maps are induced by actual matrix/units maps. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7CoordinateLattice

variable {K L : Type*} [Field K] [Field L]

def sl8SignQuotientFieldMap (f : K →+* L) : SL8SignQuotient K →* SL8SignQuotient L :=
  QuotientGroup.map (sl8Signs K) (sl8Signs L) (Matrix.SpecialLinearGroup.map f) (by
    intro g hg
    change Matrix.SpecialLinearGroup.map f g ∈ sl8Signs L
    rcases hg with rfl | rfl
    · exact Or.inl (map_one _)
    · exact Or.inr (sl8FieldMap_neg_one f))

@[simp] theorem sl8SignQuotientFieldMap_projection (f : K →+* L)
    (g : Matrix.SpecialLinearGroup (Fin 8) K) :
    sl8SignQuotientFieldMap f (QuotientGroup.mk' (sl8Signs K) g) =
      QuotientGroup.mk' (sl8Signs L) (Matrix.SpecialLinearGroup.map f g) := rfl

def diagonalQuotientFieldMap (f : K →+* L) : diagonalQuotientTorus K →*
    diagonalQuotientTorus L where
  toFun t := ⟨sl8SignQuotientFieldMap f t.1, by
    obtain ⟨g, hg⟩ := t.2
    refine ⟨diagonalFieldMap f g, ?_⟩
    rw [← hg]
    rfl⟩
  map_one' := by apply Subtype.ext; exact map_one (sl8SignQuotientFieldMap f)
  map_mul' t u := by apply Subtype.ext; exact map_mul (sl8SignQuotientFieldMap f) t.1 u.1

@[simp] theorem diagonalQuotientFieldMap_projection (f : K →+* L) (g : diagonalSL K) :
    diagonalQuotientFieldMap f (diagonalQuotientProjection K g) =
      diagonalQuotientProjection L (diagonalFieldMap f g) := rfl

variable [IsAlgClosed K] [IsAlgClosed L]

theorem diagonalQuotientCharacterEquiv_natural (f : K →+* L) (t : diagonalQuotientTorus K) :
    diagonalQuotientCharacterEquiv L (diagonalQuotientFieldMap f t) =
      Multiplicative.ofAdd (fieldPointMap f (diagonalQuotientCharacterEquiv K t).toAdd) := by
  obtain ⟨g, hg⟩ := t.2
  have ht : t = diagonalQuotientProjection K g := Subtype.ext hg.symm
  rw [ht, diagonalQuotientFieldMap_projection, diagonalQuotientCharacterEquiv_projection,
    diagonalQuotientCharacterEquiv_projection]
  exact diagonalCharacterMap_natural f g

theorem characterTorusToSL8Quotient_natural (f : K →+* L)
    (t : Multiplicative (ECharacterTorus K)) :
    sl8SignQuotientFieldMap f (characterTorusToSL8Quotient K t) =
      characterTorusToSL8Quotient L (Multiplicative.ofAdd (fieldPointMap f t.toAdd)) := by
  obtain ⟨g, rfl⟩ := algClosed_diagonalCharacterMap_surjective K t
  rw [characterTorusToSL8Quotient_diagonal, ← diagonalCharacterMap_natural,
    characterTorusToSL8Quotient_diagonal]
  rfl

theorem diagonalQuotientRootAnnihilator_natural (f : K →+* L)
    (t : diagonalQuotientTorus K) :
    diagonalQuotientFieldMap f t ∈ diagonalQuotientRootAnnihilator L ↔
      t ∈ diagonalQuotientRootAnnihilator K := by
  change diagonalQuotientCharacterEquiv L (diagonalQuotientFieldMap f t) ∈
    e7RootAnnihilator L ↔ diagonalQuotientCharacterEquiv K t ∈ e7RootAnnihilator K
  rw [diagonalQuotientCharacterEquiv_natural]
  exact rootAnnihilator_fieldMap_iff f _

variable (k : Type*) [Field k] [Fintype k]

theorem sl8SignQuotientFieldMap_frobenius :
    sl8SignQuotientFieldMap (finiteFieldClosureFrobenius k) = sl8QuotientFrobenius k := rfl

def fixedCharacterTorusToSL8Quotient :
    Multiplicative (characterFixedPoints (finiteFieldClosureFrobenius k) ECharacter) →*
      sl8QuotientFixed k where
  toFun t := ⟨characterTorusToSL8Quotient (AlgebraicClosure k) (Multiplicative.ofAdd t.toAdd.1), by
    have h := characterTorusToSL8Quotient_natural (finiteFieldClosureFrobenius k)
      (Multiplicative.ofAdd t.toAdd.1)
    rw [sl8SignQuotientFieldMap_frobenius] at h
    change sl8QuotientFrobenius k
      (characterTorusToSL8Quotient (AlgebraicClosure k) (Multiplicative.ofAdd t.toAdd.1)) =
        characterTorusToSL8Quotient (AlgebraicClosure k)
          (Multiplicative.ofAdd (fieldPointMap (finiteFieldClosureFrobenius k) t.toAdd.1)) at h
    rw [show fieldPointMap (finiteFieldClosureFrobenius k) t.toAdd.1 = t.toAdd.1 from t.toAdd.2] at h
    exact h⟩
  map_one' := by apply Subtype.ext; exact map_one (characterTorusToSL8Quotient (AlgebraicClosure k))
  map_mul' t u := by
    apply Subtype.ext
    exact map_mul (characterTorusToSL8Quotient (AlgebraicClosure k))
      (Multiplicative.ofAdd t.toAdd.1) (Multiplicative.ofAdd u.toAdd.1)

theorem fixedCharacterTorusToSL8Quotient_injective :
    Function.Injective (fixedCharacterTorusToSL8Quotient k) := by
  intro s t h
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  apply Multiplicative.ofAdd.injective
  exact characterTorusToSL8Quotient_injective (AlgebraicClosure k)
    (congrArg (fun q : sl8QuotientFixed k => q.1) h)

end Feit.E7CoordinateLattice
