import Feit.SL8SignFixedCokernel

/-! The actual diagonal image subgroup inside SL8(K)/{plus or minus I}
is identified, over an algebraically closed field, with the already
constructed integer-character torus. The proof uses their equal kernels
and the proved square-root lifting theorem. This is an A7 matrix quotient
comparison, not an identification with an algebraic E7 maximal torus. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
namespace Feit.E7CoordinateLattice

variable (K : Type*) [Field K]

def diagonalQuotientMap : diagonalSL K →* SL8SignQuotient K :=
  (QuotientGroup.mk' (sl8Signs K)).comp (diagonalSL K).subtype

def diagonalQuotientTorus : Subgroup (SL8SignQuotient K) := (diagonalQuotientMap K).range

def diagonalQuotientProjection : diagonalSL K →* diagonalQuotientTorus K :=
  (diagonalQuotientMap K).rangeRestrict

theorem diagonalQuotient_kernel :
    (diagonalQuotientMap K).ker = (diagonalCharacterMap K).ker := by
  ext g
  change QuotientGroup.mk' (sl8Signs K) g.1 = 1 ↔ diagonalCharacterMap K g = 1
  rw [diagonalCharacterMap_kernel]
  exact QuotientGroup.eq_one_iff g.1

variable [IsAlgClosed K]

theorem algClosed_diagonalCharacterMap_surjective : Function.Surjective (diagonalCharacterMap K) := by
  intro t
  obtain ⟨s, hs⟩ := algClosed_characterPointMap_surjective t.toAdd
  refine ⟨characterDiagonalEquiv K (Multiplicative.ofAdd s), ?_⟩
  change Multiplicative.ofAdd (characterPointMap
    ((characterDiagonalEquiv K).symm (characterDiagonalEquiv K (Multiplicative.ofAdd s))).toAdd) = t
  rw [MulEquiv.symm_apply_apply]
  exact congrArg Multiplicative.ofAdd hs

theorem diagonalQuotient_same_fiber (g h : diagonalSL K) :
    diagonalQuotientMap K g = diagonalQuotientMap K h ↔
      diagonalCharacterMap K g = diagonalCharacterMap K h := by
  calc
    diagonalQuotientMap K g = diagonalQuotientMap K h ↔
        g * h⁻¹ ∈ (diagonalQuotientMap K).ker := by
      simp only [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    _ ↔ g * h⁻¹ ∈ (diagonalCharacterMap K).ker := by rw [diagonalQuotient_kernel]
    _ ↔ diagonalCharacterMap K g = diagonalCharacterMap K h := by
      simp only [MonoidHom.mem_ker, map_mul, map_inv]
      exact @mul_inv_eq_one (Multiplicative (ECharacterTorus K)) _
        (diagonalCharacterMap K g) (diagonalCharacterMap K h)

def diagonalQuotientRepresentative (t : diagonalQuotientTorus K) : diagonalSL K := t.2.choose

@[simp] theorem diagonalQuotientRepresentative_spec (t : diagonalQuotientTorus K) :
    diagonalQuotientMap K (diagonalQuotientRepresentative K t) = t.1 := t.2.choose_spec

def diagonalQuotientCharacterMap : diagonalQuotientTorus K →* Multiplicative (ECharacterTorus K) where
  toFun t := diagonalCharacterMap K (diagonalQuotientRepresentative K t)
  map_one' := by
    rw [← map_one (diagonalCharacterMap K)]
    apply (diagonalQuotient_same_fiber K _ _).mp
    rw [diagonalQuotientRepresentative_spec, map_one]
    rfl
  map_mul' t u := by
    rw [← map_mul]
    apply (diagonalQuotient_same_fiber K _ _).mp
    rw [diagonalQuotientRepresentative_spec, map_mul,
      diagonalQuotientRepresentative_spec, diagonalQuotientRepresentative_spec]
    rfl

@[simp] theorem diagonalQuotientCharacterMap_projection (g : diagonalSL K) :
    diagonalQuotientCharacterMap K (diagonalQuotientProjection K g) =
      diagonalCharacterMap K g := by
  apply (diagonalQuotient_same_fiber K _ _).mp
  exact diagonalQuotientRepresentative_spec K _

theorem diagonalQuotientCharacterMap_injective : Function.Injective (diagonalQuotientCharacterMap K) := by
  intro t u h
  apply Subtype.ext
  rw [← diagonalQuotientRepresentative_spec K t, ← diagonalQuotientRepresentative_spec K u]
  exact (diagonalQuotient_same_fiber K _ _).mpr h

theorem diagonalQuotientCharacterMap_surjective : Function.Surjective (diagonalQuotientCharacterMap K) := by
  intro t
  obtain ⟨g, hg⟩ := algClosed_diagonalCharacterMap_surjective K t
  exact ⟨diagonalQuotientProjection K g, (diagonalQuotientCharacterMap_projection K g).trans hg⟩

def diagonalQuotientCharacterEquiv :
    diagonalQuotientTorus K ≃* Multiplicative (ECharacterTorus K) :=
  MulEquiv.ofBijective (diagonalQuotientCharacterMap K)
    ⟨diagonalQuotientCharacterMap_injective K, diagonalQuotientCharacterMap_surjective K⟩

def diagonalModuloSignsCharacterEquiv :
    diagonalSL K ⧸ (diagonalQuotientMap K).ker ≃* Multiplicative (ECharacterTorus K) :=
  (QuotientGroup.quotientKerEquivRange (diagonalQuotientMap K)).trans
    (diagonalQuotientCharacterEquiv K)

@[simp] theorem diagonalQuotientCharacterEquiv_projection (g : diagonalSL K) :
    diagonalQuotientCharacterEquiv K (diagonalQuotientProjection K g) =
      diagonalCharacterMap K g := diagonalQuotientCharacterMap_projection K g

/-- The resulting genuine torus embedding into the A7 matrix quotient. -/
def characterTorusToSL8Quotient : Multiplicative (ECharacterTorus K) →* SL8SignQuotient K :=
  (diagonalQuotientTorus K).subtype.comp (diagonalQuotientCharacterEquiv K).symm.toMonoidHom

theorem characterTorusToSL8Quotient_injective : Function.Injective (characterTorusToSL8Quotient K) :=
  Subtype.val_injective.comp (diagonalQuotientCharacterEquiv K).symm.injective

@[simp] theorem characterTorusToSL8Quotient_diagonal (g : diagonalSL K) :
    characterTorusToSL8Quotient K (diagonalCharacterMap K g) = diagonalQuotientMap K g := by
  rw [← diagonalQuotientCharacterEquiv_projection K g]
  change ((diagonalQuotientCharacterEquiv K).symm
    (diagonalQuotientCharacterEquiv K (diagonalQuotientProjection K g))).1 = _
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- The transported root annihilator inside the actual diagonal image.
It is not asserted to be the center of an algebraic E7 group. -/
def diagonalQuotientRootAnnihilator : Subgroup (diagonalQuotientTorus K) :=
  (e7RootAnnihilator K).comap (diagonalQuotientCharacterEquiv K).toMonoidHom

theorem diagonalQuotientRootAnnihilator_preimage (g : diagonalSL K) :
    diagonalQuotientProjection K g ∈ diagonalQuotientRootAnnihilator K ↔
      ∃ u : Kˣ, u ^ 4 = 1 ∧
        (g.1 : Matrix (Fin 8) (Fin 8) K) = Matrix.scalar (Fin 8) (u : K) := by
  change diagonalQuotientCharacterEquiv K (diagonalQuotientProjection K g) ∈
    e7RootAnnihilator K ↔ _
  rw [diagonalQuotientCharacterEquiv_projection]
  exact e7RootAnnihilator_matrix_preimage K g

end Feit.E7CoordinateLattice
