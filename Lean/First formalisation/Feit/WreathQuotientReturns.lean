import Feit.WreathMatrixReturns
import Feit.ComponentQuotientDescent
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Actual quotient returns and coefficient-compatible finite coordinates

Quotient operators are constructed by the proved surjective descent API.
Their return equations follow on representatives. The lower quotient map and
the shared scalar pullback are actual homomorphisms. Finite coordinate changes
use only an index permutation, so they commute with every coefficient map.
-/

noncomputable section
namespace Feit.CoordinateReturns

variable {K G H J κ ι : Type*} [Field K] [Group G] [Group H] [Group J]
  [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- Matrix returns survive the existing actual representation descent. -/
theorem descend_return (f : G →* H) (hf : Function.Surjective f)
    (R : Representation K G (κ → K)) (hR : f.ker ≤ R.ker)
    (σ : K ≃+* K) (b : H →* Kˣ) (T : (Matrix κ κ K)ˣ)
    (hT : ∀ g, (T : Matrix κ κ K) * (LinearMap.toMatrix' (R g)).map σ =
      (b (f g) : K) • LinearMap.toMatrix' (R g) * (T : Matrix κ κ K)) (h : H) :
    (T : Matrix κ κ K) * (LinearMap.toMatrix'
      (RepresentationSurjectiveDescent.descend f hf R hR h)).map σ =
      (b h : K) • LinearMap.toMatrix'
        (RepresentationSurjectiveDescent.descend f hf R hR h) * (T : Matrix κ κ K) := by
  obtain ⟨g, rfl⟩ := hf h
  rw [RepresentationSurjectiveDescent.descend_apply]
  exact hT g

/-- Quotient representation on the original coordinate space. -/
def quotientRepresentation (W : Subgroup G) [W.Normal]
    (R : Representation K G (κ → K)) (hR : W ≤ R.ker) :
    Representation K (G ⧸ W) (κ → K) :=
  RepresentationSurjectiveDescent.descend (QuotientGroup.mk' W)
    (QuotientGroup.mk'_surjective W) R (by simpa using hR)

omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem quotientRepresentation_mk (W : Subgroup G) [W.Normal]
    (R : Representation K G (κ → K)) (hR : W ≤ R.ker) (g : G) :
    quotientRepresentation W R hR (QuotientGroup.mk' W g) = R g :=
  RepresentationSurjectiveDescent.descend_apply _ _ _ _ g

/-- Return on a quotient is proved from the upstairs equation, not assumed. -/
theorem quotient_return (W : Subgroup G) [W.Normal]
    (R : Representation K G (κ → K)) (hR : W ≤ R.ker)
    (σ : K ≃+* K) (b : G →* Kˣ) (hb : W ≤ b.ker) (T : (Matrix κ κ K)ˣ)
    (hT : ∀ g, (T : Matrix κ κ K) * (LinearMap.toMatrix' (R g)).map σ =
      (b g : K) • LinearMap.toMatrix' (R g) * (T : Matrix κ κ K)) (q : G ⧸ W) :
    (T : Matrix κ κ K) * (LinearMap.toMatrix' (quotientRepresentation W R hR q)).map σ =
      (QuotientGroup.lift W b hb q : K) •
        LinearMap.toMatrix' (quotientRepresentation W R hR q) * (T : Matrix κ κ K) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W q
  rw [quotientRepresentation_mk]
  exact hT g

/-- The actual lower-to-upper quotient map, with explicit kernel coherence. -/
def quotientMap (j : H →* G) (Z : Subgroup H) [Z.Normal]
    (W : Subgroup G) [W.Normal] (hZW : Z ≤ W.comap j) : H ⧸ Z →* G ⧸ W :=
  QuotientGroup.map Z W j hZW

@[simp] theorem quotientMap_mk (j : H →* G) (Z : Subgroup H) [Z.Normal]
    (W : Subgroup G) [W.Normal] (hZW : Z ≤ W.comap j) (h : H) :
    quotientMap j Z W hZW (QuotientGroup.mk' Z h) = QuotientGroup.mk' W (j h) := rfl

/-- Killing the upper kernel also kills the coherent lower kernel. -/
theorem lower_scalar_kernel (j : H →* G) (Z : Subgroup H)
    (W : Subgroup G) (hZW : Z ≤ W.comap j)
    (b : G →* Kˣ) (hb : W ≤ b.ker) : Z ≤ (b.comp j).ker := by
  intro h hh
  exact hb (hZW hh)

/-- The lower quotient scalar is literally the pullback of the upper one. -/
theorem quotient_scalar_pullback (j : H →* G) (Z : Subgroup H) [Z.Normal]
    (W : Subgroup G) [W.Normal] (hZW : Z ≤ W.comap j)
    (b : G →* Kˣ) (hb : W ≤ b.ker) :
    (QuotientGroup.lift W b hb).comp (quotientMap j Z W hZW) =
      QuotientGroup.lift Z (b.comp j) (lower_scalar_kernel j Z W hZW b hb) := by
  apply MonoidHom.ext
  intro q
  obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective Z q
  rfl

/-- Both descended coordinate systems return with one quotient character,
pulled back along the constructed lower quotient map. -/
theorem paired_quotient_return (j : H →* G) (Z : Subgroup H) [Z.Normal]
    (W : Subgroup G) [W.Normal] (hZW : Z ≤ W.comap j)
    (R : Representation K G (κ → K)) (S : Representation K H (ι → K))
    (hR : W ≤ R.ker) (hS : Z ≤ S.ker)
    (σ : K ≃+* K) (b : G →* Kˣ) (hb : W ≤ b.ker)
    (T : (Matrix κ κ K)ˣ) (U : (Matrix ι ι K)ˣ)
    (hT : ∀ g, (T : Matrix κ κ K) * (LinearMap.toMatrix' (R g)).map σ =
      (b g : K) • LinearMap.toMatrix' (R g) * (T : Matrix κ κ K))
    (hU : ∀ h, (U : Matrix ι ι K) * (LinearMap.toMatrix' (S h)).map σ =
      (b (j h) : K) • LinearMap.toMatrix' (S h) * (U : Matrix ι ι K)) :
    (∀ q, (T : Matrix κ κ K) *
        (LinearMap.toMatrix' (quotientRepresentation W R hR q)).map σ =
      (QuotientGroup.lift W b hb q : K) •
        LinearMap.toMatrix' (quotientRepresentation W R hR q) * (T : Matrix κ κ K)) ∧
    (∀ q, (U : Matrix ι ι K) *
        (LinearMap.toMatrix' (quotientRepresentation Z S hS q)).map σ =
      (QuotientGroup.lift W b hb (quotientMap j Z W hZW q) : K) •
        LinearMap.toMatrix' (quotientRepresentation Z S hS q) * (U : Matrix ι ι K)) := by
  refine ⟨quotient_return W R hR σ b hb T hT, ?_⟩
  intro q
  have hn := quotient_return Z S hS σ (b.comp j)
    (lower_scalar_kernel j Z W hZW b hb) U hU q
  have hc := congrArg (fun f : H ⧸ Z →* Kˣ => f q)
    (quotient_scalar_pullback j Z W hZW b hb)
  change QuotientGroup.lift W b hb (quotientMap j Z W hZW q) = _ at hc
  rw [hc]
  exact hn

/-- Reindex the actual coordinate representation by a permutation of its basis. -/
def reindexRepresentation (e : κ ≃ ι) (R : Representation K G (κ → K)) :
    Representation K G (ι → K) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    ((Matrix.reindexAlgEquiv K K e).toMonoidHom.comp
      (LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp R))

@[simp] theorem toMatrix_reindexRepresentation (e : κ ≃ ι)
    (R : Representation K G (κ → K)) (g : G) :
    LinearMap.toMatrix' (reindexRepresentation e R g) =
      Matrix.reindexAlgEquiv K K e (LinearMap.toMatrix' (R g)) :=
  LinearMap.toMatrix'_toLin' _

/-- Reindexing is an actual equivalence of representations. -/
def reindexRepresentationEquiv (e : κ ≃ ι) (R : Representation K G (κ → K)) :
    Representation.Equiv R (reindexRepresentation e R) :=
  .mk (LinearEquiv.funCongrLeft K K e.symm) (fun g => by
    apply LinearMap.ext
    intro v
    change LinearEquiv.funCongrLeft K K e.symm (R g v) =
      Matrix.toLin' (Matrix.reindex e e (LinearMap.toMatrix' (R g)))
        (LinearEquiv.funCongrLeft K K e.symm v)
    rw [Matrix.toLin'_reindex, Matrix.toLin'_toMatrix']
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      ← LinearEquiv.funCongrLeft_symm, LinearEquiv.apply_symm_apply])

/-- Reindexing therefore preserves the actual character. -/
theorem reindexRepresentation_character (e : κ ≃ ι)
    (R : Representation K G (κ → K)) :
    (reindexRepresentation e R).character = R.character :=
  (Representation.char_iso (reindexRepresentationEquiv e R)).symm

/-- The same coordinate equivalence preserves irreducibility over any field. -/
theorem reindexRepresentation_irreducible (e : κ ≃ ι)
    (R : Representation K G (κ → K)) [Representation.IsIrreducible R] :
    Representation.IsIrreducible (reindexRepresentation e R) := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  let E := (reindexRepresentationEquiv e R).symm
  let F : (reindexRepresentation e R).asModule ≃ₗ[MonoidAlgebra K G] R.asModule :=
    LinearEquiv.ofBijective
      (Representation.IntertwiningMap.equivLinearMapAsModule _ _ E.toIntertwiningMap) E.bijective
  exact IsSimpleModule.congr F

/-- Finite-index transport commutes with extension along a coefficient field map. -/
theorem reindexRepresentation_scalarExtension {L : Type*} [Field L]
    (e : κ ≃ ι) (φ : K →+* L) (R : Representation K G (κ → K)) :
    coordinateScalarExtension φ (reindexRepresentation e R) =
      reindexRepresentation e (coordinateScalarExtension φ R) := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.toMatrix'.injective
  rw [toMatrix_coordinateScalarExtension, toMatrix_reindexRepresentation,
    toMatrix_reindexRepresentation, toMatrix_coordinateScalarExtension]
  rfl

/-- Units are reindexed by the same algebra equivalence as the operators. -/
def reindexUnit (e : κ ≃ ι) (T : (Matrix κ κ K)ˣ) : (Matrix ι ι K)ˣ :=
  Units.map (Matrix.reindexAlgEquiv K K e).toMonoidHom T

@[simp] theorem reindexUnit_val (e : κ ≃ ι) (T : (Matrix κ κ K)ˣ) :
    (reindexUnit e T : Matrix ι ι K) =
      Matrix.reindexAlgEquiv K K e (T : Matrix κ κ K) := rfl

/-- Basis-index permutations commute with every coefficient map. -/
theorem reindex_map (e : κ ≃ ι) (σ : K ≃+* K) (M : Matrix κ κ K) :
    Matrix.reindexAlgEquiv K K e (M.map σ) =
      (Matrix.reindexAlgEquiv K K e M).map σ := rfl

/-- Literal coefficient returns survive a finite-index change of coordinates. -/
theorem reindex_return (e : κ ≃ ι) (R : Representation K G (κ → K))
    (σ : K ≃+* K) (b : G →* Kˣ) (T : (Matrix κ κ K)ˣ)
    (hT : ∀ g, (T : Matrix κ κ K) * (LinearMap.toMatrix' (R g)).map σ =
      (b g : K) • LinearMap.toMatrix' (R g) * (T : Matrix κ κ K)) (g : G) :
    (reindexUnit e T : Matrix ι ι K) *
        (LinearMap.toMatrix' (reindexRepresentation e R g)).map σ =
      (b g : K) • LinearMap.toMatrix' (reindexRepresentation e R g) *
        (reindexUnit e T : Matrix ι ι K) := by
  have hm := congrArg (Matrix.reindexAlgEquiv K K e) (hT g)
  simp only [map_mul, map_smul, reindex_map] at hm
  simpa only [toMatrix_reindexRepresentation, reindexUnit_val] using hm

/-- The concrete representation in the `Fin dimension` format of matched pairs. -/
def finRepresentation (R : Representation K G (κ → K)) :
    Representation K G (Fin (Fintype.card κ) → K) :=
  reindexRepresentation (Fintype.equivFin κ) R

/-- The return matrix in literal `Fin dimension` coordinates. -/
def finUnit (T : (Matrix κ κ K)ˣ) :
    (Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) K)ˣ :=
  reindexUnit (Fintype.equivFin κ) T

theorem finRepresentation_character (R : Representation K G (κ → K)) :
    (finRepresentation R).character = R.character :=
  reindexRepresentation_character (Fintype.equivFin κ) R

theorem finRepresentation_irreducible (R : Representation K G (κ → K))
    [Representation.IsIrreducible R] : Representation.IsIrreducible (finRepresentation R) :=
  reindexRepresentation_irreducible (Fintype.equivFin κ) R

theorem finRepresentation_scalarExtension {L : Type*} [Field L]
    (φ : K →+* L) (R : Representation K G (κ → K)) :
    coordinateScalarExtension φ (finRepresentation R) =
      finRepresentation (coordinateScalarExtension φ R) :=
  reindexRepresentation_scalarExtension (Fintype.equivFin κ) φ R

/-- The final finite-coordinate return retains the same scalar character. -/
theorem finRepresentation_return (R : Representation K G (κ → K))
    (σ : K ≃+* K) (b : G →* Kˣ) (T : (Matrix κ κ K)ˣ)
    (hT : ∀ g, (T : Matrix κ κ K) * (LinearMap.toMatrix' (R g)).map σ =
      (b g : K) • LinearMap.toMatrix' (R g) * (T : Matrix κ κ K)) (g : G) :
    (finUnit T : Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) K) *
        (LinearMap.toMatrix' (finRepresentation R g)).map σ =
      (b g : K) • LinearMap.toMatrix' (finRepresentation R g) *
        (finUnit T : Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) K) :=
  reindex_return (Fintype.equivFin κ) R σ b T hT g

end Feit.CoordinateReturns

namespace Feit.WreathTensor

variable {K H A I κ : Type*} [Field K] [Group H] [Group A]
  [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]

/-- The actual quotient of the wreath coordinate representation retains the
explicit tensor return matrix and the constructed quotient scalar character. -/
theorem quotient_tensor_return (a : A →* Equiv.Perm I)
    (R : Representation K H (κ → K)) (N : Subgroup H) (χ : H →* Kˣ)
    (hχ : N ≤ χ.ker) (W : Subgroup (PermutationWreathProduct H a)) [W.Normal]
    (hW : W ≤ PermutationWreathProduct.baseSubgroup N)
    (hR : W ≤ (coordinateRepresentation a R).ker)
    (σ : K ≃+* K) (T : (Matrix κ κ K)ˣ)
    (hT : ∀ h, (T : Matrix κ κ K) * (LinearMap.toMatrix' (R h)).map σ =
      (χ h : K) • LinearMap.toMatrix' (R h) * (T : Matrix κ κ K))
    (q : PermutationWreathProduct H a ⧸ W) :
    (tensorReturnMatrix (I := I) T : Matrix (I → κ) (I → κ) K) *
        (LinearMap.toMatrix' (CoordinateReturns.quotientRepresentation W
          (coordinateRepresentation a R) hR q)).map σ =
      (quotientScalarCharacter a N χ hχ W hW q : K) •
        LinearMap.toMatrix' (CoordinateReturns.quotientRepresentation W
          (coordinateRepresentation a R) hR q) *
        (tensorReturnMatrix (I := I) T : Matrix (I → κ) (I → κ) K) := by
  exact CoordinateReturns.quotient_return W (coordinateRepresentation a R) hR σ
    (scalarCharacter a χ) (scalarCharacter_kills_subgroup a N χ hχ W hW)
    (tensorReturnMatrix T) (tensorReturnMatrix_return a R σ χ T hT) q

end Feit.WreathTensor
