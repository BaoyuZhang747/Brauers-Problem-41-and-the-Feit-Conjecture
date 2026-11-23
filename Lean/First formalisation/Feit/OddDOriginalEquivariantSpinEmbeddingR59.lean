import Feit.OddDOriginalBoundaryCoordinatesR57

/-! The SAME original Spin inclusion in the regular quotient with equivariant
centre and external-torus Frobenius. In Case C the full-space volume need not be
fixed. We derive stability of the literal antidiagonal kernel, then construct
the quotient endomorphism and the inclusion of fixed Spin points. The original
regular model and its literal image equation construct the map and equivalence
to the GIVEN N. No fixed-centre, rational SO surjectivity, subgroup equivalence,
centre/index, character or field conclusion is supplied.

The parameters must denote the actual algebraic Spin, torus, central embedding
and Frobenius restrictions. The model is the original regular-embedding point
model; it is not an arbitrary replacement for the fixed-volume subgroup. The
Case-C theta and central-character reattachments remain separate applications. -/

noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalEquivariantSpinEmbeddingR59
open OddDOriginalDiagonalQuotientR57

variable {H T : Type*} [Group H] [CommGroup T]
  (j : Subgroup.center H →* T) (FH : H →* H) (FT : T →* T)
  (FZ : Subgroup.center H →* Subgroup.center H)
  (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))
  (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))

include FZ hFZ hjF in
/-- The actual Frobenius preserves the antidiagonal kernel by equivariance. -/
theorem diagonal_stable :
    diagonalKernel j ≤ (diagonalKernel j).comap (FH.prodMap FT) := by
  rintro _ ⟨z, rfl⟩
  change (FH.prodMap FT) (antidiagonal j z) ∈ diagonalKernel j
  refine ⟨FZ z, ?_⟩
  apply Prod.ext
  · exact (hFZ z).symm
  · change (j (FZ z))⁻¹ = FT ((j z)⁻¹)
    rw [map_inv, hjF]

/-- The quotient Frobenius requires kernel stability, not pointwise fixedness. -/
def quotientFrobenius :
    (H × T) ⧸ diagonalKernel j →* (H × T) ⧸ diagonalKernel j :=
  QuotientGroup.map (diagonalKernel j) (diagonalKernel j) (FH.prodMap FT)
    (diagonal_stable j FH FT FZ hFZ hjF)

/-- On the original Spin representatives the quotient square is literal. -/
theorem quotientFrobenius_spin (h : H) :
    quotientFrobenius j FH FT FZ hFZ hjF (OddDOriginalBoundaryCoordinatesR57.spin j h) =
      OddDOriginalBoundaryCoordinatesR57.spin j (FH h) := by
  change QuotientGroup.mk' (diagonalKernel j) (FH h, FT 1) =
    QuotientGroup.mk' (diagonalKernel j) (FH h, 1)
  rw [map_one]

/-- The SAME rational Spin inclusion, constructed by the equivariant square. -/
def rationalSpin : FH.eqLocus (MonoidHom.id H) →*
    (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
      (MonoidHom.id ((H × T) ⧸ diagonalKernel j)) where
  toFun h := ⟨OddDOriginalBoundaryCoordinatesR57.spin j h.val, by
    change quotientFrobenius j FH FT FZ hFZ hjF
      (OddDOriginalBoundaryCoordinatesR57.spin j h.val) =
        OddDOriginalBoundaryCoordinatesR57.spin j h.val
    rw [quotientFrobenius_spin, show FH h.val = h.val from h.property]⟩
  map_one' := by
    apply Subtype.ext
    exact map_one (OddDOriginalBoundaryCoordinatesR57.spin j)
  map_mul' h k := by
    apply Subtype.ext
    exact map_mul (OddDOriginalBoundaryCoordinatesR57.spin j) h.val k.val

/-- Injectivity is inherited from the actual centre embedding into the torus. -/
theorem rationalSpin_injective (hj : Function.Injective j) :
    Function.Injective (rationalSpin j FH FT FZ hFZ hjF) := by
  intro a b he
  apply Subtype.ext
  exact OddDOriginalBoundaryCoordinatesR57.spin_injective j hj (congrArg Subtype.val he)

variable {G : Type*} [Group G] (N : Subgroup G)
  (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
    (MonoidHom.id ((H × T) ⧸ diagonalKernel j)))
  (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom)

/-- The original regular-model image equation constructs the map into GIVEN N. -/
def spinIntoN : FH.eqLocus (MonoidHom.id H) →* N where
  toFun h := ⟨model.symm (rationalSpin j FH FT FZ hFZ hjF h), by
    rw [hN]
    change model (model.symm (rationalSpin j FH FT FZ hFZ hjF h)) ∈
      (rationalSpin j FH FT FZ hFZ hjF).range
    rw [model.apply_symm_apply]
    exact ⟨h, rfl⟩⟩
  map_one' := by
    apply Subtype.ext
    change model.symm (rationalSpin j FH FT FZ hFZ hjF 1) = 1
    simp only [map_one]
  map_mul' a b := by
    apply Subtype.ext
    change model.symm (rationalSpin j FH FT FZ hFZ hjF (a*b)) =
      model.symm (rationalSpin j FH FT FZ hFZ hjF a) *
        model.symm (rationalSpin j FH FT FZ hFZ hjF b)
    simp only [map_mul]

/-- This is the original map on the literal quotient representatives. -/
theorem spinIntoN_model (h : FH.eqLocus (MonoidHom.id H)) :
    (model ((spinIntoN j FH FT FZ hFZ hjF N model hN h : N) : G)).val =
      OddDOriginalBoundaryCoordinatesR57.spin j h.val := by
  change (model (model.symm (rationalSpin j FH FT FZ hFZ hjF h))).val = _
  rw [model.apply_symm_apply]
  rfl

/-- Surjectivity concerns exactly N, whose image equation is part of the
original model. It is not surjectivity onto the entire regular group or SO. -/
theorem spinIntoN_bijective (hj : Function.Injective j) :
    Function.Bijective (spinIntoN j FH FT FZ hFZ hjF N model hN) := by
  constructor
  · intro a b he
    apply rationalSpin_injective j FH FT FZ hFZ hjF hj
    apply model.symm.injective
    exact congrArg Subtype.val he
  · intro n
    have hn : model n.val ∈ (rationalSpin j FH FT FZ hFZ hjF).range := by
      exact (congrArg (fun V : Subgroup G => n.val ∈ V) hN).mp n.property
    obtain ⟨h, hh⟩ := hn
    refine ⟨h, Subtype.ext ?_⟩
    change model.symm (rationalSpin j FH FT FZ hFZ hjF h) = n.val
    rw [hh, model.symm_apply_apply]

/-- The fixed-Spin equivalence is derived from the actual maps and image. -/
def spinEquivN (hj : Function.Injective j) : FH.eqLocus (MonoidHom.id H) ≃* N :=
  MulEquiv.ofBijective (spinIntoN j FH FT FZ hFZ hjF N model hN)
    (spinIntoN_bijective j FH FT FZ hFZ hjF N model hN hj)

end Feit.OddDOriginalEquivariantSpinEmbeddingR59
