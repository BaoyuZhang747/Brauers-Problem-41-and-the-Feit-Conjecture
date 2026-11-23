import Feit.OddDOriginalY1CaseARegularLiftR67

/-! Literal regular-to-adjoint fixed projection for the SAME original point model.
The antidiagonal is only Frobenius-stable. The accepted torus Lang lift supplies
surjectivity onto the adjoint fixed group; no fixed Spin lift is asserted.
The later simple image of N, faithful action, generators and character caller
are separate. All original Spin/torus/Frobenius/model interpretations remain
explicit applicability obligations. This concrete helper uses Type0 carriers. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalRegularAdjointProjectionR67
open OddDOriginalDiagonalQuotientR57 OddDOriginalBoundaryCoordinatesR57
open OddDOriginalEquivariantSpinEmbeddingR59

local macro "cachedRegularLift" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY1CaseARegularLiftR67
    `Feit.OddDOriginalY1CaseARegularLiftR67.regular_lift_of_adjoint_fixed)).raw⟩

variable {H T : Type} [Group H] [CommGroup T]

/-- The literal adjoint quotient map of the regular antidiagonal quotient. -/
def qReg (j : Subgroup.center H →* T) :
    (H × T) ⧸ diagonalKernel j →* H ⧸ Subgroup.center H :=
  QuotientGroup.map (diagonalKernel j) (Subgroup.center H) (MonoidHom.fst H T) (by
    rintro _ ⟨z, rfl⟩
    exact z.property)

theorem qReg_representative (j : Subgroup.center H →* T) (h : H) (t : T) :
    qReg j (QuotientGroup.mk' (diagonalKernel j) (h,t)) =
      QuotientGroup.mk' (Subgroup.center H) h := rfl

theorem qReg_spin (j : Subgroup.center H →* T) (h : H) :
    qReg j (spin j h) = QuotientGroup.mk' (Subgroup.center H) h := rfl

variable (FH : H →* H) (FZ : Subgroup.center H →* Subgroup.center H)
  (hFZ : ∀ z : Subgroup.center H, FH (z : H) = (FZ z : H))

/-- The adjoint Frobenius uses the actual centre restriction. -/
def Fad : H ⧸ Subgroup.center H →* H ⧸ Subgroup.center H :=
  QuotientGroup.map (Subgroup.center H) (Subgroup.center H) FH (by
    intro z hz
    change FH z ∈ Subgroup.center H
    rw [hFZ ⟨z,hz⟩]
    exact (FZ ⟨z,hz⟩).property)

/-- The full adjoint fixed subgroup, not the smaller simple image of N. -/
def Aad : Subgroup (H ⧸ Subgroup.center H) :=
  (Fad FH FZ hFZ).eqLocus (MonoidHom.id (H ⧸ Subgroup.center H))

theorem Fad_representative (h : H) :
    Fad FH FZ hFZ (QuotientGroup.mk' (Subgroup.center H) h) =
      QuotientGroup.mk' (Subgroup.center H) (FH h) := rfl

variable (j : Subgroup.center H →* T) (FT : T →* T)
  (hjF : ∀ z : Subgroup.center H, FT (j z) = j (FZ z))

/-- The quotient square follows on actual product representatives. -/
theorem qReg_frobenius (x : (H × T) ⧸ diagonalKernel j) :
    qReg j (quotientFrobenius j FH FT FZ hFZ hjF x) =
      Fad FH FZ hFZ (qReg j x) := by
  obtain ⟨⟨h,t⟩, rfl⟩ := QuotientGroup.mk'_surjective (diagonalKernel j) x
  rfl

/-- Restrict the actual quotient projection to fixed points. -/
def fixedProjection :
    (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
      (MonoidHom.id ((H × T) ⧸ diagonalKernel j)) →* Aad FH FZ hFZ where
  toFun x := ⟨qReg j x.val, by
    change Fad FH FZ hFZ (qReg j x.val) = qReg j x.val
    rw [← qReg_frobenius FH FZ hFZ j FT hjF, show
      quotientFrobenius j FH FT FZ hFZ hjF x.val = x.val from x.property]⟩
  map_one' := by apply Subtype.ext; exact map_one (qReg j)
  map_mul' x y := by apply Subtype.ext; exact map_mul (qReg j) x.val y.val

variable {G : Type} [Group G]
  (model : G ≃* (quotientFrobenius j FH FT FZ hFZ hjF).eqLocus
    (MonoidHom.id ((H × T) ⧸ diagonalKernel j)))

/-- The SAME original regular model gives the literal map into Aad. -/
def kappa : G →* Aad FH FZ hFZ :=
  (fixedProjection FH FZ hFZ j FT hjF).comp model.toMonoidHom

theorem kappa_value (g : G) :
    (kappa FH FZ hFZ j FT hjF model g).val = qReg j (model g).val := rfl

/-- Positive Lang on the SAME torus supplies onto, by the cached regular lift. -/
theorem kappa_surjective (hLangT : ∀ t : T, ∃ b : T, FT b * b⁻¹ = t) :
    Function.Surjective (kappa FH FZ hFZ j FT hjF model) := by
  intro a
  obtain ⟨v,hv⟩ := QuotientGroup.mk'_surjective (Subgroup.center H) a.val
  have hfixed : QuotientGroup.mk' (Subgroup.center H) (FH v) =
      QuotientGroup.mk' (Subgroup.center H) v := by
    change Fad FH FZ hFZ (QuotientGroup.mk' (Subgroup.center H) v) =
      QuotientGroup.mk' (Subgroup.center H) v
    rw [hv]
    exact a.property
  obtain ⟨g,t,hg⟩ := cachedRegularLift j FH FT FZ hFZ hjF model hLangT v hfixed
  refine ⟨g, Subtype.ext ?_⟩
  change qReg j (model g).val = a.val
  rw [hg, qReg_representative, hv]

variable (N : Subgroup G)
  (hN : N = (rationalSpin j FH FT FZ hFZ hjF).range.comap model.toMonoidHom)

/-- The original N inclusion commutes with the literal adjoint projection. -/
theorem kappa_spinIntoN (h : FH.eqLocus (MonoidHom.id H)) :
    (kappa FH FZ hFZ j FT hjF model
      ((spinIntoN j FH FT FZ hFZ hjF N model hN h : N) : G)).val =
      QuotientGroup.mk' (Subgroup.center H) h.val := by
  rw [kappa_value, spinIntoN_model, qReg_spin]

/-- The same square for the actual fixed-Spin equivalence. -/
theorem kappa_spinEquivN (hj : Function.Injective j)
    (h : FH.eqLocus (MonoidHom.id H)) :
    (kappa FH FZ hFZ j FT hjF model
      ((spinEquivN j FH FT FZ hFZ hjF N model hN hj h : N) : G)).val =
      QuotientGroup.mk' (Subgroup.center H) h.val := by
  exact kappa_spinIntoN FH FZ hFZ j FT hjF model N hN h

/-- An independently designated iN must obey its literal original model square. -/
theorem kappa_N_square (iN : N →* H)
    (hModel : ∀ n : N, (model n.val).val = spin j (iN n)) (n : N) :
    (kappa FH FZ hFZ j FT hjF model n.val).val =
      QuotientGroup.mk' (Subgroup.center H) (iN n) := by
  rw [kappa_value, hModel, qReg_spin]

end Feit.OddDOriginalRegularAdjointProjectionR67
