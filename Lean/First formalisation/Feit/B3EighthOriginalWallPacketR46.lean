import Feit.B3WallPrimaryRestrictionR46
import Feit.B3ResidualOriginalSpectrumR46
import Feit.FiniteFieldMatrixCarrier

/-! Construct the original U4 spectral packet from the SAME Wall primary
coordinates, original eigenbasis and literal regular multiplication block.
No EighthSpectrum, residual-case alternative, no-order assertion, residual identity, spinor value,
joint injectivity or SO3-centralizer cardinality is supplied. The paired
primary restriction and plane/line classifications are precise published
background applications. Their original coordinate interpretation remains
explicit; this construction does not silently identify an abstract Wall
model with the original Omega7 element. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3EighthOriginalWallPacketR46
open Matrix B3EighthResidualCasesR45 B3EighthSpectralDimensionsR45
open OddOrthogonalSpinorTorusR34 OddOrthogonalThirdTorusR34
open B3ResidualOriginalSpectrumR46
open ProjectiveDiagonalCentralizerR6 (diagonalUnit)

/-- Literal original seven-dimensional matrix, using the SAME chosen root
and exponent labelling as the descended residual coordinates below. -/
structure OriginalSevenSpace {L S : Type} [Field L] [Group S]
    (s : S) (q : ℕ) (zeta : Lˣ) (e : Fin 7 → Fin 8) where
  rho : S →* GL (Fin 7) L
  injective : Function.Injective rho
  basisChange : GL (Fin 7) L
  gram : GL (Fin 7) L
  diagonal : rho s = basisChange * diagonalUnit L (Fin 7) (fun j => zeta ^ (e j).val) * basisChange⁻¹
  form : (Matrix.diagonal (fun j => ((zeta ^ (e j).val : Lˣ) : L)))ᵀ *
    (gram : Matrix (Fin 7) (Fin 7) L) *
    Matrix.diagonal (fun j => ((zeta ^ (e j).val : Lˣ) : L)) = gram
  frobenius : L ≃+* L
  root_frobenius : WeightCentralizerFixedDeterminantR7.scalarAction L false frobenius zeta = zeta ^ q
  fixed : WeightCentralizerFrobeniusPowerR6.ambient (Fin 7) L (Equiv.refl _) false frobenius (rho s) = rho s
  determinant : GeneralLinearGroup.det (rho s) = 1

theorem OriginalSevenSpace.residual_cases {L S : Type} [Field L] [Group S]
    {s : S} {q : ℕ} {zeta : Lˣ} {e : Fin 7 → Fin 8}
    (D : OriginalSevenSpace s q zeta e) (hs : orderOf s = 8)
    (hzeta : orderOf zeta = 8) (hq : q % 8 = 3) : ResidualCases e :=
  B3EighthResidualCasesR45.original_residual_cases D.rho D.injective s hs zeta hzeta
    e D.basisChange D.gram D.diagonal D.form D.frobenius q hq D.root_frobenius
    D.fixed D.determinant

theorem original_eigenvalue_order {K L : Type} [Field K] [Field L]
    (embedding : K →+* L) (a : Kˣ) (zeta : Lˣ)
    (hzeta : orderOf zeta = 8) (hcoordinate : Units.map embedding.toMonoidHom a = zeta) :
    orderOf a = 8 := by
  have hinj : Function.Injective (Units.map embedding.toMonoidHom) := by
    intro x y h
    apply Units.ext
    apply embedding.injective
    exact congrArg Units.val h
  have ho := orderOf_injective (Units.map embedding.toMonoidHom) hinj a
  rw [hcoordinate] at ho
  exact ho.symm.trans hzeta

theorem regular_block_determinant {F K : Type} [Field F] [Field K] [Algebra F K]
    (basis : Module.Basis (Fin 2) F K) (a : Kˣ) (g : GL (Fin 3) F)
    (coordinate : Fin 3 ≃ (Fin 2 ⊕ Fin 1))
    (hg : Matrix.reindex coordinate coordinate (g : Matrix (Fin 3) (Fin 3) F) =
      Matrix.fromBlocks (FiniteFieldMatrixCarrier.regular basis a : Matrix (Fin 2) (Fin 2) F)
        0 0 (1 : Matrix (Fin 1) (Fin 1) F)) :
    (GeneralLinearGroup.det g : F) = Algebra.norm F (a : K) := by
  have hh := congrArg Matrix.det hg
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at hh
  exact hh.trans (FiniteFieldMatrixCarrier.regular_det basis a)

theorem from_original_coordinates
    {F K L S D R P : Type} [Field F] [Finite F] [Field K] [Finite K]
    [Algebra F K] [Field L] [Group S] [Group D] [Group R] [Finite R] [Group P]
    (p q : ℕ) [CharP K p]
    (inc : S →* D) (hinc : Function.Injective inc) (s : S) (hs : orderOf s = 8)
    (theta : D →* SquareClasses F)
    (O : Subgroup R) (detD : D →* Fˣ) (detR : R →* Fˣ)
    (r : (O ⊓ detR.ker : Subgroup R))
    (wall : Subgroup.centralizer ({inc s} : Set D) ≃*
      Kˣ × (O ⊓ Subgroup.centralizer ({(r : R)} : Set R) : Subgroup R))
    (hdet : ∀ c : Subgroup.centralizer ({inc s} : Set D),
      detD (c : D) = detR ((wall c).2 : R))
    (hSO : ∀ x : S, detD (inc x) = 1)
    (hself : ((wall (B3WallPrimaryRestrictionR46.centralizerMap inc s
      (B3WallPrimaryRestrictionR46.selfCentralizer s))).2 : R) = r)
    (basis : Module.Basis (Fin 2) F K) (eigenvalue : Kˣ)
    (embedding : K →+* L) (zeta : Lˣ) (hzeta : orderOf zeta = 8)
    (hcoordinate : Units.map embedding.toMonoidHom eigenvalue = zeta)
    (matrix : P →* GL (Fin 2) F) (hmatrix : Function.Injective matrix)
    (reflection scaling : Fˣ → P)
    (hreflection : ∀ a, (matrix (reflection a) : Matrix (Fin 2) (Fin 2) F) =
      !![0, -((a⁻¹ : Fˣ) : F); -(a : F), 0])
    (hscaling : ∀ a, (matrix (scaling a) : Matrix (Fin 2) (Fin 2) F) =
      !![(a : F), 0; 0, ((a⁻¹ : Fˣ) : F)])
    (plane : P →* D)
    (hreflectionNorm : ∀ a, theta (plane (reflection a)) =
      QuotientGroup.mk' (powMonoidHom (α := Fˣ) 2).range a)
    (block : GL (Fin 3) F →* D)
    (hthird : ∀ a, block (third a) = plane (scaling a))
    (g : GL (Fin 3) F) (coordinate : Fin 3 ≃ (Fin 2 ⊕ Fin 1))
    (hg : Matrix.reindex coordinate coordinate (g : Matrix (Fin 3) (Fin 3) F) =
      Matrix.fromBlocks (FiniteFieldMatrixCarrier.regular basis eigenvalue : Matrix (Fin 2) (Fin 2) F)
        0 0 (1 : Matrix (Fin 1) (Fin 1) F))
    (scalar : Fˣ →* R) (hscalar : Function.Injective scalar)
    (hscalarDet : ∀ a, detR (scalar a) = a ^ 3)
    (residualMatrix : R →* GL (Fin 3) L) (hresidualMatrix : Function.Injective residualMatrix)
    (e : Fin 7 → Fin 8) (index : Fin 3 → Fin 7)
    (heven : ∀ j, (e (index j)).val % 2 = 0) (k : GL (Fin 3) L)
    (hdiag : residualMatrix r = k * diagonalUnit L (Fin 3) (fun j => zeta ^ (e (index j)).val) * k⁻¹)
    (seven : OriginalSevenSpace s q zeta e) (hq : q % 8 = 3)
    (hminus : B3EighthSpectralDimensionsR45.multiplicity e 0 = 1 → B3EighthSpectralDimensionsR45.multiplicity e 2 = 0 →
      B3EighthSpectralDimensionsR45.multiplicity e 4 = 2 → B3EighthSpectralDimensionsR45.multiplicity e 6 = 0 →
      Nonempty (PlaneRestriction (F := F) (O ⊓ detR.ker) r q))
    (hfourth : B3EighthSpectralDimensionsR45.multiplicity e 0 = 1 → B3EighthSpectralDimensionsR45.multiplicity e 2 = 1 →
      B3EighthSpectralDimensionsR45.multiplicity e 4 = 0 → B3EighthSpectralDimensionsR45.multiplicity e 6 = 1 →
      Nonempty (PlaneRestriction (F := F) (O ⊓ detR.ker) r q))
    (complement : (O ⊓ detR.ker : Subgroup R) →* D)
    (hdecomposition : inc s = block g * complement r) :
    Nonempty (B3UnitaryNoEightPrimeR45.EighthSpectrum p q inc theta s) := by
  refine ⟨{
    K := K
    P := P
    R := R
    dimension := by simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis basis
    eigenvalue := eigenvalue
    eigenvalue_order := original_eigenvalue_order embedding eigenvalue zeta hzeta hcoordinate
    matrix := matrix
    matrix_injective := hmatrix
    reflection := reflection
    scaling := scaling
    reflection_matrix := hreflection
    scaling_matrix := hscaling
    plane := plane
    reflection_norm := hreflectionNorm
    block := block
    third_coordinate := hthird
    g := g
    determinant_norm := regular_block_determinant basis eigenvalue g coordinate hg
    SO := O ⊓ detR.ker
    residual := r
    scalar := scalar
    scalar_injective := hscalar
    det := detR
    scalar_det := hscalarDet
    residual_eighth := B3WallPrimaryRestrictionR46.residual_eighth inc s O detD detR r wall hdet hSO hs hself
    residual_det := r.property.2
    left := B3WallPrimaryRestrictionR46.left inc s O r wall
    right := B3WallPrimaryRestrictionR46.right inc s O detD detR r wall hdet hSO
    joint_injective := B3WallPrimaryRestrictionR46.joint_injective inc s O detD detR r wall hdet hSO hinc
    right_commutes := B3WallPrimaryRestrictionR46.right_commutes inc s O detD detR r wall hdet hSO
    residual_spectrum := original_spectrum q (O ⊓ detR.ker) r scalar residualMatrix
      hresidualMatrix zeta e index heven k hdiag (seven.residual_cases hs hzeta hq) hminus hfourth
    complement := complement
    decomposition := hdecomposition
  }⟩

end Feit.B3EighthOriginalWallPacketR46
