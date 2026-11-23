import Feit.B3EighthOriginalWallPacketR46

/-! Raw original-source package for the paired-primary application in U4.
Every geometric coordinate is attached to the SAME inc,s and eigenvalue.
The package contains no spectral packet, no-order conclusion, desired
SO3 cardinality, joint-injectivity or matched output. The existing native
Wall application constructs those consequences from these cited inputs.
This packaging itself earns no additional mathematical progress credit. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3EighthWallInputR46
open Matrix B3EighthOriginalWallPacketR46 B3EighthSpectralDimensionsR45
open B3ResidualOriginalSpectrumR46 OddOrthogonalSpinorTorusR34 OddOrthogonalThirdTorusR34
open ProjectiveDiagonalCentralizerR6 (diagonalUnit)

structure Input {F S D : Type} [Field F] [Finite F] [Group S] [Group D]
    (p q : ℕ) (inc : S →* D) (theta : D →* SquareClasses F) (s : S) where
  K : Type
  L : Type
  R : Type
  P : Type
  [fieldK : Field K]
  [finiteK : Finite K]
  [algebraK : Algebra F K]
  [charK : CharP K p]
  [fieldL : Field L]
  [groupR : Group R]
  [finiteR : Finite R]
  [groupP : Group P]
  inclusion_injective : Function.Injective inc
  O : Subgroup R
  detD : D →* Fˣ
  detR : R →* Fˣ
  r : (O ⊓ detR.ker : Subgroup R)
  wall : Subgroup.centralizer ({inc s} : Set D) ≃*
    Kˣ × (O ⊓ Subgroup.centralizer ({(r : R)} : Set R) : Subgroup R)
  determinant_square : ∀ c : Subgroup.centralizer ({inc s} : Set D),
    detD (c : D) = detR ((wall c).2 : R)
  special : ∀ x : S, detD (inc x) = 1
  self_coordinate : ((wall (B3WallPrimaryRestrictionR46.centralizerMap inc s
    (B3WallPrimaryRestrictionR46.selfCentralizer s))).2 : R) = r
  basis : Module.Basis (Fin 2) F K
  eigenvalue : Kˣ
  embedding : K →+* L
  zeta : Lˣ
  zeta_order : orderOf zeta = 8
  root_coordinate : Units.map embedding.toMonoidHom eigenvalue = zeta
  matrix : P →* GL (Fin 2) F
  matrix_injective : Function.Injective matrix
  reflection : Fˣ → P
  scaling : Fˣ → P
  reflection_matrix : ∀ a, (matrix (reflection a) : Matrix (Fin 2) (Fin 2) F) =
    !![0, -((a⁻¹ : Fˣ) : F); -(a : F), 0]
  scaling_matrix : ∀ a, (matrix (scaling a) : Matrix (Fin 2) (Fin 2) F) =
    !![(a : F), 0; 0, ((a⁻¹ : Fˣ) : F)]
  plane : P →* D
  reflection_norm : ∀ a, theta (plane (reflection a)) =
    QuotientGroup.mk' (powMonoidHom (α := Fˣ) 2).range a
  block : GL (Fin 3) F →* D
  third_coordinate : ∀ a, block (third a) = plane (scaling a)
  g : GL (Fin 3) F
  coordinate : Fin 3 ≃ (Fin 2 ⊕ Fin 1)
  regular_block : Matrix.reindex coordinate coordinate (g : Matrix (Fin 3) (Fin 3) F) =
    Matrix.fromBlocks (FiniteFieldMatrixCarrier.regular basis eigenvalue : Matrix (Fin 2) (Fin 2) F)
      0 0 (1 : Matrix (Fin 1) (Fin 1) F)
  scalar : Fˣ →* R
  scalar_injective : Function.Injective scalar
  scalar_det : ∀ a, detR (scalar a) = a ^ 3
  residualMatrix : R →* GL (Fin 3) L
  residualMatrix_injective : Function.Injective residualMatrix
  exponents : Fin 7 → Fin 8
  index : Fin 3 → Fin 7
  index_even : ∀ j, (exponents (index j)).val % 2 = 0
  residualBasis : GL (Fin 3) L
  residual_diagonal : residualMatrix r = residualBasis *
    diagonalUnit L (Fin 3) (fun j => zeta ^ (exponents (index j)).val) * residualBasis⁻¹
  seven : OriginalSevenSpace s q zeta exponents
  minus_plane : B3EighthSpectralDimensionsR45.multiplicity exponents 0 = 1 → B3EighthSpectralDimensionsR45.multiplicity exponents 2 = 0 →
    B3EighthSpectralDimensionsR45.multiplicity exponents 4 = 2 → B3EighthSpectralDimensionsR45.multiplicity exponents 6 = 0 →
    Nonempty (PlaneRestriction (F := F) (O ⊓ detR.ker) r q)
  fourth_plane : B3EighthSpectralDimensionsR45.multiplicity exponents 0 = 1 → B3EighthSpectralDimensionsR45.multiplicity exponents 2 = 1 →
    B3EighthSpectralDimensionsR45.multiplicity exponents 4 = 0 → B3EighthSpectralDimensionsR45.multiplicity exponents 6 = 1 →
    Nonempty (PlaneRestriction (F := F) (O ⊓ detR.ker) r q)
  complement : (O ⊓ detR.ker : Subgroup R) →* D
  decomposition : inc s = block g * complement r

attribute [instance] Input.fieldK Input.finiteK Input.algebraK Input.charK
  Input.fieldL Input.groupR Input.finiteR Input.groupP

theorem Input.packet {F S D : Type} [Field F] [Finite F] [Group S] [Group D]
    {p q : ℕ} {inc : S →* D} {theta : D →* SquareClasses F} {s : S}
    (I : Input p q inc theta s) (hs : orderOf s = 8) (hq : q % 8 = 3) :
    Nonempty (B3UnitaryNoEightPrimeR45.EighthSpectrum p q inc theta s) :=
  from_original_coordinates p q inc I.inclusion_injective s hs theta I.O I.detD I.detR I.r
    I.wall I.determinant_square I.special I.self_coordinate I.basis I.eigenvalue
    I.embedding I.zeta I.zeta_order I.root_coordinate I.matrix I.matrix_injective
    I.reflection I.scaling I.reflection_matrix I.scaling_matrix I.plane I.reflection_norm
    I.block I.third_coordinate I.g I.coordinate I.regular_block I.scalar I.scalar_injective
    I.scalar_det I.residualMatrix I.residualMatrix_injective I.exponents I.index I.index_even
    I.residualBasis I.residual_diagonal I.seven hq I.minus_plane I.fourth_plane
    I.complement I.decomposition

end Feit.B3EighthWallInputR46
