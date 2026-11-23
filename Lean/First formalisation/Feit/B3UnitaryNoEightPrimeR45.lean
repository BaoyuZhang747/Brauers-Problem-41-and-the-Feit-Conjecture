import Feit.B3EightPrimeCentralizerR45
import Feit.B3HyperbolicSpinorR45
import Feit.B3EighthRootNormR45

/-! The original U4 contradiction on the SAME element of the spinor kernel.
An explicit primitive-eight spectral packet records the actual four-space,
three-space and centralizer restrictions. It supplies no no-order statement,
residual identity, spinor value of s, field choice or matched conclusion.
The native deductions force the residual block to be1 and compute a
nontrivial spinor norm. Constructing this packet from the original
seven-dimensional spectral decomposition remains an explicit original
application; this file must not be reported as closing that applicability. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.B3UnitaryNoEightPrimeR45
open Matrix OddOrthogonalSpinorTorusR34 OddOrthogonalThirdTorusR34
open scoped MatrixGroups

structure EighthSpectrum {F S D : Type} [Field F] [Finite F] [Group S] [Group D]
    (p q : ℕ) (inc : S →* D) (theta : D →* SquareClasses F) (s : S) where
  K : Type
  P : Type
  R : Type
  [fieldK : Field K]
  [finiteK : Finite K]
  [charK : CharP K p]
  [algebraK : Algebra F K]
  [groupP : Group P]
  [groupR : Group R]
  [finiteR : Finite R]
  dimension : Module.finrank F K = 2
  eigenvalue : Kˣ
  eigenvalue_order : orderOf eigenvalue = 8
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
  determinant_norm : (GeneralLinearGroup.det g : F) = Algebra.norm F (eigenvalue : K)
  SO : Subgroup R
  residual : SO
  scalar : Fˣ →* R
  scalar_injective : Function.Injective scalar
  det : R →* Fˣ
  scalar_det : ∀ a, det (scalar a) = a ^ 3
  residual_eighth : (residual : R) ^ 8 = 1
  residual_det : det residual = 1
  left : Subgroup.centralizer ({s} : Set S) →* Kˣ
  right : Subgroup.centralizer ({s} : Set S) →* SO
  joint_injective : Function.Injective (left.prod right)
  right_commutes : ∀ c, Commute (residual : R) (right c : R)
  residual_spectrum : (∃ a, (residual : R) = scalar a) ∨
    (Nat.card ((SO ⊓ Subgroup.centralizer ({(residual : R)} : Set R)) : Subgroup R) ∣ 2 * (q - 1) ∨
     Nat.card ((SO ⊓ Subgroup.centralizer ({(residual : R)} : Set R)) : Subgroup R) ∣ 2 * (q + 1))
  complement : SO →* D
  decomposition : inc s = block g * complement residual

attribute [instance] EighthSpectrum.fieldK EighthSpectrum.finiteK EighthSpectrum.charK
  EighthSpectrum.algebraK EighthSpectrum.groupP EighthSpectrum.groupR EighthSpectrum.finiteR

variable {F S D : Type} [Field F] [Finite F] [Group S] [Finite S] [Group D]
    (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hqpos : 0 < q) (hpq : p ∣ q)
    (hF : Nat.card F = q) (hq : q % 8 = 3) (hodd : (-1 : F) ≠ 1)
    (inc : S →* D) (theta : D →* SquareClasses F)
    (hkernel : ∀ s, theta (inc s) = 1)
    (hSL3 : Group.IsPerfect (SL(3, F)))

include hp hp2 hqpos hpq hF hq hodd hkernel hSL3 in
theorem contradiction (s u : S) (hu : orderOf u = p) (hcomm : Commute s u)
    (A : EighthSpectrum p q inc theta s) : False := by
  let C := Subgroup.centralizer ({s} : Set S)
  let uC : C := ⟨u, Subgroup.mem_centralizer_singleton_iff.mpr hcomm.eq.symm⟩
  have huC : orderOf uC = p :=
    (orderOf_injective C.subtype Subtype.val_injective uC).symm.trans hu
  have hur : orderOf (A.right uC) = p :=
    B3EightPrimeCentralizerR45.residual_prime_order p hp A.left A.right A.joint_injective uC huC
  have hurR : orderOf (A.right uC : A.R) = p :=
    (orderOf_injective A.SO.subtype Subtype.val_injective (A.right uC)).trans hur
  have hr : (A.residual : A.R) = 1 :=
    B3EightPrimeCentralizerR45.residual_identity_of_spectrum p q hp hp2 hqpos hpq
      A.scalar A.scalar_injective A.det A.scalar_det A.residual (A.right uC)
      A.residual_eighth A.residual_det (A.right_commutes uC) hurR
      A.SO (A.right uC).property A.residual_spectrum
  have hrSO : A.residual = 1 := Subtype.ext hr
  have hinc : inc s = A.block A.g := by
    rw [A.decomposition, hrSO, map_one, mul_one]
  have hspin := B3HyperbolicSpinorR45.block_spinor
    A.matrix A.matrix_injective A.reflection A.scaling A.reflection_matrix A.scaling_matrix
    A.plane theta A.reflection_norm A.block A.third_coordinate hSL3 A.g
  have hn := B3EighthRootNormR45.norm_class_ne_one q hF A.dimension hq hodd
    A.eigenvalue A.eigenvalue_order (GeneralLinearGroup.det A.g) A.determinant_norm
  exact hn (hspin.symm.trans (hinc ▸ hkernel s))

include hp hp2 hqpos hpq hF hq hodd hkernel hSL3 in
theorem no_divisible_order
    (source : ∀ s : S, orderOf s = 8 → Nonempty (EighthSpectrum p q inc theta s))
    (g : S) : ¬ 8 * p ∣ orderOf g := by
  intro hg
  obtain ⟨s,u,hs,hu,hcomm⟩ := B3EightPrimeCentralizerR45.commuting_exact_parts g p hg
  obtain ⟨A⟩ := source s hs
  exact contradiction p q hp hp2 hqpos hpq hF hq hodd inc theta hkernel hSL3 s u hu hcomm A

include hp hp2 hqpos hpq hF hq hodd hkernel hSL3 in
theorem no_exact_order
    (source : ∀ s : S, orderOf s = 8 → Nonempty (EighthSpectrum p q inc theta s))
    (g : S) : orderOf g ≠ 8 * p := by
  intro hg
  exact no_divisible_order p q hp hp2 hqpos hpq hF hq hodd inc theta hkernel hSL3 source g
    (hg ▸ dvd_rfl)

end Feit.B3UnitaryNoEightPrimeR45
