import Feit.OddDOriginalY0FactorFrobeniusR66
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! The original Y0 A2 / DCC1 pointwise action calculation on the SAME
primed-basis monomial T and normalized plane factors R_j. The actual
component isometry induces the scalar-linear kA; the positive q-Frobenius
induces the semilinear ring hom Phi. These maps are not identified.

The literal Clifford expressions and individual basis actions are inputs.
The five factor actions required by ProductCharge are derived, including
Fq(R_j) by the certified A3 theorem. No product action, Frobenius factor
sign, obstruction or evaluated central charge is an input.

For the original application u0 is the first of the 2a primed basis vectors,
tail is the remaining ordered list, and c=m(m+1)/2. T and R_j already lie
in the SAME Spin group; their membership and projection to the selected
semisimple parameter (A1), the rational Frobenius square (A4) and canonical
pairing/GM attachment (A5-A6) remain separate. Source177 exclusions remain.
This source has not yet been compiled. -/
noncomputable section
set_option Elab.async false
namespace Feit.OddDOriginalY0BasisFactorActionsR66

/-- Derive all five original pointwise action fields from basis actions.
The scalar root and positive Frobenius are exactly those of the A3 parent;
the coefficient map on the noncommutative Clifford algebra stays explicit. -/
theorem original_basis_factor_actions
    {K : Type*} [Field K] (p f : ℕ) [ExpChar K p]
    (ζ : K) (hζ : IsPrimitiveRoot ζ 8) (hq : Odd (p ^ f))
    {A : Type*} [Ring A] [Algebra K A]
    {H : Type*} [Group H]
    (cliff : H →* A) (hCliff : Function.Injective cliff)
    (zDual : Subgroup.center H) (hScalar : cliff (zDual : H) = -1)
    (k : MulAut H) (kA : A ≃ₐ[K] A)
    (hComponent : ∀ h : H, cliff (k h) = kA (cliff h))
    (Fq : H →* H) (Phi : A →+* A)
    (hIntertwine : ∀ h : H, cliff (Fq h) = Phi (cliff h))
    (hCoefficients : ∀ t : K,
      Phi (algebraMap K A t) = algebraMap K A (iterateFrobenius K p f t))
    (u0 : A) (tail : List A) (T : H)
    (hT : cliff T = u0 * tail.prod)
    (hKFirst : kA u0 = -u0) (hKTail : ∀ v ∈ tail, kA v = v)
    (hFFirst : Phi u0 = u0) (hFTail : ∀ v ∈ tail, Phi v = v)
    (c : ℕ) (E J : Fin c → A) (R : Fin c → H)
    (hFactor : ∀ j : Fin c,
      cliff (R j) = algebraMap K A ((ζ + ζ⁻¹)⁻¹) * (1 + E j * J j))
    (hKE : ∀ j : Fin c, kA (E j) = E j)
    (hKJ : ∀ j : Fin c, kA (J j) = J j)
    (hFE : ∀ j : Fin c, Phi (E j) = E j)
    (hFJ : ∀ j : Fin c, Phi (J j) = J j) :
    k (zDual : H) = zDual ∧
    k T = (zDual : H) * T ∧
    (∀ j : Fin c, k (R j) = R j) ∧
    Fq T = T ∧
    (∀ j : Fin c,
      Fq (R j) = (zDual : H) ^ ((((p ^ f) * (p ^ f) - 1) / 8) % 2) * R j) := by
  have hKTailMap : tail.map kA = tail :=
    (List.map_congr_left (g := id) hKTail).trans (List.map_id tail)
  have hKTailProd : kA tail.prod = tail.prod :=
    (map_list_prod kA tail).trans (congrArg List.prod hKTailMap)
  have hFTailMap : tail.map Phi = tail :=
    (List.map_congr_left (g := id) hFTail).trans (List.map_id tail)
  have hFTailProd : Phi tail.prod = tail.prod :=
    (map_list_prod Phi tail).trans (congrArg List.prod hFTailMap)
  have hkz : k (zDual : H) = zDual := by
    apply hCliff
    calc
      cliff (k (zDual : H)) = kA (cliff (zDual : H)) := hComponent _
      _ = -1 := by rw [hScalar, map_neg, map_one]
      _ = cliff (zDual : H) := hScalar.symm
  have hkT : k T = (zDual : H) * T := by
    apply hCliff
    calc
      cliff (k T) = kA (cliff T) := hComponent T
      _ = kA (u0 * tail.prod) := congrArg kA hT
      _ = (-u0) * tail.prod := by rw [map_mul, hKFirst, hKTailProd]
      _ = (-1 : A) * (u0 * tail.prod) := by simp only [neg_mul, one_mul]
      _ = cliff ((zDual : H) * T) := by rw [map_mul, hScalar, hT]
  have hkR : ∀ j : Fin c, k (R j) = R j := by
    intro j
    apply hCliff
    calc
      cliff (k (R j)) = kA (cliff (R j)) := hComponent _
      _ = kA (algebraMap K A ((ζ + ζ⁻¹)⁻¹) * (1 + E j * J j)) :=
        congrArg kA (hFactor j)
      _ = algebraMap K A ((ζ + ζ⁻¹)⁻¹) * (1 + E j * J j) := by
        rw [map_mul, kA.commutes, map_add, map_one, map_mul, hKE j, hKJ j]
      _ = cliff (R j) := (hFactor j).symm
  have hFqT : Fq T = T := by
    apply hCliff
    calc
      cliff (Fq T) = Phi (cliff T) := hIntertwine T
      _ = Phi (u0 * tail.prod) := congrArg Phi hT
      _ = u0 * tail.prod := by rw [map_mul, hFFirst, hFTailProd]
      _ = cliff T := hT.symm
  have hFqR : ∀ j : Fin c,
      Fq (R j) = (zDual : H) ^ ((((p ^ f) * (p ^ f) - 1) / 8) % 2) * R j := by
    intro j
    have hPlaneFixed : Phi (E j * J j) = E j * J j := by
      rw [map_mul, hFE j, hFJ j]
    exact OddDOriginalY0FactorFrobeniusR66.original_factor_frobenius
      p f ζ hζ hq cliff hCliff zDual hScalar Fq Phi hIntertwine hCoefficients
      (E j * J j) hPlaneFixed (R j) (hFactor j)
  exact ⟨hkz, hkT, hkR, hFqT, hFqR⟩

end Feit.OddDOriginalY0BasisFactorActionsR66
