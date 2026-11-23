import Feit.E6TwistedAntiOriginalRangeR54
import Feit.B3ConnectedRationalRangesR50

/-! The same ANTI9--10 corrected primitive-range extension over its actual
coefficient field. The full split commutant gives absolute normal
irreducibility via the retained generic matrix-range theorem. The retained
trace/base-change constructor then gives an ordinary irreducible upper
character over K. No upper extension, irreducibility or field conclusion is
an input. The actual E6 presentation/series/source dictionary remains an
internal obligation. This is the mandatory corrected-operator proof variant,
not an identification with the manuscript's separately chosen extension. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.E6TwistedAntiUpperFieldR54
open Representation StandardMatrixProductCornerR2 MatrixProductRangeIrreducibilityR2
open CoxeterHeckePresentationR2 TypeA3FullTwistProductR52
open E6TwistedAntiOriginalRangeR54 E6TwistedAntiTwoSpaceCircuitR52
open HeckeBlockCorrectionR14 CyclicAutomorphismAmbient

variable (K : IntermediateField ℚ ℂ) {G V W Idx M Tab : Type*}
  [Group G] [Finite G] [Fintype Idx] [DecidableEq Idx]
  (dims : Idx → Type*) [∀ i, Fintype (dims i)] [∀ i, DecidableEq (dims i)]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [AddCommGroup M] [Module K M]
  (rho : Representation K G V) (alpha : (MatrixProduct (K := K) dims) ≃ₐ[K] IntertwiningMap rho rho)
  (q p : K) (E : TypeA K 4 q ⊗[K] TypeA K 2 p →ₐ[K] (MatrixProduct (K := K) dims))
  (hE : Function.Surjective E) (r : K)
  (hgen : E (1 ⊗ₜ[K] generator K (CoxeterMatrix.A 1) (fun _ => p) 0) = r • (1 : (MatrixProduct (K := K) dims)))
  (f : (MatrixProduct (K := K) dims) →ₐ[K] (MatrixProduct (K := K) dims))
  (hq : q ≠ 0)
  (hsimple : ∀ i : Fin 3,
    f (a3Map q p E (simple q i)) = a3Map q p E (simple q i.rev))
  (mu : PartitionJordanStringsR3.PartitionOf 4) (b : Module.Basis Tab K M)
  (labels : Tab → (Fin 4 ≃ TypeA3FullTwistScalarR52.Cells mu))
  (sigma : (MatrixProduct (K := K) dims) →ₐ[K] Module.End K M) (hsigma : Function.Injective sigma)
  (hseminormal : ∀ t k,
    (1 + (q - 1) • sigma (a3Map q p E (TypeA3FullTwistScalarR52.additive q k))) (b t) =
      q ^ TypeA3FullTwistScalarR52.cellContent mu (labels t k) • b t)
  (I P : V ≃ₗ[K] W) (Q : W ≃ₗ[K] V)
  (hcomm : I.trans Q = P.trans I.symm)
  (n : ℕ) (hperiod : fieldSquare P Q ^ n = 1)
  (psi : MulAut G) (horder : orderOf psi = 2 * n)
  (hcov : ∀ g, (circuitUnit I P).val * rho g * (circuitUnit I P).inv = rho (psi g))
  (hconj : ∀ a : (MatrixProduct (K := K) dims), (alpha (f a)).toLinearMap =
    (circuitUnit I P).val * (alpha a).toLinearMap * (circuitUnit I P).inv)

  (i : Idx) (j : dims i)

local notation "B0" => normalizedLongest q p E hq mu
local notation "D0" => circuitUnit I P
local notation "C0" => HeckeBlockCorrectionR14.corrected rho alpha.toAlgHom D0 B0
local notation "Full" => corrected_full_commutes rho alpha q p E hE r hgen f hq
  hsimple mu b labels sigma hsigma hseminormal I P hconj
local notation "Power" => corrected_period rho alpha q p E hE r hgen f hq
  hsimple mu b labels sigma hsigma hseminormal I P Q hcomm n hperiod psi horder hconj
local notation "Cov" => corrected_covariance rho alpha q p E hq mu I P psi hcov
local notation "Ext" => E6TwistedAntiOriginalRangeR54.extension rho alpha q p E
  hE r hgen f hq hsimple mu b labels sigma hsigma hseminormal I P Q hcomm n
  hperiod psi horder hcov hconj (standardIdempotent dims i j)
local notation "RQ" => B3ConnectedRationalRangesR50.rationalExtension K dims rho
  alpha i j psi C0 Full Cov Power

include hE hgen hsimple hsigma hseminormal hconj in
/-- The SAME corrected operator has the same even powers as the original circuit.
This is a power comparison, not equality of extensions. -/
theorem corrected_even_power (k : ℕ) : (C0) ^ (2 * k) = (D0) ^ (2 * k) := by
  have hinner := actual_inner rho alpha q p E hE r hgen f hq hsimple
    mu b labels sigma hsigma hseminormal I P hconj
  have hB : (B0) ^ 2 = 1 :=
    (normalized_inner_of_generators q p E f hq mu b labels
      sigma hsigma hseminormal hE r hgen hsimple).1
  have hR : actingUnit rho alpha.toAlgHom (B0) ^ 2 = 1 := by
    change (Units.map (actionMap rho alpha.toAlgHom).toMonoidHom (B0)) ^ 2 = 1
    rw [← map_pow, hB, map_one]
  have hRk : actingUnit rho alpha.toAlgHom (B0) ^ (2 * k) = 1 := by
    rw [pow_mul, hR, one_pow]
  rw [HeckeBlockCorrectionR14.corrected,
    (HeckeBlockCorrectionR14.acting_commute rho alpha.toAlgHom (D0) (B0) hinner).inv_right.mul_pow,
    inv_pow, hRk, inv_one, mul_one]

/-- Literal equality of the old K-general constructor with this same extension. -/
theorem range_model_eq : RQ = Ext := rfl

/-- No new choice of upper representation is made: this is base change of Ext. -/
def upperCharacter : OrdinaryIrreducibleCharacter (Ambient psi) :=
  B3ConnectedRationalRangesR50.upperCharacter K dims rho alpha i j psi C0 Full Cov Power

local notation "X" => upperCharacter K dims rho alpha q p E hE r hgen f hq
  hsimple mu b labels sigma hsigma hseminormal I P Q hcomm n hperiod psi horder
  hcov hconj i j

theorem upperCharacter_value (a : Ambient psi) :
    (X).character a = algebraMap K ℂ ((Ext).character a) :=
  B3ConnectedRationalRangesR50.upperCharacter_value K dims rho alpha i j psi C0 Full Cov Power a

theorem upperCharacter_field_le : (X).field ≤ K :=
  B3ConnectedRationalRangesR50.upperCharacter_field_le K dims rho alpha i j psi C0 Full Cov Power

theorem upperCharacter_inl (g : G) :
    (X).character (SemidirectProduct.inl g) =
      (IntegralReduction.baseChange (k := ℂ)
        (imageIdempotent dims rho alpha i j).range.toRepresentation).character g :=
  B3ConnectedRationalRangesR50.upperCharacter_inl K dims rho alpha i j psi C0 Full Cov Power g

include hE hgen hsimple hsigma hseminormal hcomm hperiod horder hcov hconj in
/-- Prescribed-chi attachment uses the actual normal trace, without replacing X. -/
theorem prescribed_upper (chi : OrdinaryIrreducibleCharacter G)
    (hchi : ∀ g, (IntegralReduction.baseChange (k := ℂ)
      (imageIdempotent dims rho alpha i j).range.toRepresentation).character g = chi.character g) :
    (X).field ≤ K ∧ ∀ g, (X).character (SemidirectProduct.inl g) = chi.character g := by
  refine ⟨upperCharacter_field_le K dims rho alpha q p E hE r hgen f hq
    hsimple mu b labels sigma hsigma hseminormal I P Q hcomm n hperiod psi horder
    hcov hconj i j, ?_⟩
  intro g
  exact (upperCharacter_inl K dims rho alpha q p E hE r hgen f hq
    hsimple mu b labels sigma hsigma hseminormal I P Q hcomm n hperiod psi horder
    hcov hconj i j g).trans (hchi g)

end Feit.E6TwistedAntiUpperFieldR54
