import Feit.TensorSelectedCopiesConstructorR20
import Feit.TypeA4PairSquareCorrectionR19
import Feit.CyclicSquareAmbientR19
import Feit.SourceHeckeSelectedCopyReturnR15
import Feit.HeckeRationalComponentSemilinearR16

/-! The arbitrary-pair square correction gives an extension on the literal
square subgroup of the original cyclic ambient group. The original rational
action fixes its correction and primitive range, so the same semilinear map
returns with the restriction of the original quotient character. No equality
of factors, full-generator stability, or inertia identification is assumed. -/

noncomputable section
open scoped TensorProduct
namespace Feit.TypeA4PairSquareExtensionR19

open TensorProduct CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2
open HeckeAbsoluteSimpleInputR2 TypeA4LongestWordUnitR13
open SourceHeckeCornerR2 RationalHeckeCornerR2 MatrixComponentRangeR14
open PrimitiveIdempotentR2 CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14
open HeckeBlockRangeCorrectionR14 RationalHeckeSemilinearR2

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (n : ι → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (r : ℚ) (eA : TypeA ℚ 5 (r ^ 2) ≃ₐ[ℚ] ∀ i, Matrix (n i) (n i) ℚ)
  (hBasis : TypeABasisInput.{0}) (hAbsolute : TypeAAbsoluteSimpleInput.{0,0})
  (hr : r ≠ 0) (i j : ι) [Nonempty (n i)] [Nonempty (n j)]
  {K G V : Type*} [Field K] [CharZero K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V]
  (ρ : Representation K G V)
  (α : K ⊗[ℚ] (TypeA ℚ 5 (r ^ 2) ⊗[ℚ] TypeA ℚ 5 (r ^ 2)) ≃ₐ[K]
    Representation.IntertwiningMap ρ ρ)
  (D : (Module.End K V)ˣ) (φ : MulAut G)
  (hD : ∀ g, D.val * ρ g * D.inv = ρ (φ g))
  (hDp : D ^ orderOf φ = 1)
  (hEven : 2 ∣ orderOf (φ ^ 2))

local notation "pn" => (fun p : ι × ι => n (Prod.fst p) × n (Prod.snd p))
local notation "ET" => SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
local notation "Φ" => matrixDecomposition pn (ET) ρ α
local notation "B" => TypeA4PairSquareCorrectionR19.matrixUnit n r eA hBasis hAbsolute hr i j (K := K)

variable
  (hact : ∀ a b : TypeA ℚ 5 (r ^ 2),
    D.val * (image ρ α (a ⊗ₜ[ℚ] b)).toLinearMap * D.inv =
      (image ρ α (b ⊗ₜ[ℚ]
        ((deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).val * a *
          (deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).inv))).toLinearMap)
  (e : TypeA ℚ 5 (r ^ 2) ⊗[ℚ] TypeA ℚ 5 (r ^ 2))
  (he : IsPrimitive e) (hei : (ET) e (i, j) ≠ 0)

local notation "W" => LinearMap.range (Representation.IntertwiningMap.toLinearMap (image ρ α e))

include hact in
private theorem constructor_innerness (M : Matrix (pn (i, j)) (pn (i, j)) K) :
    ((D ^ 2 : (Module.End K V)ˣ) : Module.End K V) *
      (component pn ρ (Φ) (i, j) M).toLinearMap * ↑((D ^ 2)⁻¹) =
    (component pn ρ (Φ) (i, j)
      (((B) : Matrix (pn (i, j)) (pn (i, j)) K) * M *
        (↑((B)⁻¹) : Matrix (pn (i, j)) (pn (i, j)) K))).toLinearMap := by
  change (D ^ 2).val * (component pn ρ (Φ) (i, j) M).toLinearMap * (D ^ 2).inv =
    (component pn ρ (Φ) (i, j) ((B).val * M * (B).inv)).toLinearMap
  exact TypeA4PairSquareCorrectionR19.square_component_innerness
    n r eA hBasis hAbsolute hr i j ρ α D hact M

include hD in
private theorem constructor_covariance :
    ∀ g, ((D ^ 2 : (Module.End K V)ˣ) : Module.End K V) *
      ρ g * ↑((D ^ 2)⁻¹) = ρ ((φ ^ 2) g) :=
  CyclicSquareAmbientR19.square_covariance φ ρ D hD

include hDp in
private theorem constructor_operator_period : (D ^ 2) ^ orderOf (φ ^ 2) = 1 :=
  CyclicSquareAmbientR19.square_period φ D hDp

include hEven in
private theorem constructor_correction_period : (B) ^ orderOf (φ ^ 2) = 1 :=
  TypeA4PairSquareCorrectionR19.matrixUnit_period
    n r eA hBasis hAbsolute hr i j (K := K) (orderOf (φ ^ 2)) hEven

/-- The original prescribed constructor, using only the derived square laws. -/
def ambientExtension : Representation K (Ambient (φ ^ 2)) W :=
  TensorSelectedCopiesConstructorR20.extension
    (K := K) (A₁ := TypeA ℚ 5 (r ^ 2)) (A₂ := TypeA ℚ 5 (r ^ 2))
    (G := G) (V := V) (ι := ι × ι) pn (ET) ρ α (i, j) (D ^ 2) (B)
    (constructor_innerness n r eA hBasis hAbsolute hr i j ρ α D hact)
    (φ ^ 2) (constructor_covariance ρ D φ hD)
    (constructor_operator_period D φ hDp)
    (constructor_correction_period n r eA hBasis hAbsolute hr i j (K := K) φ hEven)
    e he hei

theorem ambientExtension_inl (g : G) :
    ambientExtension n r eA hBasis hAbsolute hr i j ρ α D φ hD hDp hEven hact e he hei
      (SemidirectProduct.inl g) = (image ρ α e).range.toRepresentation g :=
  SourceHeckeSelectedCopiesR15.extension_inl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g

theorem ambientExtension_generator_apply (x : W) :
    (ambientExtension n r eA hBasis hAbsolute hr i j ρ α D φ hD hDp hEven hact e he hei
      (generatorElement (φ ^ 2)) x : V) =
      (D ^ 2).val (component pn ρ (Φ) (i, j) (B).inv (x : V)) :=
  SourceHeckeSelectedCopiesR15.extension_generator_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x

theorem ambientExtension_irreducible :
    Representation.IsIrreducible
      (ambientExtension n r eA hBasis hAbsolute hr i j ρ α D φ hD hDp hEven hact e he hei) := by
  letI := SourceHeckeRangeCarrierR14.primitive_range_irreducible pn (ET) ρ α e he
  unfold ambientExtension TensorSelectedCopiesConstructorR20.extension SourceHeckeSelectedCopiesR15.extension
  exact CyclicAutomorphismRepresentationR14.representation_irreducible _ _ _ _ _

/-- The same representation on an actual subgroup of the original ambient. -/
def extension : Representation K (CyclicSquareAmbientR19.squareSubgroup φ) W :=
  (ambientExtension n r eA hBasis hAbsolute hr i j ρ α D φ hD hDp hEven hact e he hei).comp
    (CyclicSquareAmbientR19.squareEquiv φ).symm.toMonoidHom

theorem extension_on_squareEquiv (a : Ambient (φ ^ 2)) :
    extension n r eA hBasis hAbsolute hr i j ρ α D φ hD hDp hEven hact e he hei
      (CyclicSquareAmbientR19.squareEquiv φ a) =
      ambientExtension n r eA hBasis hAbsolute hr i j ρ α D φ hD hDp hEven hact e he hei a := by
  change ambientExtension n r eA hBasis hAbsolute hr i j ρ α D φ hD hDp hEven hact e he hei
    ((CyclicSquareAmbientR19.squareEquiv φ).symm (CyclicSquareAmbientR19.squareEquiv φ a)) = _
  rw [MulEquiv.symm_apply_apply]

theorem extension_inl (g : G) :
    extension n r eA hBasis hAbsolute hr i j ρ α D φ hD hDp hEven hact e he hei
      (CyclicSquareAmbientR19.squareEquiv φ (SemidirectProduct.inl g)) =
      (image ρ α e).range.toRepresentation g := by
  rw [extension_on_squareEquiv, ambientExtension_inl]

theorem extension_generator_apply (x : W) :
    (extension n r eA hBasis hAbsolute hr i j ρ α D φ hD hDp hEven hact e he hei
      (CyclicSquareAmbientR19.squareEquiv φ (generatorElement (φ ^ 2))) x : V) =
      (D ^ 2).val (component pn ρ (Φ) (i, j) (B).inv (x : V)) := by
  rw [extension_on_squareEquiv]
  exact ambientExtension_generator_apply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x

theorem extension_irreducible :
    Representation.IsIrreducible
      (extension n r eA hBasis hAbsolute hr i j ρ α D φ hD hDp hEven hact e he hei) :=
  (isIrreducible_comp_iff_of_surjective
    (ambientExtension n r eA hBasis hAbsolute hr i j ρ α D φ hD hDp hEven hact e he hei)
    (CyclicSquareAmbientR19.squareEquiv φ).symm.toMonoidHom
    (CyclicSquareAmbientR19.squareEquiv φ).symm.surjective).mpr
      (ambientExtension_irreducible n r eA hBasis hAbsolute hr i j ρ α D φ
        hD hDp hEven hact e he hei)

include n eA he in
theorem range_finiteDimensional : FiniteDimensional K W :=
  SourceHeckeRangeCarrierR14.primitive_range_finiteDimensional pn (ET) ρ α e he

variable (σ : K ≃+* K)
local instance inversePair : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv σ
local instance inversePairSymm : RingHomInvPair σ.symm.toRingHom σ.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm σ

variable (S : V ≃ₛₗ[σ.toRingHom] V)
  (hS : FixesRationalAction ρ α σ S)
  (ν : Ambient φ ⧸ normal φ →* Kˣ)
  (hSρ : ∀ g x, S (ρ g x) = ρ g (S x))
  (hSD : ∀ x, S (D.val x) = (ν (generator φ) : K) • D.val (S x))

include hS hSρ hSD in
theorem ambientExtension_semilinear_return (a : Ambient (φ ^ 2)) (x : W) :
    let T := semilinearRange ρ α.toAlgHom (1 ⊗ₜ[ℚ] e) σ S
      (by
        have hfixed := HeckeRationalComponentSemilinearR16.image_commutes ρ α σ S hS e
        exact hfixed)
    let R := ambientExtension n r eA hBasis hAbsolute hr i j ρ α D φ hD hDp hEven hact e he hei
    T (R a x) =
      (CyclicSquareAmbientR19.restrictedCharacter φ ν
        (QuotientGroup.mk' (normal (φ ^ 2)) a) : K) • R a (T x) := by
  have hB : ∀ y, S (component pn ρ (Φ) (i, j) (B).val y) =
      component pn ρ (Φ) (i, j) (B).val (S y) := by
    intro y
    rw [TypeA4PairSquareCorrectionR19.matrixUnit_rational]
    exact HeckeRationalComponentSemilinearR16.component_rational_commutes
      pn (ET) ρ α σ S hS (i, j) _ y
  exact SourceHeckeSelectedCopyReturnR15.extension_semilinear_return
    pn (ET) ρ α (i, j) (D ^ 2) (B)
    (TypeA4PairSquareCorrectionR19.square_component_innerness
      n r eA hBasis hAbsolute hr i j ρ α D hact)
    (φ ^ 2) (CyclicSquareAmbientR19.square_covariance φ ρ D hD)
    (CyclicSquareAmbientR19.square_period φ D hDp)
    (TypeA4PairSquareCorrectionR19.matrixUnit_period
      n r eA hBasis hAbsolute hr i j _ hEven)
    e he hei σ S (CyclicSquareAmbientR19.restrictedCharacter φ ν) hSρ
    (HeckeRationalComponentSemilinearR16.image_commutes ρ α σ S hS e)
    (HeckeRationalComponentSemilinearR16.component_one_commutes pn (ET) ρ α σ S hS (i, j))
    hB (CyclicSquareAmbientR19.square_return φ D σ.toRingHom S.toLinearMap ν hSD) a x

include hS hSρ hSD in
theorem extension_semilinear_return
    (a : CyclicSquareAmbientR19.squareSubgroup φ) (x : W) :
    let T := semilinearRange ρ α.toAlgHom (1 ⊗ₜ[ℚ] e) σ S
      (by
        have hfixed := HeckeRationalComponentSemilinearR16.image_commutes ρ α σ S hS e
        exact hfixed)
    let R := extension n r eA hBasis hAbsolute hr i j ρ α D φ hD hDp hEven hact e he hei
    T (R a x) = (ν (QuotientGroup.mk' (normal φ) (a : Ambient φ)) : K) • R a (T x) := by
  have h := ambientExtension_semilinear_return n r eA hBasis hAbsolute hr i j ρ α D φ
    hD hDp hEven hact e he hei σ S hS ν hSρ hSD
    ((CyclicSquareAmbientR19.squareEquiv φ).symm a) x
  have ha : CyclicSquareAmbientR19.inclusion φ
      ((CyclicSquareAmbientR19.squareEquiv φ).symm a) = (a : Ambient φ) :=
    (CyclicSquareAmbientR19.squareEquiv_val φ _).symm.trans
      (congrArg Subtype.val ((CyclicSquareAmbientR19.squareEquiv φ).apply_symm_apply a))
  have hν : CyclicSquareAmbientR19.restrictedCharacter φ ν
      (QuotientGroup.mk' (normal (φ ^ 2)) ((CyclicSquareAmbientR19.squareEquiv φ).symm a)) =
      ν (QuotientGroup.mk' (normal φ) (a : Ambient φ)) := by
    change ν (CyclicSquareAmbientR19.quotientInclusion φ _) = _
    rw [CyclicSquareAmbientR19.quotientInclusion_mk, ha]
  dsimp only at h ⊢
  rw [hν] at h
  exact h

end Feit.TypeA4PairSquareExtensionR19
