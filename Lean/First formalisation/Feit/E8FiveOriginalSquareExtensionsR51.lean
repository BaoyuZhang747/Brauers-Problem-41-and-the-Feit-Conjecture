import Feit.RationalConstituentResponseExtensionsR19
import Feit.TypeA4PairSquareCorrectionR19
import Feit.CyclicSquareAmbientR19

/-! The original split order-five series on its square stabilizer.
The same whole induced extension is restricted along the actual square
inclusion. Its generator is D^2. For each GIVEN irreducible constituent,
the retained full-commutant theorem chooses its actual block and copy;
the two independent rational A4 corrections then construct its extension.
One extension precedes every coefficient response, and the quotient line
is the restriction of the original line. No pair-square extension from a
failed historical draft, selected primitive, or desired return is assumed. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct
namespace Feit.E8FiveOriginalSquareExtensionsR51
open Representation CoxeterHeckePresentationR2 RationalHeckeCornerR2
open MatrixComponentRangeR14 CyclicAutomorphismAmbient
open CyclicAutomorphismRepresentationR14

variable {K G V : Type*} [Field K] [CharZero K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V]
  (phi : MulAut G) (E : Representation K (Ambient phi) V)

theorem square_generator_unit :
    Representation.asGroupHom (E.comp (CyclicSquareAmbientR19.inclusion phi))
        (generatorElement (phi ^ 2)) =
      (Representation.asGroupHom E (generatorElement phi)) ^ 2 := by
  apply Units.ext
  change E (CyclicSquareAmbientR19.inclusion phi (generatorElement (phi ^ 2))) =
    ((Representation.asGroupHom E (generatorElement phi)) ^ 2).val
  rw [CyclicSquareAmbientR19.inclusion_generator, map_pow]
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (n : ι → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [∀ i, Nonempty (n i)]
  (r : ℚ) (hr : r ≠ 0)
  (eA : TypeA ℚ 5 (r ^ 2) ≃ₐ[ℚ] ∀ i, Matrix (n i) (n i) ℚ)
  (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})
  (rho : Representation K G V)
  (alpha : K ⊗[ℚ] (TypeA ℚ 5 (r ^ 2) ⊗[ℚ] TypeA ℚ 5 (r ^ 2)) ≃ₐ[K]
    IntertwiningMap rho rho)
  (hrest : ∀ g, E (SemidirectProduct.inl g) = rho g)

local notation "D" => Representation.asGroupHom E (generatorElement phi)
local notation "pn" => (fun k : ι × ι => n (Prod.fst k) × n (Prod.snd k))
local notation "ET" => SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
local notation "Phi" => matrixDecomposition pn ET rho alpha

local instance (sigma : K ≃+* K) :
    RingHomInvPair sigma.toRingHom sigma.symm.toRingHom := RingHomInvPair.of_ringEquiv sigma
local instance (sigma : K ≃+* K) :
    RingHomInvPair sigma.symm.toRingHom sigma.toRingHom := RingHomInvPair.of_ringEquiv_symm sigma

variable (Response : (K ≃+* K) → Type*)
  (S : ∀ sigma, Response sigma → V ≃ₛₗ[sigma.toRingHom] V)
  (nu : ∀ sigma, Response sigma → Ambient phi ⧸ normal phi →* Kˣ)
  (Allowed : (K ≃+* K) → Prop)
  (hresponse : ∀ sigma, Allowed sigma →
    ∃ response, RationalHeckeSemilinearR2.FixesRationalAction rho alpha sigma (S sigma response))
  (hreturnE : ∀ sigma response a x, S sigma response (E a x) =
    (nu sigma response (QuotientGroup.mk' (normal phi) a) : K) • E a (S sigma response x))

include hBasis hAbsolute hrest hresponse hreturnE in
theorem original_square_extensions
    (hact : ∀ a b : TypeA ℚ 5 (r ^ 2),
      (D).val * (SourceHeckeCornerR2.image rho alpha (a ⊗ₜ[ℚ] b)).toLinearMap * (D).inv =
        (SourceHeckeCornerR2.image rho alpha
          (b ⊗ₜ[ℚ]
            ((TypeA4LongestWordUnitR13.deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).val * a *
              (TypeA4LongestWordUnitR13.deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).inv))).toLinearMap)
    (hfour : 4 ∣ orderOf phi) (j0 : ∀ k, pn k)
    {W : Type*} [AddCommGroup W] [Module K W]
    (tau : Representation K G W) [IsIrreducible tau]
    (f : IntertwiningMap tau rho) (hf : f ≠ 0) :
    ∃ k, ∃ t : Representation.Equiv tau
        (rationalImage pn ET rho alpha k (j0 k)).range.toRepresentation,
      ∃ B : (Matrix (pn k) (pn k) K)ˣ,
        ∃ b : Matrix (pn k) (pn k) ℚ,
          B.val = b.map (algebraMap ℚ K) ∧ B ^ 2 = 1 ∧
          ∃ R : Representation K (Ambient (phi ^ 2)) W,
            IsIrreducible R ∧
            (∀ g, R (SemidirectProduct.inl g) = tau g) ∧
            (∀ x, (t (R (generatorElement (phi ^ 2)) x) : V) =
              ((D) ^ 2).val (component pn rho Phi k B.inv (t x : V))) ∧
            ∀ (sigma : K ≃+* K), Allowed sigma →
              ∃ response : Response sigma, ∃ U : W ≃ₛₗ[sigma.toRingHom] W,
                RationalHeckeSemilinearR2.FixesRationalAction rho alpha sigma (S sigma response) ∧
                (∀ x, (t (U x) : V) = S sigma response (t x : V)) ∧
                ∀ a x, U (R a x) =
                  (CyclicSquareAmbientR19.restrictedCharacter phi (nu sigma response)
                    (QuotientGroup.mk' (normal (phi ^ 2)) a) : K) • R a (U x) := by
  let E2 := E.comp (CyclicSquareAmbientR19.inclusion phi)
  have hrest2 (g : G) : E2 (SemidirectProduct.inl g) = rho g := by
    change E (CyclicSquareAmbientR19.inclusion phi (SemidirectProduct.inl g)) = rho g
    rw [CyclicSquareAmbientR19.inclusion_inl, hrest]
  let nu2 := fun sigma response =>
    CyclicSquareAmbientR19.restrictedCharacter phi (nu sigma response)
  have hreturn2 : ∀ sigma response a x, S sigma response (E2 a x) =
      (nu2 sigma response (QuotientGroup.mk' (normal (phi ^ 2)) a) : K) •
        E2 a (S sigma response x) := by
    intro sigma response a x
    change S sigma response (E (CyclicSquareAmbientR19.inclusion phi a) x) =
      (nu sigma response (CyclicSquareAmbientR19.quotientInclusion phi
        (QuotientGroup.mk' (normal (phi ^ 2)) a)) : K) •
          E (CyclicSquareAmbientR19.inclusion phi a) (S sigma response x)
    rw [CyclicSquareAmbientR19.quotientInclusion_mk]
    exact hreturnE sigma response (CyclicSquareAmbientR19.inclusion phi a) x
  obtain ⟨⟨i,j⟩, t, hconst⟩ := RationalConstituentResponseExtensionsR19.all_constituents
    (A := TypeA ℚ 5 (r ^ 2) ⊗[ℚ] TypeA ℚ 5 (r ^ 2)) (K := K)
    pn ET rho alpha (phi ^ 2) E2 hrest2 tau Response S nu2 Allowed hresponse hreturn2 j0 f hf
  let B := TypeA4PairSquareCorrectionR19.matrixUnit n r eA hBasis hAbsolute hr i j (K := K)
  let b := SplitMatrixTensorR2.matrixTensor ℚ (n i) (n j)
    (TypeA4PairSquareCorrectionR19.pairUnit n r eA hBasis hAbsolute hr i j).val
  have hb : B.val = b.map (algebraMap ℚ K) :=
    TypeA4PairSquareCorrectionR19.matrixUnit_rational n r eA hBasis hAbsolute hr i j
  have hB2 : B ^ 2 = 1 :=
    TypeA4PairSquareCorrectionR19.matrixUnit_sq n r eA hBasis hAbsolute hr i j
  have hperiod : B ^ orderOf (phi ^ 2) = 1 :=
    TypeA4PairSquareCorrectionR19.matrixUnit_period n r eA hBasis hAbsolute hr i j
      (orderOf (phi ^ 2)) (CyclicSquareAmbientR19.square_order_even phi hfour)
  have hinner : ∀ N : Matrix (pn (i,j)) (pn (i,j)) K,
      (Representation.asGroupHom E2 (generatorElement (phi ^ 2))).val.comp
        ((component pn rho Phi (i,j) N).toLinearMap.comp
          (Representation.asGroupHom E2 (generatorElement (phi ^ 2))).inv) =
      (component pn rho Phi (i,j) (B.val * N * B.inv)).toLinearMap := by
    intro N
    change (Representation.asGroupHom (E.comp (CyclicSquareAmbientR19.inclusion phi))
      (generatorElement (phi ^ 2))).val * (component pn rho Phi (i,j) N).toLinearMap *
        (Representation.asGroupHom (E.comp (CyclicSquareAmbientR19.inclusion phi))
          (generatorElement (phi ^ 2))).inv = _
    rw [square_generator_unit]
    exact TypeA4PairSquareCorrectionR19.square_component_innerness
      n r eA hBasis hAbsolute hr i j rho alpha (D) hact N
  obtain ⟨R, hRirr, hRrest, hgen, hreturns⟩ := hconst B hinner hperiod
  refine ⟨(i,j), t, B, b, hb, hB2, R, hRirr, hRrest, ?_, ?_⟩
  · intro x
    simpa only [E2, square_generator_unit] using hgen x
  · exact hreturns b hb

end Feit.E8FiveOriginalSquareExtensionsR51
