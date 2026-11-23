import Feit.RationalConstituentResponseExtensionsR19
import Feit.TypeA4SelectedComponentCorrectionR19

/-! Construct the correction for an internally selected original constituent
from its explicit diagonal A4 tensor factor and original generator action.
One extension precedes every coefficient response; no correction properties
are assumed in place of the existing rational construction. -/
noncomputable section
namespace Feit.RationalA4ConstituentResponseExtensionsR19
open TensorProduct Representation StandardMatrixProductCornerR2
open RationalHeckeCornerR2 MatrixComponentRangeR14
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {A I : Type} [Ring A] [Algebra ℚ A]
  [Fintype I] [DecidableEq I] [Nonempty I]
  (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})
  (r : ℚ) (hr : r ≠ 0)
  (rhoA : CoxeterHeckePresentationR2.TypeA ℚ 5 (r ^ 2) →ₐ[ℚ] A)
  (hrhoA : Function.Surjective rhoA) (e : A ≃ₐ[ℚ] Matrix I I ℚ)

variable {K H G V W ι : Type*} [Field K] [CharZero K] [Ring H] [Algebra ℚ H]
  [Group G] [Finite G] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (eH : H ≃ₐ[ℚ] MatrixProduct (K := ℚ) n) (rho : Representation K G V)
  (alpha : K ⊗[ℚ] H ≃ₐ[K] IntertwiningMap rho rho)
  (phi : MulAut G) (E : Representation K (Ambient phi) V)
  (hrest : ∀ g, E (SemidirectProduct.inl g) = rho g)
  (tau : Representation K G W)

local notation "D" => Representation.asGroupHom E (generatorElement phi)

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

include hrest hresponse hreturnE in
theorem selected_diagonal (j0 : ∀ k, n k) [IsIrreducible tau]
    (f : IntertwiningMap tau rho) (hf : f ≠ 0) :
    ∃ k, ∃ t : Representation.Equiv tau
        (rationalImage n eH rho alpha k (j0 k)).range.toRepresentation,
      ∀ (eTensor : A ⊗[ℚ] A ≃ₐ[ℚ] Matrix (n k) (n k) ℚ),
      let B : (Matrix (n k) (n k) K)ˣ :=
        TypeA4SelectedComponentCorrectionR19.matrixUnit hBasis hAbsolute r hr rhoA hrhoA e eTensor
      (∀ x y : A,
        (D).val.comp
          ((component n rho (matrixDecomposition n eH rho alpha) k
            (TypeA4SelectedComponentCorrectionR19.rationalEmbedding eTensor
              (x ⊗ₜ[ℚ] y))).toLinearMap.comp (D).inv) =
        (component n rho (matrixDecomposition n eH rho alpha) k
          (TypeA4SelectedComponentCorrectionR19.rationalEmbedding eTensor
            (y ⊗ₜ[ℚ]
              ((TypeA4SplitTensorCorrectionR14.unit hBasis hAbsolute r hr rhoA hrhoA e).val *
                x * ((TypeA4SplitTensorCorrectionR14.unit
                  hBasis hAbsolute r hr rhoA hrhoA e)⁻¹).val)))).toLinearMap) →
      4 ∣ orderOf phi →
      ∃ R : Representation K (Ambient phi) W,
        IsIrreducible R ∧
        (∀ g, R (SemidirectProduct.inl g) = tau g) ∧
        (∀ x, (t (R (generatorElement phi) x) : V) =
          (D).val (component n rho (matrixDecomposition n eH rho alpha) k B.inv (t x : V))) ∧
        ∀ (sigma : K ≃+* K), Allowed sigma →
          ∃ response : Response sigma, ∃ U : W ≃ₛₗ[sigma.toRingHom] W,
            RationalHeckeSemilinearR2.FixesRationalAction rho alpha sigma (S sigma response) ∧
            (∀ x, (t (U x) : V) = S sigma response (t x : V)) ∧
            ∀ a x, U (R a x) =
              (nu sigma response (QuotientGroup.mk' (normal phi) a) : K) • R a (U x) := by
  obtain ⟨k, t, hconst⟩ := RationalConstituentResponseExtensionsR19.all_constituents
    n eH rho alpha phi E hrest tau Response S nu Allowed hresponse hreturnE j0 f hf
  refine ⟨k, t, ?_⟩
  intro eTensor B hdiag hm
  have hinner : ∀ N : Matrix (n k) (n k) K,
      (D).val.comp
        ((component n rho (matrixDecomposition n eH rho alpha) k N).toLinearMap.comp
          (D).inv) =
      (component n rho (matrixDecomposition n eH rho alpha) k
        (B.val * N * B.inv)).toLinearMap := by
    intro N
    exact TypeA4SelectedComponentCorrectionR19.component_innerness
      hBasis hAbsolute r hr rhoA hrhoA e n eH rho alpha k (D) eTensor hdiag N
  have hperiod : B ^ orderOf phi = 1 :=
    TypeA4SelectedComponentCorrectionR19.matrixUnit_period
      hBasis hAbsolute r hr rhoA hrhoA e eTensor (orderOf phi) hm
  have hb : B.val =
      (eTensor (TypeA4SplitTensorCorrectionR14.correctionUnit
        hBasis hAbsolute r hr rhoA hrhoA e).val).map (algebraMap ℚ K) :=
    TypeA4SelectedComponentCorrectionR19.matrixUnit_rational
      hBasis hAbsolute r hr rhoA hrhoA e eTensor
  obtain ⟨R, hir, hrestR, hgen, hreturn⟩ := hconst B hinner hperiod
  exact ⟨R, hir, hrestR, hgen, hreturn _ hb⟩

end Feit.RationalA4ConstituentResponseExtensionsR19
