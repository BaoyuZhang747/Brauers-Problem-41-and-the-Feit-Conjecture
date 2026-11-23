import Feit.E8FiveTensorSquareSourceR54
import Feit.RationalA4TensorWitnessR21

/-! A checked-interface adapter for the prescribed-return E8 application.
The rational realization is constructed from the SAME Psi. No second tensor
model or normalization family is chosen. The original tensor witness is already
provided by the retained R63 original application; that application and its
actual coefficient responses must be attached in the next source module.
This adapter alone is not an original E8 or prescribed-character conclusion. -/
noncomputable section
set_option Elab.async false
open scoped TensorProduct Classical
namespace Feit.E8WitnessSquareExtensionsR69
open Representation CoxeterHeckePresentationR2
open RationalHeckeCornerR2 MatrixComponentRangeR14
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

local instance {K : Type*} [Field K] (sigma : K ≃+* K) :
    RingHomInvPair sigma.toRingHom sigma.symm.toRingHom := RingHomInvPair.of_ringEquiv sigma
local instance {K : Type*} [Field K] (sigma : K ≃+* K) :
    RingHomInvPair sigma.symm.toRingHom sigma.toRingHom := RingHomInvPair.of_ringEquiv_symm sigma

-- This exact private provider was identified in the accepted R54 source and R68 map.
local macro "e8TensorSquarePrivate" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.E8FiveTensorSquareSourceR54
    `Feit.E8FiveTensorSquareSourceR54.tensor_square_extensions)).raw⟩

theorem square_extensions_of_witness
    (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
    (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})
    {K G V κ : Type*} [Field K] [CharZero K] [Group G] [Finite G]
    [AddCommGroup V] [Module K V]
    (mat : CoxeterMatrix κ) (param : κ → ℚ) (s : ℚ)
    (rho0 : Representation K G V)
    (Psi : CoxeterHeckePresentationR2.Algebra K mat (fun i => (param i : K)) ≃ₐ[K]
      IntertwiningMap rho0 rho0)
    (phi : MulAut G) (E : Representation K (Ambient phi) V)
    (hrest : ∀ g, E (SemidirectProduct.inl g) = rho0 g)
    (Response : (K ≃+* K) → Type*)
    (S : ∀ sigma, Response sigma → V ≃ₛₗ[sigma.toRingHom] V)
    (nu : ∀ sigma, Response sigma → Ambient phi ⧸ normal phi →* Kˣ)
    (Allowed : (K ≃+* K) → Prop)
    (hresponse : ∀ sigma, Allowed sigma →
      ∃ response, RationalHeckeSemilinearR2.FixesRationalAction rho0 (HeckeRationalActionRecognitionR18.rationalEquiv K mat param rho0 Psi) sigma (S sigma response))
    (hreturnE : ∀ sigma response a x, S sigma response (E a x) =
      (nu sigma response (QuotientGroup.mk' (normal phi) a) : K) • E a (S sigma response x))
    (hTensorWitness : Nonempty (RationalA4TensorWitnessR21.Witness K mat param rho0 Psi s
      (Representation.asGroupHom E (generatorElement phi)))) :
    ∃ hs : s ≠ 0,
    ∃ eH : CoxeterHeckePresentationR2.Algebra ℚ mat param ≃ₐ[ℚ]
      (TypeA ℚ 5 (s ^ 2) ⊗[ℚ] TypeA ℚ 5 (s ^ 2)),
    (∀ i, param i = s ^ 2) ∧
    let alphaT := (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eH.symm).trans (HeckeRationalActionRecognitionR18.rationalEquiv K mat param rho0 Psi)
    let genUnit := Representation.asGroupHom E (generatorElement phi)
    RationalA4TensorActionR19.Holds s hs rho0 alphaT genUnit ∧
    (4 ∣ orderOf phi →
    ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
      ∃ eA : TypeA ℚ 5 (s ^ 2) ≃ₐ[ℚ]
          ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℚ,
        let n := fun i => Fin (d i)
        let pn := fun k : Fin m × Fin m => n k.1 × n k.2
        let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
        let Phi := matrixDecomposition pn ET rho0 alphaT
        ∃ j0 : ∀ k, pn k,
        ∀ {W : Type*} [AddCommGroup W] [Module K W]
          (tau : Representation K G W) [IsIrreducible tau]
          (f : IntertwiningMap tau rho0), f ≠ 0 →
        ∃ k, ∃ t : Representation.Equiv tau
            (rationalImage pn ET rho0 alphaT k (j0 k)).range.toRepresentation,
          ∃ B : (Matrix (pn k) (pn k) K)ˣ,
            ∃ b : Matrix (pn k) (pn k) ℚ,
              B.val = b.map (algebraMap ℚ K) ∧ B ^ 2 = 1 ∧
              ∃ R : Representation K (Ambient (phi ^ 2)) W,
                IsIrreducible R ∧
                (∀ g, R (SemidirectProduct.inl g) = tau g) ∧
                (∀ x, (t (R (generatorElement (phi ^ 2)) x) : V) =
                  ((genUnit) ^ 2).val (component pn rho0 Phi k B.inv (t x : V))) ∧
                ∀ (sigma : K ≃+* K), Allowed sigma →
                  ∃ response : Response sigma, ∃ U : W ≃ₛₗ[sigma.toRingHom] W,
                    RationalHeckeSemilinearR2.FixesRationalAction
                      rho0 alphaT sigma (S sigma response) ∧
                    (∀ x, (t (U x) : V) = S sigma response (t x : V)) ∧
                    ∀ a x, U (R a x) =
                      (CyclicSquareAmbientR19.restrictedCharacter phi (nu sigma response)
                        (QuotientGroup.mk' (normal (phi ^ 2)) a) : K) •
                        R a (U x)) := by
  exact e8TensorSquarePrivate hBasis hAbsolute mat param s rho0
    (HeckeRationalActionRecognitionR18.rationalEquiv K mat param rho0 Psi)
    phi E hrest Response S nu Allowed hresponse hreturnE
    (hTensorWitness.elim fun tensor =>
      ⟨tensor.nonzero, tensor.decomposition, tensor.parameters, tensor.action⟩)

end Feit.E8WitnessSquareExtensionsR69
