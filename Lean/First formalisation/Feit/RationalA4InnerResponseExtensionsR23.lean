import Feit.RationalA4SplitResponseExtensionsR19

/-! Retain the full inner-action certificate at the existing single correction
selection. The same B and its proof construct one R before every response.
This strengthens that construction; it does not identify B or R inside an
arbitrary previously selected existential constituent witness. -/
noncomputable section
open scoped TensorProduct
namespace Feit.RationalA4InnerResponseExtensionsR23
open Representation CoxeterHeckePresentationR2
open RationalHeckeCornerR2 MatrixComponentRangeR14
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable (hBasis : HeckeCoxeterBasisInputR2.TypeABasisInput.{0})
  (hAbsolute : HeckeAbsoluteSimpleInputR2.TypeAAbsoluteSimpleInput.{0,0})
  (r : ℚ) (hr : r ≠ 0)
  {K G V : Type*} [Field K] [CharZero K] [Group G] [Finite G]
  [AddCommGroup V] [Module K V]
  (rho : Representation K G V)
  (alpha : K ⊗[ℚ] (TypeA ℚ 5 (r ^ 2) ⊗[ℚ] TypeA ℚ 5 (r ^ 2)) ≃ₐ[K]
    IntertwiningMap rho rho)
  (phi : MulAut G) (E : Representation K (Ambient phi) V)
  (hrest : ∀ g, E (SemidirectProduct.inl g) = rho g)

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

include hBasis hAbsolute hrest hresponse hreturnE in
theorem exists_split_diagonal_extensions_with_innerness
    (hact : ∀ a b : TypeA ℚ 5 (r ^ 2),
      (D).val * (SourceHeckeCornerR2.image rho alpha (a ⊗ₜ[ℚ] b)).toLinearMap * (D).inv =
        (SourceHeckeCornerR2.image rho alpha
          (b ⊗ₜ[ℚ]
            ((TypeA4LongestWordUnitR13.deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).val * a *
              (TypeA4LongestWordUnitR13.deltaUnit (r ^ 2) (pow_ne_zero 2 hr)).inv))).toLinearMap)
    (hfour : 4 ∣ orderOf phi) :
    ∃ (m : ℕ) (d : Fin m → ℕ), (∀ i, NeZero (d i)) ∧
      ∃ eA : TypeA ℚ 5 (r ^ 2) ≃ₐ[ℚ]
          ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℚ,
        let n := fun i => Fin (d i)
        let pn := fun k : Fin m × Fin m => n k.1 × n k.2
        let ET := SplitMatrixTensorR2.tensorOfDecompositions ℚ n n eA eA
        let Phi := matrixDecomposition pn ET rho alpha
        ∃ j0 : ∀ k, pn k,
        ∀ {W : Type*} [AddCommGroup W] [Module K W]
          (tau : Representation K G W) [IsIrreducible tau]
          (f : IntertwiningMap tau rho), f ≠ 0 →
        ∃ k, ∃ t : Representation.Equiv tau
            (rationalImage pn ET rho alpha k (j0 k)).range.toRepresentation,
          k.1 = k.2 →
          ∃ B : (Matrix (pn k) (pn k) K)ˣ,
            ∃ b : Matrix (pn k) (pn k) ℚ,
              B.val = b.map (algebraMap ℚ K) ∧ B ^ 4 = 1 ∧
              (∀ N : Matrix (pn k) (pn k) K,
                (D).val * (component pn rho Phi k N).toLinearMap * (D).inv =
                  (component pn rho Phi k (B.val * N * B.inv)).toLinearMap) ∧
              ∃ R : Representation K (Ambient phi) W,
                IsIrreducible R ∧
                (∀ g, R (SemidirectProduct.inl g) = tau g) ∧
                (∀ x, (t (R (generatorElement phi) x) : V) =
                  (D).val (component pn rho Phi k B.inv (t x : V))) ∧
                ∀ (sigma : K ≃+* K), Allowed sigma →
                  ∃ response : Response sigma, ∃ U : W ≃ₛₗ[sigma.toRingHom] W,
                    RationalHeckeSemilinearR2.FixesRationalAction
                      rho alpha sigma (S sigma response) ∧
                    (∀ x, (t (U x) : V) = S sigma response (t x : V)) ∧
                    ∀ a x, U (R a x) =
                      (nu sigma response (QuotientGroup.mk' (normal phi) a) : K) •
                        R a (U x) := by
  obtain ⟨m, d, hd, eA, hcorr⟩ :=
    TypeA4OriginalDiagonalExistenceR19.exists_original_diagonal_corrections
      hBasis hAbsolute r hr rho alpha (D) hact
  refine ⟨m, d, hd, eA, ?_⟩
  intro n pn ET Phi
  letI : ∀ i, NeZero (d i) := hd
  let j0 : ∀ k : Fin m × Fin m, pn k := fun _ => (0, 0)
  refine ⟨j0, ?_⟩
  intro W hW hmod tau hirr f hf
  obtain ⟨⟨i, j⟩, t, hconst⟩ := RationalConstituentResponseExtensionsR19.all_constituents
    (A := TypeA ℚ 5 (r ^ 2) ⊗[ℚ] TypeA ℚ 5 (r ^ 2)) (K := K)
    pn ET rho alpha phi E hrest tau Response S nu Allowed hresponse hreturnE j0 f hf
  refine ⟨(i, j), t, ?_⟩
  intro hdiag
  change i = j at hdiag
  subst j
  obtain ⟨B, b, hb, hBfour, hinner⟩ := hcorr i
  have hperiod : B ^ orderOf phi = 1 := by
    obtain ⟨s, hs⟩ := hfour
    rw [hs, pow_mul, hBfour, one_pow]
  obtain ⟨R, hRirr, hRrest, hgen, hreturn⟩ :=
    hconst B (fun N => hinner N) hperiod
  exact ⟨B, b, hb, hBfour, hinner, R, hRirr, hRrest, hgen, hreturn b hb⟩

end Feit.RationalA4InnerResponseExtensionsR23
