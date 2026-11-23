import Feit.RationalConstituentAmbientExtensionsR19

/-! Assemble a supplied family of whole ambient coefficient responses after
choosing one extension of each original constituent. The responses themselves,
their semilinear maps and their quotient characters are retained verbatim. -/
noncomputable section
namespace Feit.RationalConstituentResponseExtensionsR19
open TensorProduct Representation StandardMatrixProductCornerR2
open RationalHeckeCornerR2 MatrixComponentRangeR14
open CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {K A G V W ι : Type*} [Field K] [CharZero K] [Ring A] [Algebra ℚ A]
  [Group G] [Finite G] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [Fintype ι] [DecidableEq ι] (n : ι → Type*)
  [∀ j, Fintype (n j)] [∀ j, DecidableEq (n j)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n) (rho : Representation K G V)
  (alpha : K ⊗[ℚ] A ≃ₐ[K] IntertwiningMap rho rho)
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
theorem all_constituents (j0 : ∀ k, n k) [IsIrreducible tau]
    (f : IntertwiningMap tau rho) (hf : f ≠ 0) :
    ∃ k, ∃ t : Representation.Equiv tau
        (rationalImage n eA rho alpha k (j0 k)).range.toRepresentation,
      ∀ (B : (Matrix (n k) (n k) K)ˣ)
        (hinner : ∀ N : Matrix (n k) (n k) K,
          (D).val.comp
            ((component n rho (matrixDecomposition n eA rho alpha) k N).toLinearMap.comp
              (D).inv) =
          (component n rho (matrixDecomposition n eA rho alpha) k
            (B.val * N * B.inv)).toLinearMap)
        (hBp : B ^ orderOf phi = 1),
      ∃ R : Representation K (Ambient phi) W,
        IsIrreducible R ∧
        (∀ g, R (SemidirectProduct.inl g) = tau g) ∧
        (∀ x, (t (R (generatorElement phi) x) : V) =
          (D).val (component n rho (matrixDecomposition n eA rho alpha) k B.inv (t x : V))) ∧
        ∀ (b : Matrix (n k) (n k) ℚ) (hb : B.val = b.map (algebraMap ℚ K))
          (sigma : K ≃+* K), Allowed sigma →
          ∃ response : Response sigma, ∃ U : W ≃ₛₗ[sigma.toRingHom] W,
            RationalHeckeSemilinearR2.FixesRationalAction rho alpha sigma (S sigma response) ∧
            (∀ x, (t (U x) : V) = S sigma response (t x : V)) ∧
            ∀ a x, U (R a x) =
              (nu sigma response (QuotientGroup.mk' (normal phi) a) : K) • R a (U x) := by
  obtain ⟨k, t, hconst⟩ := RationalConstituentAmbientExtensionsR19.all_constituents
    n eA rho alpha phi E hrest tau j0 f hf
  refine ⟨k, t, ?_⟩
  intro B hinner hBp
  obtain ⟨R, hir, hR, hgen, hreturn⟩ := hconst B hinner hBp
  refine ⟨R, hir, hR, hgen, ?_⟩
  intro b hb sigma hAllowed
  obtain ⟨response, hFix⟩ := hresponse sigma hAllowed
  obtain ⟨U, hU, hret⟩ :=
    hreturn b hb sigma (S sigma response) (nu sigma response) hFix (hreturnE sigma response)
  exact ⟨response, U, hFix, hU, hret⟩

end Feit.RationalConstituentResponseExtensionsR19
