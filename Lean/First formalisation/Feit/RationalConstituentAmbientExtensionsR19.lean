import Feit.RationalConstituentExtensionsR18
import Feit.CyclicRepresentationGeneratorR18

/-! A representation of the actual cyclic ambient group supplies the generator,
its covariance and its period. Whole ambient semilinear return supplies the
two compatibility laws needed for the SAME selected constituent extension. -/
noncomputable section
namespace Feit.RationalConstituentAmbientExtensionsR19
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

include hrest in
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
          (sigma : K ≃+* K) (S : V ≃ₛₗ[sigma.toRingHom] V)
          (nu : Ambient phi ⧸ normal phi →* Kˣ),
          RationalHeckeSemilinearR2.FixesRationalAction rho alpha sigma S →
          (∀ a x, S (E a x) =
            (nu (QuotientGroup.mk' (normal phi) a) : K) • E a (S x)) →
          ∃ U : W ≃ₛₗ[sigma.toRingHom] W,
            (∀ x, (t (U x) : V) = S (t x : V)) ∧
            ∀ a x, U (R a x) =
              (nu (QuotientGroup.mk' (normal phi) a) : K) • R a (U x) := by
  have hcov := CyclicRepresentationGeneratorR18.covariance phi rho E hrest
  have hperiod := CyclicRepresentationGeneratorR18.period phi E
  obtain ⟨k, t, hconst⟩ := RationalConstituentExtensionsR18.all_constituents
    n eA rho alpha (D) phi hcov hperiod tau j0 f hf
  refine ⟨k, t, ?_⟩
  intro B hinner hBp
  have hc : ∀ N : Matrix (n k) (n k) K,
      (D).val * (component n rho (matrixDecomposition n eA rho alpha) k N).toLinearMap *
        (D).inv = (component n rho (matrixDecomposition n eA rho alpha) k
          (B.val * N * B.inv)).toLinearMap := by
    intro N
    exact hinner N
  obtain ⟨R, hir, hR, hgen, hreturn⟩ := hconst B hc hBp
  refine ⟨R, hir, hR, hgen, ?_⟩
  intro b hb sigma S nu hFix hreturnE
  have hgroup (g : G) (x : V) : S (rho g x) = rho g (S x) := by
    have hx := hreturnE (SemidirectProduct.inl g) x
    have hq : QuotientGroup.mk' (normal phi) (SemidirectProduct.inl g) = 1 := by
      apply (quotientEquiv phi).injective
      rw [map_one, quotientEquiv_mk]
      rfl
    rw [hrest, hq, map_one, Units.val_one, one_smul] at hx
    exact hx
  have hgenerator (x : V) :
      S ((D).val x) = (nu (generator phi) : K) • (D).val (S x) := by
    exact hreturnE (generatorElement phi) x
  exact hreturn b hb sigma S nu hFix hgroup hgenerator

end Feit.RationalConstituentAmbientExtensionsR19
