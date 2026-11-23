import Feit.E8FiveOriginalSubsystemNormalizerR55
import Feit.E8FiveOriginalPointRootKernelR55
import Feit.E8RealOddOriginalLangFixedR50

/-! The SAME original s and constructed positive n0/e enter ambient Lang.
The target is (n0^e)^-1, so its witness conjugates the GIVEN point to an
actual Frobenius-fixed point. No independent point/model is selected, and
no fixedness or group fourth power of n0 is assumed or concluded. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8FiveOriginalRationalPointR55
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4LatticeDiscriminantR20 TypeA4LatticeOppositionR20
open TypeA4PairPositiveLiftR20 TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21
open E8A4OriginalLatticeCoordinatesR50 E8A4OriginalNegativeGlueR50
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open FiniteModelSteinbergGeneralR11

private theorem same_point_fixed {G : Type*} [Group G]
    (sigma : G →* G) (s n b : G)
    (hpoint : sigma s = n * s * n⁻¹)
    (hLang : b⁻¹ * sigma b = n⁻¹) :
    sigma (b * s * b⁻¹) = b * s * b⁻¹ := by
  have hb : sigma b = b * n⁻¹ := by
    calc
      sigma b = b * (b⁻¹ * sigma b) := by group
      _ = b * n⁻¹ := by rw [hLang]
  rw [map_mul, map_mul, map_inv, hb, hpoint]
  group

variable {G : Type} [Group G] (T : Subgroup G) (L : AddSubgroup WeightPair)
  (hroot : rootPair ≤ L)
  (hself : ∀ x : WeightPair, x ∈ L ↔
    ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ))
  (basis : glued ≃+ L) (reflection : Fin 8 → Equiv.Perm L)
  (hreflection : ∀ i x, basis (simpleReflection i x) = reflection i (basis x))
  (roots : Set L) (hbase : ∀ i, basis (basisRoot i).val ∈ roots)
  (hstable : ∀ i x, x ∈ roots → reflection i x ∈ roots)
  (hcoverage : ∀ x ∈ roots, ∃ w : List (Fin 8), ∃ i : Fin 8,
    x = E8A4OriginalRootTransportR50.originalWord reflection w (basis (basisRoot i).val))
  (hnorm : ∀ x : glued, pairForm (basis x).val (basis x).val = pairForm x.val x.val)
  (weyl : Subgroup.normalizer (T : Set G) →* Equiv.Perm L)
  (pairing : L → L → ℤ)
  (hpairing : ∀ x y : L, (pairing x y : ℚ) = pairForm x.val y.val)
  (hrootRepresentative : ∀ r ∈ roots, ∃ n : Subgroup.normalizer (T : Set G),
    ∀ x : L, weyl n x = x - pairing r x • r)
  {K : Type} [Field K]
  (evaluation : T ≃* Multiplicative (L →+ Additive Kˣ))
  (F : T →* T) (p : ℕ)
  (hF : ∀ t x, (evaluation (F t)).toAdd x = p • (evaluation t).toAdd x)
  (hcovariance : ∀ n t x,
    (evaluation (T.normalizerMonoidHom n t)).toAdd (weyl n x) =
      (evaluation t).toAdd x)
  (s : T) (horder : orderOf s = 5)
  (hrootKernel : rootPair.comap L.subtype ≤ ((evaluation s).toAdd).ker)
  (hp : orderOf (p : ZMod 5) = 4)

variable (X : Subgroup G) (U : L → Subgroup G)
  (hX : X = T ⊔ ⨆ r : {x : L // x ∈ roots ∧ x.val ∈ rootPair}, U r.val)
  (hrootCovariance : ∀ n : Subgroup.normalizer (T : Set G), ∀ r : L,
    r ∈ roots → (U r).map (MulAut.conj n.val).toMonoidHom = U (weyl n r))

variable (k : Type) [Field k] [Fintype k] [Algebra k K] [IsAlgClosed K]
  (Galg : Grp (Over (Spec (CommRingCat.of K)))) (sigmaG : End Galg)
  (eG : (base K ⟶ Galg.X) ≃* G) (sigma : G →* G)
  (hforward : ∀ x, eG (pointEnd K sigmaG x) = sigma (eG x))
  (hLang : LangStatement)
  (hDomain : FiniteModelSteinbergR11.Domain k K Galg sigmaG)
  (hrestriction : ∀ t : T, sigma (t : G) = (F t : G))

include hroot hself hreflection hbase hstable hcoverage hnorm hpairing
  hrootRepresentative hF hcovariance horder hrootKernel hp hX hrootCovariance
  hforward hLang hDomain hrestriction in
/-- One original positive normalizer, its original orientation exponent and
one actual ambient Lang witness give the rational conjugate of the SAME s. -/
theorem exists_original_rational_parameter :
    ((evaluation s).toAdd).ker = rootPair.comap L.subtype ∧
    ∃ n0 : Subgroup.normalizer (T : Set G),
      (∀ x : L, (weyl n0 x).val = positiveLift x.val) ∧
      weyl n0 ^ 4 = 1 ∧
      n0.val ∈ Subgroup.normalizer (X : Set G) ∧
      ∃ e : ℕ, (e = 1 ∨ e = 3) ∧
        (∀ x : L, PositivePairRoot x.val →
          PositivePairRoot (weyl (n0 ^ e) x).val) ∧
        (n0 ^ e).val ∈ Subgroup.normalizer (X : Set G) ∧
        F s = T.normalizerMonoidHom (n0 ^ e) s ∧
        ∃ b : G, b⁻¹ * sigma b = (n0 ^ e).val⁻¹ ∧
          sigma (b * (s : G) * b⁻¹) = b * (s : G) * b⁻¹ ∧
          orderOf (b * (s : G) * b⁻¹) = 5 := by
  have hk := E8FiveOriginalPointRootKernelR55.original_point_kernel
    T L hroot hself evaluation s horder hrootKernel
  obtain ⟨n0, hn0, hfour, hnX, e, he, hpositive, heX, hpoint⟩ :=
    E8FiveOriginalSubsystemNormalizerR55.exists_original_positive_subsystem_frobenius_correction
      T L hroot hself basis reflection hreflection roots hbase hstable hcoverage
      hnorm weyl pairing hpairing hrootRepresentative evaluation F p hF hcovariance
      s horder hrootKernel hp X U hX hrootCovariance
  let eTop : (base K ⟶ Galg.X) ≃* (⊤ : Subgroup G) :=
    eG.trans Subgroup.topEquiv.symm
  have hTop : ∀ x, (eTop (pointEnd K sigmaG x) : G) = sigma (eTop x) :=
    hforward
  obtain ⟨b, _, hb⟩ := E8RealOddOriginalLangFixedR50.original_kernel_lang
    k K Galg sigmaG (⊤ : Subgroup G) eTop sigma hTop hLang hDomain
    (n0 ^ e).val⁻¹ (by trivial)
  have hambient : sigma (s : G) = (n0 ^ e).val * (s : G) * (n0 ^ e).val⁻¹ := by
    rw [hrestriction]
    exact congrArg (fun t : T => (t : G)) hpoint
  refine ⟨hk, n0, hn0, hfour, hnX, e, he, hpositive, heX, hpoint,
    b, hb, same_point_fixed sigma (s : G) (n0 ^ e).val b hambient hb, ?_⟩
  exact ((MulAut.conj b).orderOf_eq (s : G)).trans
    ((orderOf_injective T.subtype Subtype.val_injective s).trans horder)

end Feit.E8FiveOriginalRationalPointR55
