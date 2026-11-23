import Feit.E8FiveOriginalRationalPowerR57
import Feit.E8OriginalCentralizerFixedPointsR57

/-! Original same-H attachment. Select n0/e/b/s/H/i/tau exactly once through
the actual rational-power producer; apply the fixed-centralizer inclusion to
those witnesses. No finite Carter form or Jordan/HC outcome is an input.
Both direct parents require final actual acceptance before admission. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8FiveOriginalFinitePointsR57
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4LatticeDiscriminantR20 TypeA4LatticeOppositionR20
open TypeA4PairPositiveLiftR20 TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21
open E8A4OriginalLatticeCoordinatesR50 E8A4OriginalNegativeGlueR50
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open FiniteModelSteinbergGeneralR11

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

variable (k : Type) [Field k] [Fintype k] [Algebra k K] [hAlg : Algebra.IsAlgebraic k K] [IsAlgClosed K]
  (Galg : Grp (Over (Spec (CommRingCat.of K)))) (sigmaG : End Galg)
  (eG : (base K ⟶ Galg.X) ≃* G) (sigma : G →* G)
  (hforward : ∀ x, eG (pointEnd K sigmaG x) = sigma (eG x))
  (hLang : LangStatement)
  (hDomain : FiniteModelSteinbergR11.Domain k K Galg sigmaG)
  (hrestriction : ∀ t : T, sigma (t : G) = (F t : G))

variable
  (hcentralizerGeneration : ∀ t : T,
    Subgroup.centralizer ({(t : G)} : Set G) =
      T ⊔ ⨆ r : {x : L // x ∈ roots ∧ ((evaluation t).toAdd x).toMul = 1}, U r.val)

include hroot hself hreflection hbase hstable hcoverage hnorm hpairing
  hrootRepresentative hF hcovariance horder hrootKernel hp hX hrootCovariance
  hforward hLang hDomain hrestriction hcentralizerGeneration hAlg in
/-- Retain the SAME centralizer scheme and parameter while constructing its
literal fixed-point isomorphism and rational p-power normalizers. -/
theorem exists_original_finite_centralizer_points
    (hsource : ConnectedCentralizerFiniteModelStatementR56.PrimeToCharacteristicCentralizerStatement)
    (hconnected : E8OriginalCentralizerTransportR56.OriginalTorusCentralizerConnectedness
      K G T Galg eG)
    (hmodelSource : ConnectedCentralizerFiniteModelStatementR56.StableConnectedSubgroupFiniteModelStatement)
    (haffine : IsAffine Galg.X.left) (hfive : (5 : K) ≠ 0) :
    Subgroup.centralizer ({(s : G)} : Set G) = X ∧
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
          orderOf (b * (s : G) * b⁻¹) = 5 ∧
          Subgroup.centralizer ({b * (s : G) * b⁻¹} : Set G) =
            X.map (MulAut.conj b).toMonoidHom ∧
          X.map (MulAut.conj b).toMonoidHom =
            T.map (MulAut.conj b).toMonoidHom ⊔
              ⨆ r : {x : L // x ∈ roots ∧ x.val ∈ rootPair},
                (U r.val).map (MulAut.conj b).toMonoidHom ∧
          ∃ (H : Grp (Over (Spec (CommRingCat.of K))))
            (i : H ⟶ Galg) (tau : End H),
            IsClosedImmersion i.hom.hom.left ∧
            AlgebraicGeometry.IsReduced H.X.left ∧
            ConnectedCentralizerFiniteModelStatementR56.IsCentralizer K Galg H
              (eG.symm (b * (s : G) * b⁻¹)) i ∧
            tau ≫ i = i ≫ sigmaG ∧ ConnectedSpace H.X.left ∧
            ConnectedCentralizerFiniteModelStatementR56.HasFiniteModel K H tau ∧
            (∀ f : ℕ, ∃ q : EndomorphismFixedPeriodR11.fixed (pointEnd K tau) f ≃*
                ↥(Subgroup.centralizer ({b * (s : G) * b⁻¹} : Set G) ⊓
                  EndomorphismFixedPeriodR11.fixed sigma f),
              ∀ x, (q x : G) = eG (GroupSchemeNormTransportR12.pointMap K i x.val)) ∧
            ∀ f : ℕ, 0 < f → ∃ r : G, sigma^[f] r = r ∧
              r * (b * (s : G) * b⁻¹) * r⁻¹ = (b * (s : G) * b⁻¹) ^ p ∧
              r ∈ Subgroup.normalizer
                (Subgroup.centralizer ({b * (s : G) * b⁻¹} : Set G) : Set G) := by
  obtain ⟨hcentralizer, hk, n0, hn0, hfour, hnX, e, he, hpositive, heX,
      hpoint, b, hb, hfixed, horderb, hcentralizerb, hrootfamilyb,
      H, i, tau, hi, hred, hcent, htau, hconn, hmodel, hpower⟩ :=
    E8FiveOriginalRationalPowerR57.exists_original_rational_power_normalizers
      T L hroot hself basis reflection hreflection roots hbase hstable hcoverage
      hnorm weyl pairing hpairing hrootRepresentative evaluation F p hF hcovariance
      s horder hrootKernel hp X U hX hrootCovariance k Galg sigmaG eG sigma
      hforward hLang hDomain hrestriction hcentralizerGeneration
      hsource hconnected hmodelSource haffine hfive
  refine ⟨hcentralizer, hk, n0, hn0, hfour, hnX, e, he, hpositive, heX,
    hpoint, b, hb, hfixed, horderb, hcentralizerb, hrootfamilyb,
    H, i, tau, hi, hred, hcent, htau, hconn, hmodel, ?_, hpower⟩
  intro f
  exact E8OriginalCentralizerFixedPointsR57.exists_fixed_centralizer_equiv
    K Galg H sigmaG tau i hi eG sigma hforward (b * (s : G) * b⁻¹) hcent htau f

end Feit.E8FiveOriginalFinitePointsR57
