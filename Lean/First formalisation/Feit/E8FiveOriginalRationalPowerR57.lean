import Feit.E8FiveOriginalRationalConjugacyR56
import Feit.E8RealOddOriginalConjugatorNormalizerR50

/-! Construct an actual rational p-power normalizer of the SAME original
order-five parameter for each positive Frobenius iterate. The geometric
conjugator is derived from the ONE selected n0/e/b and actual torus evaluation;
the parent centralizer correction makes it rational without changing its
target. No rational transporter, finite form or Jordan outcome is supplied.
Original algebraic/root/model and canonical-character applicability remain. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8FiveOriginalRationalPowerR57
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4LatticeDiscriminantR20 TypeA4LatticeOppositionR20
open TypeA4PairPositiveLiftR20 TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21
open E8A4OriginalLatticeCoordinatesR50 E8A4OriginalNegativeGlueR50
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open FiniteModelSteinbergGeneralR11

private theorem torus_power_from_evaluation
    {T A K : Type*} [Group T] [AddCommGroup A] [Field K]
    (evaluation : T ≃* Multiplicative (A →+ Additive Kˣ))
    (F : T →* T) (p : ℕ)
    (hF : ∀ t x, (evaluation (F t)).toAdd x = p • (evaluation t).toAdd x)
    (s : T) : F s = s ^ p := by
  apply evaluation.injective
  rw [map_pow]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  apply AddMonoidHom.ext
  intro x
  exact hF s x

private theorem coprime_five (p : ℕ) (hp : orderOf (p : ZMod 5) = 4) :
    p.Coprime 5 := by
  letI : Fact (1 < 5) := ⟨by decide⟩
  apply Nat.Coprime.symm
  apply Nat.prime_five.coprime_iff_not_dvd.mpr
  intro hd
  have hz : (p : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff p 5).mpr hd
  rw [hz, orderOf_zero] at hp
  norm_num at hp

private theorem rational_power_from_same_correction
    {G : Type*} [Group G] (sigma : G →* G) (p : ℕ)
    (s n b : G) (hn : n * s * n⁻¹ = s ^ p)
    (hfixed : sigma (b * s * b⁻¹) = b * s * b⁻¹)
    (horder : orderOf (b * s * b⁻¹) = 5)
    (hp : orderOf (p : ZMod 5) = 4)
    (hcorrection : ∀ f : ℕ, 0 < f → ∀ g : G,
      sigma^[f] (g * (b * s * b⁻¹) * g⁻¹) = g * (b * s * b⁻¹) * g⁻¹ →
      ∃ r : G, sigma^[f] r = r ∧
        r * (b * s * b⁻¹) * r⁻¹ = g * (b * s * b⁻¹) * g⁻¹) :
    ∀ f : ℕ, 0 < f → ∃ r : G, sigma^[f] r = r ∧
      r * (b * s * b⁻¹) * r⁻¹ = (b * s * b⁻¹) ^ p ∧
      r ∈ Subgroup.normalizer
        (Subgroup.centralizer ({b * s * b⁻¹} : Set G) : Set G) := by
  let t := b * s * b⁻¹
  let g := b * n * b⁻¹
  have hg : g * t * g⁻¹ = t ^ p := by
    have h := congrArg (MulAut.conj b) hn
    simpa only [map_mul, map_inv, map_pow, MulAut.conj_apply, t, g] using h
  have htfixed : sigma t = t := hfixed
  have htorder : orderOf t = 5 := horder
  have hpowfixed : sigma (t ^ p) = t ^ p := by
    rw [map_pow, htfixed]
  have hcoprime : p.Coprime (orderOf t) := by
    rw [htorder]
    exact coprime_five p hp
  intro f hf
  have htarget : sigma^[f] (g * t * g⁻¹) = g * t * g⁻¹ := by
    rw [hg]
    exact Function.iterate_fixed hpowfixed f
  obtain ⟨r, hr, hconj⟩ := hcorrection f hf g htarget
  have hpower : r * t * r⁻¹ = t ^ p := hconj.trans hg
  have hinverse : r⁻¹ * t ^ p * r = t := by
    rw [← hpower]
    group
  refine ⟨r, hr, hpower, ?_⟩
  exact E8RealOddOriginalConjugatorNormalizerR50.original_inverse_conjugator_normalizes
    (Subgroup.centralizer ({t} : Set G)) (t ^ p) t r
    (E8RealOddOriginalConjugatorNormalizerR50.original_coprime_power_centralizer
      t p hcoprime) rfl hinverse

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
/-- The original positive normalizer produces a rational p-power actor
for every positive iterate on the SAME selected parameter. -/
theorem exists_original_rational_power_normalizers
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
            ∀ f : ℕ, 0 < f → ∃ r : G, sigma^[f] r = r ∧
              r * (b * (s : G) * b⁻¹) * r⁻¹ = (b * (s : G) * b⁻¹) ^ p ∧
              r ∈ Subgroup.normalizer
                (Subgroup.centralizer ({b * (s : G) * b⁻¹} : Set G) : Set G) := by
  obtain ⟨hcentralizer, hk, n0, hn0, hfour, hnX, e, he, hpositive, heX,
      hpoint, b, hb, hfixed, horderb, hcentralizerb, hrootfamilyb,
      H, i, tau, hi, hred, hcent, htau, hconn, hmodel, hcorrection⟩ :=
    E8FiveOriginalRationalConjugacyR56.exists_original_fixed_conjugators
      T L hroot hself basis reflection hreflection roots hbase hstable hcoverage
      hnorm weyl pairing hpairing hrootRepresentative evaluation F p hF hcovariance
      s horder hrootKernel hp X U hX hrootCovariance k Galg sigmaG eG sigma
      hforward hLang hDomain hrestriction hcentralizerGeneration
      hsource hconnected hmodelSource haffine hfive
  refine ⟨hcentralizer, hk, n0, hn0, hfour, hnX, e, he, hpositive, heX,
    hpoint, b, hb, hfixed, horderb, hcentralizerb, hrootfamilyb,
    H, i, tau, hi, hred, hcent, htau, hconn, hmodel, ?_⟩
  have hn : (n0 ^ e).val * (s : G) * (n0 ^ e).val⁻¹ = (s : G) ^ p := by
    have hs : F s = s ^ p := torus_power_from_evaluation evaluation F p hF s
    have h := congrArg (fun z : T => (z : G)) (hpoint.symm.trans hs)
    exact h
  exact rational_power_from_same_correction sigma p (s : G) (n0 ^ e).val b
    hn hfixed horderb hp hcorrection

end Feit.E8FiveOriginalRationalPowerR57
