import Feit.E8FiveOriginalConnectedCentralizerR56
import Feit.E8OriginalCentralizerRationalConjugacyR56
import Feit.FiniteModelSteinbergPowerR11

/-! Preserve the single original n0/e/b/s selection and its actual connected
scheme centralizer. For EVERY given geometric conjugator carrying that same
rational parameter to a point fixed by ANY specified positive iterate, derive a rational conjugator
with exactly that target. No separate centralizer model, Lang witness or
rational transporter is a premise. Original E8/root/finite-form/character
population and the actual geometric conjugacy application remain separate. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8FiveOriginalRationalConjugacyR56
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4LatticeDiscriminantR20 TypeA4LatticeOppositionR20
open TypeA4PairPositiveLiftR20 TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21
open E8A4OriginalLatticeCoordinatesR50 E8A4OriginalNegativeGlueR50
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open FiniteModelSteinbergGeneralR11

private theorem inclusion_power
    {K : Type} [Field K]
    (G H : Grp (Over (Spec (CommRingCat.of K))))
    (sigma : End G) (tau : End H) (i : H ⟶ G)
    (h : tau ≫ i = i ≫ sigma) (f : ℕ) :
    (tau ^ f) ≫ i = i ≫ (sigma ^ f) := by
  induction f with
  | zero => simp only [pow_zero, End.one_def, Category.id_comp, Category.comp_id]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change (tau ≫ (tau ^ n)) ≫ i = i ≫ (sigma ≫ (sigma ^ n))
    calc
      (tau ≫ (tau ^ n)) ≫ i = tau ≫ ((tau ^ n) ≫ i) := Category.assoc _ _ _
      _ = tau ≫ (i ≫ (sigma ^ n)) := by rw [ih]
      _ = (tau ≫ i) ≫ (sigma ^ n) := (Category.assoc _ _ _).symm
      _ = (i ≫ sigma) ≫ (sigma ^ n) := by rw [h]
      _ = i ≫ (sigma ≫ (sigma ^ n)) := Category.assoc _ _ _

private theorem model_power
    {K : Type} [Field K] (H : Grp (Over (Spec (CommRingCat.of K))))
    (tau : End H)
    (h : ConnectedCentralizerFiniteModelStatementR56.HasFiniteModel K H tau)
    (f : ℕ) (hf : 0 < f) :
    ConnectedCentralizerFiniteModelStatementR56.HasFiniteModel K H (tau ^ f) := by
  rcases h with ⟨kH, fieldH, finiteH, algebraH, hH⟩
  letI : Field kH := fieldH
  letI : Fintype kH := finiteH
  letI : Algebra kH K := algebraH
  exact ⟨kH, fieldH, finiteH, algebraH,
    FiniteModelSteinbergPowerR11.domain_power kH K H tau hH f hf⟩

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
/-- All original data are selected once; every prescribed rational conjugate
of that SAME parameter has a transporter in the actual fixed-point group. -/
theorem exists_original_fixed_conjugators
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
            ∀ f : ℕ, 0 < f → ∀ g : G,
              sigma^[f] (g * (b * (s : G) * b⁻¹) * g⁻¹) =
                g * (b * (s : G) * b⁻¹) * g⁻¹ →
              ∃ r : G, sigma^[f] r = r ∧
                r * (b * (s : G) * b⁻¹) * r⁻¹ =
                  g * (b * (s : G) * b⁻¹) * g⁻¹ := by
  obtain ⟨hcentralizer, hk, n0, hn0, hfour, hnX, e, he, hpositive, heX,
      hpoint, b, hb, hfixed, horderb, hcentralizerb, hrootfamilyb,
      H, i, tau, hi, hred, hcent, htau, hconn, hmodel⟩ :=
    E8FiveOriginalConnectedCentralizerR56.exists_original_connected_finite_centralizer
      T L hroot hself basis reflection hreflection roots hbase hstable hcoverage
      hnorm weyl pairing hpairing hrootRepresentative evaluation F p hF hcovariance
      s horder hrootKernel hp X U hX hrootCovariance k Galg sigmaG eG sigma
      hforward hLang hDomain hrestriction hcentralizerGeneration
      hsource hconnected hmodelSource haffine hfive
  refine ⟨hcentralizer, hk, n0, hn0, hfour, hnX, e, he, hpositive, heX,
    hpoint, b, hb, hfixed, horderb, hcentralizerb, hrootfamilyb,
    H, i, tau, hi, hred, hcent, htau, hconn, hmodel, ?_⟩
  intro f hf g hg
  have hsem : Function.Semiconj eG (pointEnd K sigmaG) sigma := hforward
  have hforwardf (x : base K ⟶ Galg.X) :
      eG (pointEnd K (sigmaG ^ f) x) = sigma^[f] (eG x) := by
    change eG (x ≫ (sigmaG ^ f).hom.hom) = sigma^[f] (eG x)
    rw [← GroupSchemePointEndPowerR11.iterate_apply]
    exact (hsem.iterate_right f) x
  have hsPoint : pointEnd K (sigmaG ^ f) (eG.symm (b * (s : G) * b⁻¹)) =
      eG.symm (b * (s : G) * b⁻¹) := by
    apply eG.injective
    rw [hforwardf, eG.apply_symm_apply]
    exact Function.iterate_fixed hfixed f
  have hgPoint : pointEnd K (sigmaG ^ f)
      (eG.symm g * eG.symm (b * (s : G) * b⁻¹) * (eG.symm g)⁻¹) =
      eG.symm g * eG.symm (b * (s : G) * b⁻¹) * (eG.symm g)⁻¹ := by
    apply eG.injective
    rw [hforwardf]
    simpa only [map_mul, map_inv, eG.apply_symm_apply] using hg
  obtain ⟨r, hr, htarget⟩ := E8OriginalCentralizerRationalConjugacyR56.exists_fixed_conjugator
    hLang k K Galg H (sigmaG ^ f) (tau ^ f) i
    (FiniteModelSteinbergPowerR11.domain_power k K Galg sigmaG hDomain f hf) hi
    (eG.symm (b * (s : G) * b⁻¹)) hcent
    (inclusion_power Galg H sigmaG tau i htau f) (model_power H tau hmodel f hf)
    (eG.symm g) hsPoint hgPoint
  refine ⟨eG r, ?_, ?_⟩
  · rw [← hforwardf, hr]
  · simpa only [map_mul, map_inv, eG.apply_symm_apply] using congrArg eG htarget

end Feit.E8FiveOriginalRationalConjugacyR56
