import Feit.E8FiveOriginalCentralizerModelR56
import Feit.EndomorphismFixedPeriodR11

/-! The SAME Lang witness identifies every actual iterate-fixed centralizer.
The inverse normalizer twist is retained literally; no rationality or group
fourth power of the representative is assumed. This constructs the fixed
group transport, not the original split/unitary Carter or HC dictionary. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8FiveOriginalFiniteCentralizerR56
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4LatticeDiscriminantR20 TypeA4LatticeOppositionR20
open TypeA4PairPositiveLiftR20 TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21
open E8A4OriginalLatticeCoordinatesR50 E8A4OriginalNegativeGlueR50
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open FiniteModelSteinbergGeneralR11

private theorem lang_semiconjugacy {H : Type*} [Group H]
    (sigma : H →* H) (n b : H) (hb : b⁻¹ * sigma b = n⁻¹) :
    Function.Semiconj (MulAut.conj b)
      ((MulAut.conj n⁻¹).toMonoidHom.comp sigma) sigma := by
  have hs : sigma b = b * n⁻¹ := by
    calc
      sigma b = b * (b⁻¹ * sigma b) := by group
      _ = b * n⁻¹ := by rw [hb]
  intro x
  change b * (n⁻¹ * sigma x * (n⁻¹)⁻¹) * b⁻¹ = sigma (b * x * b⁻¹)
  rw [map_mul, map_mul, map_inv, hs]
  group

private theorem map_fixed_iterate {H : Type*} [Group H]
    (a : MulAut H) (tau sigma : H →* H)
    (h : Function.Semiconj a tau sigma) (f : ℕ) :
    (EndomorphismFixedPeriodR11.fixed tau f).map a.toMonoidHom =
      EndomorphismFixedPeriodR11.fixed sigma f := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change sigma^[f] (a x) = a x
    exact ((h.iterate_right f) x).symm.trans (congrArg a hx)
  · intro hy
    refine ⟨a.symm y, ?_, a.apply_symm_apply y⟩
    change tau^[f] (a.symm y) = a.symm y
    apply a.injective
    calc
      a (tau^[f] (a.symm y)) = sigma^[f] y := by
        simpa only [MulEquiv.apply_symm_apply] using (h.iterate_right f) (a.symm y)
      _ = y := hy
      _ = a (a.symm y) := (a.apply_symm_apply y).symm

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

variable
  (hcentralizerGeneration : ∀ t : T,
    Subgroup.centralizer ({(t : G)} : Set G) =
      T ⊔ ⨆ r : {x : L // x ∈ roots ∧ ((evaluation t).toAdd x).toMul = 1}, U r.val)

include hroot hself hreflection hbase hstable hcoverage hnorm hpairing
  hrootRepresentative hF hcovariance horder hrootKernel hp hX hrootCovariance
  hforward hLang hDomain hrestriction hcentralizerGeneration in
/-- Construct every fixed centralizer and its literal group isomorphism
from the ONE original n0/e/b; no fixedness outcome is an input. -/
theorem exists_original_finite_centralizer :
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
          (GroupSchemeImageNormalizerR8.innerHom K Galg (eG.symm b)).symm.conj sigmaG =
            GroupSchemeInnerEndR12.innerEnd K Galg (eG.symm ((n0 ^ e).val⁻¹)) * sigmaG ∧
          FiniteModelSteinbergR11.Domain k K Galg
            (GroupSchemeInnerEndR12.innerEnd K Galg (eG.symm ((n0 ^ e).val⁻¹)) * sigmaG) ∧
          ∀ f : ℕ,
            (X ⊓ EndomorphismFixedPeriodR11.fixed
              ((MulAut.conj ((n0 ^ e).val⁻¹)).toMonoidHom.comp sigma) f).map
                (MulAut.conj b).toMonoidHom =
              Subgroup.centralizer ({b * (s : G) * b⁻¹} : Set G) ⊓
                EndomorphismFixedPeriodR11.fixed sigma f ∧
            ∃ q : ↥(X ⊓ EndomorphismFixedPeriodR11.fixed
                ((MulAut.conj ((n0 ^ e).val⁻¹)).toMonoidHom.comp sigma) f) ≃*
                ↥(Subgroup.centralizer ({b * (s : G) * b⁻¹} : Set G) ⊓
                  EndomorphismFixedPeriodR11.fixed sigma f),
              ∀ x, (q x : G) = b * (x : G) * b⁻¹ := by
  obtain ⟨hcentralizer, hk, n0, hn0, hfour, hnX, e, he, hpositive, heX,
      hpoint, b, hb, hfixed, horderb, hcentralizerb, hrootfamilyb, hconj, hmodel⟩ :=
    E8FiveOriginalCentralizerModelR56.exists_original_rational_centralizer_model
      T L hroot hself basis reflection hreflection roots hbase hstable hcoverage
      hnorm weyl pairing hpairing hrootRepresentative evaluation F p hF hcovariance
      s horder hrootKernel hp X U hX hrootCovariance k Galg sigmaG eG sigma
      hforward hLang hDomain hrestriction hcentralizerGeneration
  refine ⟨hcentralizer, hk, n0, hn0, hfour, hnX, e, he, hpositive, heX,
    hpoint, b, hb, hfixed, horderb, hcentralizerb, hrootfamilyb, hconj, hmodel, ?_⟩
  intro f
  have hsemiconj := lang_semiconjugacy sigma (n0 ^ e).val b hb
  have hmap :
      (X ⊓ EndomorphismFixedPeriodR11.fixed
        ((MulAut.conj ((n0 ^ e).val⁻¹)).toMonoidHom.comp sigma) f).map
          (MulAut.conj b).toMonoidHom =
        Subgroup.centralizer ({b * (s : G) * b⁻¹} : Set G) ⊓
          EndomorphismFixedPeriodR11.fixed sigma f := by
    rw [Subgroup.map_inf _ _ _ (MulAut.conj b).injective,
      map_fixed_iterate (MulAut.conj b) _ sigma hsemiconj f, ← hcentralizerb]
  refine ⟨hmap, ((MulAut.conj b).subgroupMap _).trans
    (MulEquiv.subgroupCongr hmap), ?_⟩
  intro x
  rfl

end Feit.E8FiveOriginalFiniteCentralizerR56
