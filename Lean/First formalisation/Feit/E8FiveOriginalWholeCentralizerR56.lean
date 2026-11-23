import Feit.E8FiveOriginalRationalPointR55
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Apply exact registered E8ADD-S1 to the SAME original point. The universal
geometric connected-centralizer generation dictionary is separate from the
original E8 deduction. One retained ambient Lang call supplies the SAME b;
its conjugation transports the whole centralizer and the given root family.
No finite model/HC/label outcome or fixed/group-order normalizer is assumed. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8FiveOriginalWholeCentralizerR56
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4LatticeDiscriminantR20 TypeA4LatticeOppositionR20
open TypeA4PairPositiveLiftR20 TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21
open E8A4OriginalLatticeCoordinatesR50 E8A4OriginalNegativeGlueR50
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open FiniteModelSteinbergGeneralR11

private theorem centralizer_map_equiv {G : Type*} [Group G]
    (a : MulAut G) (s : G) :
    (Subgroup.centralizer ({s} : Set G)).map a.toMonoidHom =
      Subgroup.centralizer ({a s} : Set G) := by
  ext t
  constructor
  · rintro ⟨u, hu, rfl⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    change a u * a s = a s * a u
    simpa only [map_mul] using
      congrArg a (Subgroup.mem_centralizer_singleton_iff.mp hu)
  · intro ht
    refine ⟨a.symm t, ?_, a.apply_symm_apply t⟩
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply a.injective
    simp only [map_mul, MulEquiv.apply_symm_apply]
    exact Subgroup.mem_centralizer_singleton_iff.mp ht

/-- Exact same-point kernel plus the universal geometric generation formula
identifies the WHOLE centralizer with the GIVEN root-generated X. -/
theorem original_whole_centralizer
    {G : Type*} [Group G] (T : Subgroup G) (L : AddSubgroup WeightPair)
    (hroot : rootPair ≤ L)
    (hself : ∀ x : WeightPair, x ∈ L ↔
      ∀ y ∈ L, ∃ z : ℤ, pairForm x y = (z : ℚ))
    {K : Type*} [Field K]
    (evaluation : T ≃* Multiplicative (L →+ Additive Kˣ))
    (s : T) (horder : orderOf s = 5)
    (hrootKernel : rootPair.comap L.subtype ≤ ((evaluation s).toAdd).ker)
    (roots : Set L) (X : Subgroup G) (U : L → Subgroup G)
    (hX : X = T ⊔ ⨆ r : {x : L // x ∈ roots ∧ x.val ∈ rootPair}, U r.val)
    (hcentralizerGeneration : ∀ t : T,
      Subgroup.centralizer ({(t : G)} : Set G) =
        T ⊔ ⨆ r : {x : L // x ∈ roots ∧ ((evaluation t).toAdd x).toMul = 1}, U r.val) :
    Subgroup.centralizer ({(s : G)} : Set G) = X := by
  have hroots := E8FiveOriginalPointRootKernelR55.original_annihilated_root_set
    T L hroot hself evaluation s horder hrootKernel roots
  calc
    Subgroup.centralizer ({(s : G)} : Set G) =
        T ⊔ ⨆ r : {x : L // x ∈ roots ∧ ((evaluation s).toAdd x).toMul = 1}, U r.val :=
      hcentralizerGeneration s
    _ = T ⊔ ⨆ r : {x : L // x ∈ roots ∧ x.val ∈ rootPair}, U r.val :=
      congrArg (fun R : Set L => T ⊔ ⨆ r : R, U r.val) hroots
    _ = X := hX.symm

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
/-- The retained original Lang witness also transports the WHOLE same-point
centralizer and the given root-group family; no second witness is selected. -/
theorem exists_original_rational_centralizer :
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
                (U r.val).map (MulAut.conj b).toMonoidHom := by
  have hcentralizer := original_whole_centralizer T L hroot hself evaluation s
    horder hrootKernel roots X U hX hcentralizerGeneration
  obtain ⟨hk, n0, hn0, hfour, hnX, e, he, hpositive, heX, hpoint,
      b, hb, hfixed, horderb⟩ :=
    E8FiveOriginalRationalPointR55.exists_original_rational_parameter
      T L hroot hself basis reflection hreflection roots hbase hstable hcoverage
      hnorm weyl pairing hpairing hrootRepresentative evaluation F p hF hcovariance
      s horder hrootKernel hp X U hX hrootCovariance k Galg sigmaG eG sigma
      hforward hLang hDomain hrestriction
  refine ⟨hcentralizer, hk, n0, hn0, hfour, hnX, e, he, hpositive, heX, hpoint,
    b, hb, hfixed, horderb, ?_, ?_⟩
  · rw [← hcentralizer]
    exact (centralizer_map_equiv (MulAut.conj b) (s : G)).symm
  · rw [hX, Subgroup.map_sup, Subgroup.map_iSup]

end Feit.E8FiveOriginalWholeCentralizerR56
