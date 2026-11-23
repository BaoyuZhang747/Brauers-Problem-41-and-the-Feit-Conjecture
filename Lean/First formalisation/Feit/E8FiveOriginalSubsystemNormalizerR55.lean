import Feit.E8FiveOriginalPointFrobeniusR55
import Feit.E8A4OriginalRootNormalizerR50

/-! SAME original positive normalizer and SAME Frobenius point correction.
The original subsystem root groups are indexed by the original root set,
intersected with the original root-pair lattice. Universal root covariance
and generation derive subsystem normalization; it is not a supplied outcome.
No group fourth-power, F-fixed lift or finite Carter identification is asserted. -/
noncomputable section
namespace Feit.E8FiveOriginalSubsystemNormalizerR55
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4LatticeDiscriminantR20 TypeA4LatticeOppositionR20
open TypeA4PairPositiveLiftR20 TypeA4PairE8ReflectionsR20 TypeA4PairRootDatumR21
open E8A4OriginalLatticeCoordinatesR50 E8A4OriginalNegativeGlueR50

private theorem positive_pair_root (x : WeightPair)
    (hx : x ∈ rootPair ∧ pairForm x x = 2) :
    positiveLift x ∈ rootPair ∧ pairForm (positiveLift x) (positiveLift x) = 2 := by
  apply (TypeA4PairKernelRootsR20.rootPair_norm_two_iff (positiveLift x)).mpr
  rcases (TypeA4PairKernelRootsR20.rootPair_norm_two_iff x).mp hx with
    ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · exact Or.inr ⟨j.rev, i.rev, by simpa using Ne.symm hij,
      positiveLift_root_left i j⟩
  · exact Or.inl ⟨i, j, hij, positiveLift_root_right i j⟩

private theorem four_perm_predicate_iff {A : Type*} (w : Equiv.Perm A)
    (hfour : w ^ 4 = 1) (P : A → Prop) (hforward : ∀ x, P x → P (w x))
    (x : A) : P x ↔ P (w x) := by
  refine ⟨hforward x, ?_⟩
  intro hx
  have h := hforward _ (hforward _ (hforward _ hx))
  change P ((w ^ 4) x) at h
  simpa only [hfour, Equiv.Perm.one_apply] using h

private theorem original_positive_normalizes
    {G : Type*} [Group G] (X T : Subgroup G) (L : AddSubgroup WeightPair)
    (roots : Set L) (hroots : ∀ x : L, x ∈ roots ↔ pairForm x.val x.val = 2)
    (weyl : Subgroup.normalizer (T : Set G) →* Equiv.Perm L)
    (U : L → Subgroup G)
    (hX : X = T ⊔ ⨆ r : {x : L // x ∈ roots ∧ x.val ∈ rootPair}, U r.val)
    (hcovariance : ∀ n : Subgroup.normalizer (T : Set G), ∀ r : L,
      r ∈ roots → (U r).map (MulAut.conj n.val).toMonoidHom = U (weyl n r))
    (n0 : Subgroup.normalizer (T : Set G))
    (hn0 : ∀ x : L, (weyl n0 x).val = positiveLift x.val)
    (hfour : weyl n0 ^ 4 = 1) :
    n0.val ∈ Subgroup.normalizer (X : Set G) := by
  let P : L → Prop := fun x => x ∈ roots ∧ x.val ∈ rootPair
  have hforward : ∀ x : L, P x → P (weyl n0 x) := by
    intro x hx
    have h := positive_pair_root x.val ⟨hx.2, (hroots x).mp hx.1⟩
    exact ⟨(hroots _).mpr (by simpa only [hn0] using h.2),
      by simpa only [hn0] using h.1⟩
  let p : {x : L // P x} ≃ {x : L // P x} :=
    (weyl n0).subtypeEquiv (four_perm_predicate_iff (weyl n0) hfour P hforward)
  exact E8A4OriginalRootNormalizerR50.original_representative_normalizes
    X T (fun r : {x : L // P x} => U r.val) hX n0.val n0.property p
    (fun r => hcovariance n0 r.val r.property.1)

variable {G : Type*} [Group G] (T : Subgroup G) (L : AddSubgroup WeightPair)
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
  {K : Type*} [Field K]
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

include hroot hself hreflection hbase hstable hcoverage hnorm hpairing
  hrootRepresentative hF hcovariance horder hrootKernel hp hX hrootCovariance in
/-- The SAME selected n0 and exponent normalize the SAME original subsystem. -/
theorem exists_original_positive_subsystem_frobenius_correction :
    ∃ n0 : Subgroup.normalizer (T : Set G),
      (∀ x : L, (weyl n0 x).val = positiveLift x.val) ∧
      weyl n0 ^ 4 = 1 ∧
      n0.val ∈ Subgroup.normalizer (X : Set G) ∧
      ∃ e : ℕ, (e = 1 ∨ e = 3) ∧
        (∀ x : L, PositivePairRoot x.val →
          PositivePairRoot (weyl (n0 ^ e) x).val) ∧
        (n0 ^ e).val ∈ Subgroup.normalizer (X : Set G) ∧
        F s = T.normalizerMonoidHom (n0 ^ e) s := by
  obtain ⟨n0, hn0, hfour, e, he, hpositive, hFrob⟩ :=
    E8FiveOriginalPointFrobeniusR55.exists_original_positive_frobenius_correction
      T L hroot hself basis reflection hreflection roots hbase hstable hcoverage
      hnorm weyl pairing hpairing hrootRepresentative evaluation F p hF hcovariance
      s horder hrootKernel hp
  have hroots : ∀ x : L, x ∈ roots ↔ pairForm x.val x.val = 2 := fun x =>
    E8A4OriginalRootTransportR50.original_norm_two_iff basis reflection hreflection
      roots hbase hstable hcoverage (fun x : L => pairForm x.val x.val) hnorm x
  have hnX := original_positive_normalizes X T L roots hroots weyl U hX
    hrootCovariance n0 hn0 hfour
  exact ⟨n0, hn0, hfour, hnX, e, he, hpositive,
    (Subgroup.normalizer (X : Set G)).pow_mem hnX e, hFrob⟩

end Feit.E8FiveOriginalSubsystemNormalizerR55
