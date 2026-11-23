import Mathlib.RingTheory.FiniteLength
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Actual Jordan–Hölder multiplicities

Factor transport and exact-sequence series arguments are adapted from
Baoyu Zhang's ModularRep-Lean, commit 1623a626227f65670d035dbfa1170f07554ea2a8:
* packages/ModularRep/ModularRep/JordanHolderCoordinates.lean,
  SHA256 0bcee166282c4c45396f99d7a1185630513002722e6f7332ede8b11fdbebb21f;
* packages/ModularRep/ModularRep/FDRepJordanHolderKZero.lean, module section,
  SHA256 3fd09a8c7e2da2eae99ccb7fa9b005352c9e4041cd5e24eb3d0eab897f267004.
The Apache-2.0 license is retained in licenses/ModularRep-APACHE-2.0.txt.
Original attribution: Lean companion to Baoyu Zhang (2026), On the inductive
blockwise Alperin weight condition for type B and type C.

Changes: natural-number counts of actual factor linear equivalences replace
the free group of category isomorphism classes. Only concrete module proofs
are retained. No Grothendieck group, Brauer-character compatibility, or
decomposition map is an input.
-/

noncomputable section
namespace Feit.CompositionMultiplicity

universe u
variable {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
variable (T : Type u) [AddCommGroup T] [Module R T]

abbrev compositionFactor (s : CompositionSeries (Submodule R M))
    (i : Fin s.length) : Type u :=
  s (Fin.succ i) ⧸ (s (Fin.castSucc i)).comap (s (Fin.succ i)).subtype

theorem compositionFactor_isSimple (s : CompositionSeries (Submodule R M))
    (i : Fin s.length) : IsSimpleModule R (compositionFactor s i) :=
  (covBy_iff_quot_is_simple (s.step i).le).mp (s.step i)

open scoped Classical in
def indicator (X : Type u) [AddCommGroup X] [Module R X] : ℕ :=
  if Nonempty (T ≃ₗ[R] X) then 1 else 0

theorem indicator_equiv {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (e : X ≃ₗ[R] Y) :
    indicator (R := R) T X = indicator (R := R) T Y := by
  classical
  have h : Nonempty (T ≃ₗ[R] X) ↔ Nonempty (T ≃ₗ[R] Y) :=
    ⟨fun ⟨f⟩ => ⟨f.trans e⟩, fun ⟨f⟩ => ⟨f.trans e.symm⟩⟩
  simp only [indicator, h]

def seriesMultiplicity (s : CompositionSeries (Submodule R M)) : ℕ :=
  ∑ i : Fin s.length, indicator (R := R) T (compositionFactor s i)

theorem seriesMultiplicity_eq (s₁ s₂ : CompositionSeries (Submodule R M))
    (hhead : s₁.head = s₂.head) (hlast : s₁.last = s₂.last) :
    seriesMultiplicity T s₁ = seriesMultiplicity T s₂ := by
  classical
  let h := CompositionSeries.jordan_holder s₁ s₂ hhead hlast
  refine Fintype.sum_equiv h.choose _ _ ?_
  intro i
  exact indicator_equiv T (JordanHolderLattice.Iso.linearEquiv (h.choose_spec i))

/-- An injection identifies a subquotient with the corresponding image subquotient. -/
noncomputable def quotientMapEquivOfInjective
    {N : Type u} [AddCommGroup N] [Module R N]
    (f : N →ₗ[R] M) (hf : Function.Injective f)
    (A B : Submodule R N) (hAB : A ≤ B) :
    (B ⧸ A.comap B.subtype) ≃ₗ[R]
      ((B.map f) ⧸ (A.map f).comap (B.map f).subtype) := by
  let e : B ≃ₗ[R] B.map f := Submodule.equivMapOfInjective f hf B
  apply Submodule.Quotient.equiv _ _ e
  ext y
  constructor
  · intro hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩
    change (y : M) ∈ A.map f
    rw [← hxy]
    exact Submodule.mem_map_of_mem (show (x : N) ∈ A from hx)
  · intro hy
    change (y : M) ∈ A.map f at hy
    rcases Submodule.mem_map.mp hy with ⟨a, ha, hay⟩
    let x : B := ⟨a, hAB ha⟩
    apply Submodule.mem_map.mpr
    refine ⟨x, ?_, ?_⟩
    · exact ha
    · apply Subtype.ext
      exact hay

/-- Map every term of a composition series through an injection. -/
def mapCompositionSeries
    {N : Type u} [AddCommGroup N] [Module R N]
    (f : N →ₗ[R] M) (hf : Function.Injective f)
    (t : CompositionSeries (Submodule R N)) :
    CompositionSeries (Submodule R M) :=
  t.map ⟨Submodule.map f, Submodule.map_covBy_of_injective hf⟩

/-- Corresponding factors of a series and its image under an injection are equivalent. -/
noncomputable def compositionFactorMapEquivOfInjective
    {N : Type u} [AddCommGroup N] [Module R N]
    (f : N →ₗ[R] M) (hf : Function.Injective f)
    (t : CompositionSeries (Submodule R N)) (i : Fin t.length) :
    compositionFactor t i ≃ₗ[R]
      compositionFactor (mapCompositionSeries f hf t) i :=
  quotientMapEquivOfInjective f hf
    (t (Fin.castSucc i)) (t (Fin.succ i)) (t.step i).le

/-- Mapping a series through an injection preserves its formal factor sum. -/
theorem seriesMultiplicity_map_injective
    {N : Type u} [AddCommGroup N] [Module R N]
    (f : N →ₗ[R] M) (hf : Function.Injective f)
    (t : CompositionSeries (Submodule R N)) :
    seriesMultiplicity T (mapCompositionSeries f hf t) =
      seriesMultiplicity T t := by
  classical
  unfold seriesMultiplicity
  apply Finset.sum_congr rfl
  intro i _
  exact indicator_equiv T (compositionFactorMapEquivOfInjective f hf t i).symm

/-- Restrict a linear map from the inverse image of a submodule to that submodule. -/
def submoduleComapMap
    {N : Type u} [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] N) (B : Submodule R N) :
    B.comap g →ₗ[R] B :=
  (g.domRestrict (B.comap g)).codRestrict B (fun x ↦ x.2)

/-- The restricted map onto an inverse image is surjective when the original map is. -/
theorem submoduleComapMap_surjective
    {N : Type u} [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] N) (hg : Function.Surjective g) (B : Submodule R N) :
    Function.Surjective (submoduleComapMap g B) := by
  intro y
  obtain ⟨x, hx⟩ := hg y
  refine ⟨⟨x, ?_⟩, ?_⟩
  · change g x ∈ B
    rw [hx]
    exact y.2
  · apply Subtype.ext
    exact hx

/-- The denominator of a factor is preserved by the restricted inverse-image map. -/
theorem comap_factor_denominator
    {N : Type u} [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] N) (A B : Submodule R N) :
    (A.comap B.subtype).comap (submoduleComapMap g B) =
      (A.comap g).comap (B.comap g).subtype := by
  ext x
  rfl

/-- The induced linear map between factors of inverse-image submodules. -/
def quotientComapMap
    {N : Type u} [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] N) (A B : Submodule R N) :
    ((B.comap g) ⧸ ((A.comap g).comap (B.comap g).subtype)) →ₗ[R]
      (B ⧸ (A.comap B.subtype)) :=
  ((A.comap g).comap (B.comap g).subtype).mapQ
    (A.comap B.subtype)
    (submoduleComapMap g B)
    (by rw [comap_factor_denominator])

/-- A surjection identifies inverse-image factors with the original factors. -/
noncomputable def quotientComapEquivOfSurjective
    {N : Type u} [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] N) (hg : Function.Surjective g)
    (A B : Submodule R N) :
    ((B.comap g) ⧸ ((A.comap g).comap (B.comap g).subtype)) ≃ₗ[R]
      (B ⧸ (A.comap B.subtype)) :=
  LinearEquiv.ofBijective (quotientComapMap g A B) ⟨by
    rw [← LinearMap.ker_eq_bot]
    unfold quotientComapMap
    rw [Submodule.ker_mapQ, comap_factor_denominator]
    exact Submodule.mkQ_map_self _, by
    rw [← LinearMap.range_eq_top]
    unfold quotientComapMap
    rw [Submodule.range_mapQ,
      LinearMap.range_eq_top.mpr (submoduleComapMap_surjective g hg B)]
    rw [Submodule.map_top, Submodule.range_mkQ]⟩

/-- Take inverse images of every term of a composition series under a surjection. -/
def comapCompositionSeries
    {N : Type u} [AddCommGroup N] [Module R N]
    (s : CompositionSeries (Submodule R N))
    (g : M →ₗ[R] N) (hg : Function.Surjective g) :
    CompositionSeries (Submodule R M) :=
  s.map ⟨Submodule.comap g, Submodule.comap_covBy_of_surjective hg⟩

/-- Taking inverse images under a surjection preserves the formal factor sum. -/
theorem seriesMultiplicity_comap_surjective
    {N : Type u} [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] N) (hg : Function.Surjective g)
    (s : CompositionSeries (Submodule R N)) :
    seriesMultiplicity T (comapCompositionSeries s g hg) =
      seriesMultiplicity T s := by
  classical
  unfold seriesMultiplicity
  apply Finset.sum_congr rfl
  intro i _
  exact indicator_equiv T (quotientComapEquivOfSurjective g hg
    (s (Fin.castSucc i)) (s (Fin.succ i)))

set_option backward.isDefEq.respectTransparency false in
/-- The formal factor sum of a smashed series is the sum for its two pieces. -/
theorem seriesMultiplicity_smash
    (p q : CompositionSeries (Submodule R M))
    (h : p.last = q.head) :
    seriesMultiplicity T (p.smash q h) =
      seriesMultiplicity T p + seriesMultiplicity T q := by
  classical
  unfold seriesMultiplicity
  change
    (∑ i : Fin (p.length + q.length),
      indicator (R := R) T
        ((p.smash q h) (Fin.succ i) ⧸
          ((p.smash q h) (Fin.castSucc i)).comap
            ((p.smash q h) (Fin.succ i)).subtype)) = _
  rw [Fin.sum_univ_add]
  congr 1
  · apply Fintype.sum_congr
    intro i
    congr 1 <;> rw [RelSeries.smash_castAdd, RelSeries.smash_succ_castAdd]
  · apply Fintype.sum_congr
    intro i
    congr 1 <;> rw [RelSeries.smash_natAdd, RelSeries.smash_succ_natAdd]

set_option backward.isDefEq.respectTransparency false in
/-- Jordan--Hölder factor sums are additive in a short exact sequence. -/
theorem seriesMultiplicity_eq_add_of_exact
    {N P : Type u}
    [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]
    (f : N →ₗ[R] M) (g : M →ₗ[R] P)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (H : Function.Exact f g)
    (sM : CompositionSeries (Submodule R M))
    (sN : CompositionSeries (Submodule R N))
    (sP : CompositionSeries (Submodule R P))
    (hMhead : sM.head = ⊥) (hMlast : sM.last = ⊤)
    (hNhead : sN.head = ⊥) (hNlast : sN.last = ⊤)
    (hPhead : sP.head = ⊥) (hPlast : sP.last = ⊤) :
    seriesMultiplicity T sM =
      seriesMultiplicity T sN + seriesMultiplicity T sP := by
  let sN' : CompositionSeries (Submodule R M) :=
    mapCompositionSeries f hf sN
  let sP' : CompositionSeries (Submodule R M) :=
    comapCompositionSeries sP g hg
  have hconnect : sN'.last = sP'.head := by
    change Submodule.map f sN.last = Submodule.comap g sP.head
    rw [hNlast, hPhead, Submodule.map_top, Submodule.comap_bot,
      LinearMap.exact_iff.mp H]
  let middleSeries : CompositionSeries (Submodule R M) :=
    sN'.smash sP' hconnect
  have hMiddleHead : middleSeries.head = ⊥ := by
    simpa [middleSeries, sN', mapCompositionSeries,
      hNhead, -Submodule.map_bot] using Submodule.map_bot f
  have hMiddleLast : middleSeries.last = ⊤ := by
    simpa [middleSeries, sP', comapCompositionSeries,
      hPlast, -Submodule.comap_top] using Submodule.comap_top g
  calc
    seriesMultiplicity T sM =
        seriesMultiplicity T middleSeries :=
      seriesMultiplicity_eq T sM middleSeries
        (hMhead.trans hMiddleHead.symm) (hMlast.trans hMiddleLast.symm)
    _ = seriesMultiplicity T sN' + seriesMultiplicity T sP' :=
      seriesMultiplicity_smash T sN' sP' hconnect
    _ = seriesMultiplicity T sN + seriesMultiplicity T sP := by
      rw [show seriesMultiplicity T sN' = seriesMultiplicity T sN by
          exact seriesMultiplicity_map_injective T f hf sN,
        show seriesMultiplicity T sP' = seriesMultiplicity T sP by
          exact seriesMultiplicity_comap_surjective T g hg sP]

/-- Linearly equivalent finite-length modules have the same formal factor sum. -/
theorem seriesMultiplicity_eq_of_linearEquiv
    {N : Type u} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N)
    (sM : CompositionSeries (Submodule R M))
    (sN : CompositionSeries (Submodule R N))
    (hMhead : sM.head = ⊥) (hMlast : sM.last = ⊤)
    (hNhead : sN.head = ⊥) (hNlast : sN.last = ⊤) :
    seriesMultiplicity T sM = seriesMultiplicity T sN := by
  let mapped : CompositionSeries (Submodule R N) :=
    mapCompositionSeries e.toLinearMap e.injective sM
  have hMappedHead : mapped.head = ⊥ := by
    simp [mapped, mapCompositionSeries, hMhead]
  have hMappedLast : mapped.last = ⊤ := by
    change Submodule.map e.toLinearMap sM.last = ⊤
    rw [hMlast, Submodule.map_top, LinearEquiv.range]
  calc
    seriesMultiplicity T sM = seriesMultiplicity T mapped :=
      (seriesMultiplicity_map_injective T e.toLinearMap e.injective sM).symm
    _ = seriesMultiplicity T sN :=
      seriesMultiplicity_eq T mapped sN
        (hMappedHead.trans hNhead.symm) (hMappedLast.trans hNlast.symm)


end Feit.CompositionMultiplicity
