import Feit.E7A1D6OriginalNormalizerBlockR58
import Feit.E8SelectedPositiveFamilyR57
import Feit.CarterOriginalSimpleFamilyR55

/-! Identify the SAME selected positive family from the three original walls.
The actual s-root/positive-system dictionary and raw rank-one clauses remain
explicit. No Gamma equality, selected-family equality or label equivalence
is supplied. The five-vector calculation is only quotient arithmetic. -/
noncomputable section
set_option Elab.async false
open scoped Classical BigOperators
namespace Feit.E7A1D6OriginalPositiveFamilyR58
open E7A1D6OriginalRelativeExclusionR57 E7A1D6OriginalRelativeQuotientR58
  E7A1D6OriginalNormalizerBlockR58 PositiveExtremeRayR17
  FinitePositiveConeGeneratorsR17

/-- theta=-alpha0, alpha6, alpha7, in that order. -/
def canonicalVector : Fin 3 → QuotientCoordinates :=
  ![(1, (0, 0)), (0, (0, 1)), (0, (1, -1))]

def positiveCandidates : Finset QuotientCoordinates :=
  {(1, (0, 0)), (0, (0, 1)), (0, (1, -1)), (0, (1, 0)), (0, (1, 1))}

private theorem canonical_independent : LinearIndependent ℚ canonicalVector := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have ha := congrArg (fun q : QuotientCoordinates => q.1) hc
  have hu := congrArg (fun q : QuotientCoordinates => q.2.1) hc
  have hv := congrArg (fun q : QuotientCoordinates => q.2.2) hc
  norm_num [Fin.sum_univ_succ, canonicalVector] at ha hu hv
  fin_cases i
  · exact ha
  · change c 1 = 0
    linarith
  · exact hu

private def positiveFunctional : QuotientCoordinates →ₗ[ℚ] ℚ where
  toFun q := q.1 + 2 * q.2.1 + q.2.2
  map_add' x y := by
    change (x.1 + y.1) + 2 * (x.2.1 + y.2.1) + (x.2.2 + y.2.2) =
      (x.1 + 2 * x.2.1 + x.2.2) + (y.1 + 2 * y.2.1 + y.2.2)
    ring
  map_smul' c x := by
    change c * x.1 + 2 * (c * x.2.1) + c * x.2.2 = c * (x.1 + 2 * x.2.1 + x.2.2)
    ring

private theorem candidates_positive (x : QuotientCoordinates)
    (hx : x ∈ positiveCandidates) : 0 < positiveFunctional x := by
  simp only [positiveCandidates, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num [positiveFunctional]

private theorem candidates_reduced (x y : QuotientCoordinates)
    (hx : x ∈ positiveCandidates) (hy : y ∈ positiveCandidates)
    (c : ℚ) (hc : 0 < c) (h : x = c • y) : x = y := by
  simp only [positiveCandidates, Finset.mem_insert, Finset.mem_singleton] at hx hy
  have ha := congrArg (fun q : QuotientCoordinates => q.1) h
  have hu := congrArg (fun q : QuotientCoordinates => q.2.1) h
  have hv := congrArg (fun q : QuotientCoordinates => q.2.2) h
  change x.1 = c * y.1 at ha
  change x.2.1 = c * y.2.1 at hu
  change x.2.2 = c * y.2.2 at hv
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals rcases hy with rfl | rfl | rfl | rfl | rfl
  all_goals norm_num at ha
  all_goals norm_num at hu
  all_goals norm_num at hv
  all_goals first | rfl | linarith

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def canonicalFamily (e : V ≃ₗ[ℚ] QuotientCoordinates) : Finset V :=
  Finset.univ.image (fun i => e.symm (canonicalVector i))

private theorem family_mem (e : V ≃ₗ[ℚ] QuotientCoordinates) (i : Fin 3) :
    e.symm (canonicalVector i) ∈ canonicalFamily e :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

private theorem family_independent (e : V ≃ₗ[ℚ] QuotientCoordinates) :
    LinearIndepOn ℚ (fun x : V => x) (canonicalFamily e : Set V) := by
  have hli : LinearIndependent ℚ (fun i => e.symm (canonicalVector i)) := by
    apply LinearIndependent.of_comp e.toLinearMap
    change LinearIndependent ℚ (fun i => e (e.symm (canonicalVector i)))
    simpa only [LinearEquiv.apply_symm_apply] using canonical_independent
  change LinearIndepOn ℚ id (canonicalFamily e : Set V)
  exact hli.linearIndepOn_id' (by
    simp only [canonicalFamily, Finset.coe_image, Finset.coe_univ, Set.image_univ])

private theorem combination_add (A : Finset V) {x y : V}
    (hx : NonnegativeCombination A x) (hy : NonnegativeCombination A y) :
    NonnegativeCombination A (x + y) := by
  obtain ⟨c, hc, hcx⟩ := hx
  obtain ⟨d, hd, hdy⟩ := hy
  refine ⟨fun v => c v + d v, fun v hv => add_nonneg (hc v hv) (hd v hv), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib, hcx, hdy]

private theorem family_generates (e : V ≃ₗ[ℚ] QuotientCoordinates) (x : V)
    (hx : e x ∈ positiveCandidates) : NonnegativeCombination (canonicalFamily e) x := by
  have hself (i : Fin 3) := self_combination (canonicalFamily e)
    (e.symm (canonicalVector i)) (family_mem e i)
  simp only [positiveCandidates, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h | h | h
  · have he : x = e.symm (canonicalVector 0) := e.injective (by simpa [canonicalVector] using h)
    exact he.symm ▸ hself 0
  · have he : x = e.symm (canonicalVector 1) := e.injective (by simpa [canonicalVector] using h)
    exact he.symm ▸ hself 1
  · have he : x = e.symm (canonicalVector 2) := e.injective (by simpa [canonicalVector] using h)
    exact he.symm ▸ hself 2
  · have he : x = e.symm (canonicalVector 1) + e.symm (canonicalVector 2) := by
      apply e.injective
      simpa [map_add, canonicalVector] using h
    rw [he]
    exact combination_add _ (hself 1) (hself 2)
  · have he : x = (e.symm (canonicalVector 1) + e.symm (canonicalVector 1)) +
        e.symm (canonicalVector 2) := by
      apply e.injective
      simpa [map_add, canonicalVector] using h
    rw [he]
    exact combination_add _ (combination_add _ (hself 1) (hself 1)) (hself 2)

/-- Reuse extreme-ray exhaustion directly in the original vector space. -/
theorem selected_eq_canonical (e : V ≃ₗ[ℚ] QuotientCoordinates)
    (S : Set V) (T : Finset V)
    (hmem : ∀ i : Fin 3, e.symm (canonicalVector i) ∈ S)
    (hbound : ∀ x ∈ S, e x ∈ positiveCandidates)
    (hext : ∀ t ∈ T, ExtremePositiveRay S t)
    (hgen : ∀ x ∈ S, NonnegativeCombination T x) : T = canonicalFamily e := by
  apply E8SelectedPositiveFamilyR57.selected_eq_canonical S T (canonicalFamily e)
    (f := positiveFunctional.comp e.toLinearMap)
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hmem i
  · exact family_independent e
  · exact hext
  · exact hgen
  · exact fun x hx => family_generates e x (hbound x hx)
  · exact fun x hx => candidates_positive (e x) (hbound x hx)
  · intro x hx y hy c hc hxy
    apply e.injective
    apply candidates_reduced (e x) (e y) (hbound x hx) (hbound y hy) c hc
    simpa only [map_smul] using congrArg e hxy

/-- The index remembers the specified three actual quotient vectors. -/
theorem exists_index (e : V ≃ₗ[ℚ] QuotientCoordinates) (T : Finset V)
    (hT : T = canonicalFamily e) :
    ∃ ell : T ≃ Fin 3, ∀ q : T, e q.val = canonicalVector (ell q) := by
  let f : Fin 3 → T := fun i =>
    ⟨e.symm (canonicalVector i), hT.symm ▸ family_mem e i⟩
  have hinj : Function.Injective f := by
    intro i j hij
    apply canonical_independent.injective
    simpa only [f, LinearEquiv.apply_symm_apply] using
      congrArg (fun q : T => e q.val) hij
  have honto : Function.Surjective f := by
    intro q
    have hq : q.val ∈ canonicalFamily e := hT ▸ q.property
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hq
    exact ⟨i, Subtype.ext hi⟩
  let E := Equiv.ofBijective f ⟨hinj, honto⟩
  refine ⟨E.symm, ?_⟩
  intro q
  have hq := congrArg (fun t : T => e t.val) (E.apply_symm_apply q)
  change e (e.symm (canonicalVector (E.symm q))) = e q.val at hq
  simpa only [LinearEquiv.apply_symm_apply] using hq.symm

open CarterSplitRootCarrierR14 CarterOriginalBaseFactProposalsR14
  CarterOriginalSimpleFamilyR55 E7OrderSixLattice

variable {G I X Y : Type*} [Group G] [Fintype G] [Fintype I]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  {P : RootPairing I ℚ X Y} [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {D : BNSubgroups G}

/-- The raw positive-root dictionary is on all original s-annihilated roots,
before Gamma. It is the projection of the identified actual A1 x D6 positive
root system; its source interpretation is not inferred from abstract types.
Only three actual rank-one data are used to construct Gamma membership. -/
theorem original_index
    (C : RootCoordinates P b D) (J : Finset I)
    (coordinates : X ≃ₗ[ℚ] RationalSpace) (simple : Fin 7 → I)
    (hsimple : ∀ i, coordinates (P.root (simple i)) = coordinateVector i)
    (hJ : J = d4Indices.image simple)
    {p : ℕ} (hBN : SplitBNAxioms C p) (hroot : RootTransporterCorrespondence C)
    (hgeo : LeviGeometry C) (longest : SubsystemLongestChoices C) {d : ℕ}
    (rho : Representation ℂ (C.levi J) (Fin d → ℂ))
    (z : I → Lattice) (hz : ∀ a, coordinates (P.root a) = integralEmbedding (z a))
    (hSquare : NormalizerRootSquare C J coordinates rho)
    {K : Type*} [Field K] (sEvaluation : I → Kˣ)
    (hevaluation : ∀ a, sEvaluation a = (-1 : Kˣ) ^ (z a 0))
    (hPositive : ∀ a, b.IsPos a → sEvaluation a = 1 →
      coordinateMap (coordinates (P.root a)) = 0 ∨
      coordinateMap (coordinates (P.root a)) ∈ positiveCandidates)
    (roots : Fin 3 → I)
    (hroots : ∀ i, coordinateMap (coordinates (P.root (roots i))) = canonicalVector i)
    (hpos : ∀ i, b.IsPos (roots i)) (hout : ∀ i, roots i ∉ J)
    (bases : Fin 3 → P.Base) (hK : ∀ i, insert (roots i) J ⊆ (bases i).support)
    (hwall : ∀ i, (wall C longest (bases i) J (roots i)) ^ 2 = 1)
    (hpair : ∀ i, pairStabilizes C J rho (wall C longest (bases i) J (roots i)))
    (hdegrees : ∀ i, unequalRankOneDegrees C hgeo (bases i) J (roots i) (hK i) rho)
    (F : SimpleFamily C hgeo longest J rho) :
    ∃ ell : F.T ≃ Fin 3, ∀ q : F.T,
      originalQuotient C J coordinates simple hsimple hJ q.val = canonicalVector (ell q) := by
  let e := originalQuotient C J coordinates simple hsimple hJ
  have heq (a : I) : e (relativeRoot C J a) = coordinateMap (coordinates (P.root a)) :=
    originalQuotient_mk C J coordinates simple hsimple hJ (P.root a)
  have hmem (i : Fin 3) : e.symm (canonicalVector i) ∈
      positiveRelativeGamma C hgeo longest J rho := by
    have ha : roots i ∈ Gamma C hgeo longest J rho :=
      ⟨hout i, bases i, hK i, hwall i, hpair i, hdegrees i⟩
    refine ⟨roots i, ⟨ha, hpos i⟩, ?_⟩
    apply e.injective
    rw [e.apply_symm_apply, heq, hroots]
  have hbound : ∀ x ∈ positiveRelativeGamma C hgeo longest J rho,
      e x ∈ positiveCandidates := by
    rintro x ⟨a, ⟨ha, hpa⟩, rfl⟩
    have hs := gamma_evaluation_from_normalizer_square C J coordinates simple hsimple hJ
      hBN hroot hgeo longest rho z hz hSquare sEvaluation hevaluation a ha
    rcases hPositive a hpa hs with hzero | hbound
    · exfalso
      apply CarterGammaCanonicalReflectionR17.vector_ne_zero C hgeo longest J rho
        (relativeRoot C J a) ⟨a, ha, rfl⟩
      apply e.injective
      simpa only [map_zero, heq] using hzero
    · simpa only [heq] using hbound
  exact exists_index e F.T
    (selected_eq_canonical e (positiveRelativeGamma C hgeo longest J rho) F.T
      hmem hbound F.hextreme F.hgenerate)

end Feit.E7A1D6OriginalPositiveFamilyR58
