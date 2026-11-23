import Feit.E6CoverInvolutionCentralScalarR46

/-! E6 involution proposition(ii) on the SAME actual original covering
map. The precise DL central-scalar source proves every series character is
centre-trivial; the manuscript's centre-trivial subset identification then
becomes the full image dictionary. Existing native restriction injectivity
and pullback models give all22 and literal centre action1. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6OriginalCoverInvolutionConclusionR46
open E6OriginalCoverSeriesCensusR46 E6CoverInvolutionCentralScalarR46

variable {G T : Type} [Group G] [Finite G] [Group T]
  (S : Subgroup G) [S.Normal] [IsMulCommutative (G ⧸ S)]
  (s : T) (hs : orderOf s = 2) (series : T → Set (Irr G))
  (hpartition : ∀ t v, ¬ IsConj t v → Disjoint (series t) (series v))
  (z : (G ⧸ S →* ℂˣ) → T)
  (hz : ∀ ell, ell ≠ 1 → orderOf (z ell) = 3)
  (hcentral : ∀ ell, ell ≠ 1 → z ell ∈ Subgroup.center T)
  (htwist : ∀ ell, ell ≠ 1 → ∀ c ∈ series s,
    c.twist (ell.comp (QuotientGroup.mk' S)) ∈ series (s * z ell))
  (packet : Finset (Irr G)) (hmember : ∀ c ∈ packet, c ∈ series s)

variable {N : Type} [Group N] [Finite N]
  (pi : N →* S) (hpi : Function.Surjective pi)

/-- Actual covering-series count and centre-trivial model witnesses, from
the weaker subset dictionary actually stated in the manuscript. -/
theorem original_cover_involution_two (hpacket : packet.card = 22)
    (hker : pi.ker = Subgroup.center N) (coveringSeries : Set (Irr N))
    (hcentre : ∀ z : Subgroup.center N, z ^ 3 = 1)
    (hDL : ∀ chi ∈ coveringSeries, ∃ kappa : Subgroup.center N →* ℂˣ,
      kappa ^ 2 = 1 ∧ ∀ z : Subgroup.center N,
        chi (z : N) = (kappa z : ℂ) * chi 1)
    (hsource : Set.range
      (coverMap S s hs series hpartition z hz hcentral htwist packet hmember pi hpi) =
        {chi | chi ∈ coveringSeries ∧ CentreTrivial chi}) :
    Nat.card coveringSeries = 22 ∧
      ∀ chi ∈ coveringSeries, ∃ X : OrdinaryIrreducibleCharacter N,
        Irr.ofOrdinary X = chi ∧ ∀ n ∈ Subgroup.center N, X.representation n = 1 := by
  exact original_covering_proposition_two S s hs series hpartition z hz hcentral htwist
    packet hmember pi hpi hpacket hker coveringSeries
    (original_series_eq_range coveringSeries
      (coverMap S s hs series hpartition z hz hcentral htwist packet hmember pi hpi)
      hcentre hDL hsource)

end Feit.E6OriginalCoverInvolutionConclusionR46
