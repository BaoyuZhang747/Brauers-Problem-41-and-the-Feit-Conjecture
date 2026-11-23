import Feit.E6OriginalCoverPacketTransportR46

/-! Compact reuse of the exact original covering-series selector for an
arbitrary specified surjection pi. The application may pass the literal
universal-cover quotientProjection; its construction is absent from this
small telescope. These aliases prove only the existing source selection,
character identity and cardinal transport. They add no source assumption. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6OriginalCoverSelectorGenericR48
open E6OriginalCoverPacketTransportR46 E6OriginalCoverSeriesCensusR46
open E6CoverInvolutionCentralScalarR46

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
  (coveringSeries : Set (Irr N))
  (hcentre : ∀ z : Subgroup.center N, z ^ 3 = 1)
  (hDL : ∀ chi ∈ coveringSeries, ∃ kappa : Subgroup.center N →* ℂˣ,
    kappa ^ 2 = 1 ∧ ∀ z : Subgroup.center N,
      chi (z : N) = (kappa z : ℂ) * chi 1)
  (hsource : Set.range
    (coverMap S s hs series hpartition z hz hcentral htwist packet hmember pi hpi) =
      {chi | chi ∈ coveringSeries ∧ CentreTrivial chi})

@[irreducible] def selectedSource (chi : coveringSeries) : {c : Irr G // c ∈ packet} :=
  sourceOf S s hs series hpartition z hz hcentral htwist packet hmember pi hpi
    coveringSeries hcentre hDL hsource chi

theorem selectedSource_eq (chi : coveringSeries) :
    selectedSource S s hs series hpartition z hz hcentral htwist packet hmember pi hpi
      coveringSeries hcentre hDL hsource chi =
    sourceOf S s hs series hpartition z hz hcentral htwist packet hmember pi hpi
      coveringSeries hcentre hDL hsource chi := by
  unfold selectedSource
  rfl

theorem selectedSource_character (chi : coveringSeries) (n : N) :
    chi.val.realization.character n =
      (selectedSource S s hs series hpartition z hz hcentral htwist packet hmember pi hpi
        coveringSeries hcentre hDL hsource chi).val (pi n : G) := by
  rw [selectedSource_eq]
  exact sourceOf_character S s hs series hpartition z hz hcentral htwist packet hmember pi hpi
    coveringSeries hcentre hDL hsource chi n

theorem selectedSource_subpacket_card (p : {c : Irr G // c ∈ packet} → Prop) :
    Nat.card {chi : coveringSeries //
      p (selectedSource S s hs series hpartition z hz hcentral htwist packet hmember pi hpi
        coveringSeries hcentre hDL hsource chi)} =
      Nat.card {c : {c : Irr G // c ∈ packet} // p c} := by
  simp only [selectedSource_eq]
  exact sourceOf_subpacket_card S s hs series hpartition z hz hcentral htwist packet hmember pi hpi
    coveringSeries hcentre hDL hsource p

end Feit.E6OriginalCoverSelectorGenericR48
