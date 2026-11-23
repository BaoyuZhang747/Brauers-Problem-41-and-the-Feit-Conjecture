import Feit.E6OriginalCoverInvolutionConclusionR46

/-! The literal original covering series and its unique source packet.
The DL central scalar input upgrades the manuscript subset dictionary.
The resulting equivalence derives every needed original-cover character
equation and transports partial packet counts. This is the same coverMap
used in clause(ii), so later model/matched callers cannot silently choose
a different inflation or unrelated source character. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6OriginalCoverPacketTransportR46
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
  (coveringSeries : Set (Irr N))
  (hcentre : ∀ z : Subgroup.center N, z ^ 3 = 1)
  (hDL : ∀ chi ∈ coveringSeries, ∃ kappa : Subgroup.center N →* ℂˣ,
    kappa ^ 2 = 1 ∧ ∀ z : Subgroup.center N,
      chi (z : N) = (kappa z : ℂ) * chi 1)
  (hsource : Set.range
    (coverMap S s hs series hpartition z hz hcentral htwist packet hmember pi hpi) =
      {chi | chi ∈ coveringSeries ∧ CentreTrivial chi})

def originalEquiv : {c // c ∈ packet} ≃ coveringSeries :=
  (Equiv.ofInjective
    (coverMap S s hs series hpartition z hz hcentral htwist packet hmember pi hpi)
    (coverMap_injective S s hs series hpartition z hz hcentral htwist packet hmember pi hpi)).trans
      (Equiv.setCongr (original_series_eq_range coveringSeries
        (coverMap S s hs series hpartition z hz hcentral htwist packet hmember pi hpi)
        hcentre hDL hsource).symm)

def sourceOf (chi : coveringSeries) : {c // c ∈ packet} :=
  (originalEquiv S s hs series hpartition z hz hcentral htwist packet hmember pi hpi
    coveringSeries hcentre hDL hsource).symm chi

/-- The exact hchiN used by original native model and matched callers. -/
theorem sourceOf_character (chi : coveringSeries) (n : N) :
    chi.val.realization.character n =
      (sourceOf S s hs series hpartition z hz hcentral htwist packet hmember pi hpi
        coveringSeries hcentre hDL hsource chi).val (pi n : G) := by
  let e := originalEquiv S s hs series hpartition z hz hcentral htwist packet hmember pi hpi
    coveringSeries hcentre hDL hsource
  have hv := congrArg (fun x : coveringSeries => x.val n) (e.apply_symm_apply chi)
  change coverMap S s hs series hpartition z hz hcentral htwist packet hmember pi hpi
    (sourceOf S s hs series hpartition z hz hcentral htwist packet hmember pi hpi
      coveringSeries hcentre hDL hsource chi) n = chi.val n at hv
  exact (congrFun chi.val.realization_character n).trans
    (hv.symm.trans (coverMap_apply S s hs series hpartition z hz hcentral htwist
      packet hmember pi hpi _ n))

/-- Any actual source subpacket has the identical covering-series count. -/
theorem sourceOf_subpacket_card (p : {c // c ∈ packet} → Prop) :
    Nat.card {chi : coveringSeries //
      p (sourceOf S s hs series hpartition z hz hcentral htwist packet hmember pi hpi
        coveringSeries hcentre hDL hsource chi)} = Nat.card {c : {c // c ∈ packet} // p c} := by
  let e := originalEquiv S s hs series hpartition z hz hcentral htwist packet hmember pi hpi
    coveringSeries hcentre hDL hsource
  exact Nat.card_congr (e.symm.subtypeEquiv (fun _ => Iff.rfl))

end Feit.E6OriginalCoverPacketTransportR46
