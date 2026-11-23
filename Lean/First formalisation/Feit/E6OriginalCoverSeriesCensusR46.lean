import Feit.E6InvolutionOriginalRestrictionR44
import Feit.OrdinarySurjectiveInflationR6

/-! E6 involution proposition(ii) on the prescribed covering group.
Construct the literal irreducible restrictions and their pullbacks along
the SAME covering map. Native restriction injectivity gives the covering
image cardinality22; the constructed representations kill its centre.
The Jordan cardinality and the published identification of this image with
the original covering Lusztig series remain explicit source inputs. No
covering character count, distinctness or centre-triviality is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6OriginalCoverSeriesCensusR46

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

def sourceRestriction (c : {c // c ∈ packet}) : OrdinaryIrreducibleCharacter S :=
  Classical.choose (E6InvolutionOriginalRestrictionR44.actual_restriction
    S s hs series hpartition z hz hcentral htwist (hmember c.val c.property))

theorem sourceRestriction_character (c : {c // c ∈ packet}) :
    (sourceRestriction S s hs series hpartition z hz hcentral htwist packet hmember c).character =
      (c.val : G → ℂ) ∘ S.subtype :=
  Classical.choose_spec (E6InvolutionOriginalRestrictionR44.actual_restriction
    S s hs series hpartition z hz hcentral htwist (hmember c.val c.property))

variable {N : Type} [Group N] [Finite N]
  (pi : N →* S) (hpi : Function.Surjective pi)

def coverModel (c : {c // c ∈ packet}) : OrdinaryIrreducibleCharacter N :=
  (sourceRestriction S s hs series hpartition z hz hcentral htwist packet hmember c).pullback
    pi hpi

def coverMap (c : {c // c ∈ packet}) : Irr N :=
  Irr.ofOrdinary (coverModel S s hs series hpartition z hz hcentral htwist packet hmember pi hpi c)

theorem coverMap_apply (c : {c // c ∈ packet}) (n : N) :
    coverMap S s hs series hpartition z hz hcentral htwist packet hmember pi hpi c n =
      c.val ((pi n : S) : G) := by
  change (sourceRestriction S s hs series hpartition z hz hcentral htwist packet hmember c).character (pi n) = _
  exact congrFun (sourceRestriction_character S s hs series hpartition z hz hcentral
    htwist packet hmember c) (pi n)

theorem coverMap_injective :
    Function.Injective
      (coverMap S s hs series hpartition z hz hcentral htwist packet hmember pi hpi) := by
  intro c d h
  apply Subtype.ext
  apply E6InvolutionOriginalRestrictionR44.restriction_injective
    S s hs series hpartition z hz hcentral htwist (hmember c.val c.property)
    (hmember d.val d.property)
  funext x
  obtain ⟨n, hn⟩ := hpi x
  have hv := congrArg (fun chi : Irr N => chi n) h
  rw [coverMap_apply, coverMap_apply, hn] at hv
  exact hv

theorem original_cover_image_card (hpacket : packet.card = 22) :
    Nat.card (Set.range
      (coverMap S s hs series hpartition z hz hcentral htwist packet hmember pi hpi)) = 22 := by
  classical
  let e := Equiv.ofInjective
    (coverMap S s hs series hpartition z hz hcentral htwist packet hmember pi hpi)
    (coverMap_injective S s hs series hpartition z hz hcentral htwist packet hmember pi hpi)
  exact (Nat.card_congr e).symm.trans (by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hpacket)

theorem original_cover_model_centre_trivial (hker : pi.ker = Subgroup.center N)
    (c : {c // c ∈ packet}) (n : N) (hn : n ∈ Subgroup.center N) :
    (coverModel S s hs series hpartition z hz hcentral htwist packet hmember pi hpi c).representation n = 1 := by
  have hp : pi n = 1 := MonoidHom.mem_ker.mp (hker.symm ▸ hn)
  change (sourceRestriction S s hs series hpartition z hz hcentral htwist packet hmember c).representation (pi n) = 1
  rw [hp, map_one]

theorem original_covering_series_card (hpacket : packet.card = 22)
    (coveringSeries : Set (Irr N))
    (hsource : coveringSeries = Set.range
      (coverMap S s hs series hpartition z hz hcentral htwist packet hmember pi hpi)) :
    Nat.card coveringSeries = 22 := by
  rw [hsource]
  exact original_cover_image_card S s hs series hpartition z hz hcentral htwist
    packet hmember pi hpi hpacket

theorem original_covering_proposition_two (hpacket : packet.card = 22)
    (hker : pi.ker = Subgroup.center N) (coveringSeries : Set (Irr N))
    (hsource : coveringSeries = Set.range
      (coverMap S s hs series hpartition z hz hcentral htwist packet hmember pi hpi)) :
    Nat.card coveringSeries = 22 ∧
      ∀ chi ∈ coveringSeries, ∃ X : OrdinaryIrreducibleCharacter N,
        Irr.ofOrdinary X = chi ∧ ∀ n ∈ Subgroup.center N, X.representation n = 1 := by
  refine ⟨original_covering_series_card S s hs series hpartition z hz hcentral htwist
    packet hmember pi hpi hpacket coveringSeries hsource, ?_⟩
  intro chi hchi
  rw [hsource] at hchi
  obtain ⟨c, hc⟩ := hchi
  refine ⟨coverModel S s hs series hpartition z hz hcentral htwist packet hmember pi hpi c,
    hc, ?_⟩
  intro n hn
  exact original_cover_model_centre_trivial S s hs series hpartition z hz hcentral
    htwist packet hmember pi hpi hker c n hn

end Feit.E6OriginalCoverSeriesCensusR46
