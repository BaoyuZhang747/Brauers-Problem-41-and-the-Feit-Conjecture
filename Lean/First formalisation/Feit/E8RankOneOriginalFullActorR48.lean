import Feit.E8RankOneOriginalSeriesR48
import Feit.E7NaturalFullActorCoverR43
import Feit.CyclicLiftCoinductionGeometryR25

/-! The E8 E7*A1 series on the literal original group S and standard
parabolic P. The original positive-field semidirect ambient and its actual
action are used throughout. Injectivity/surjectivity are the published
natural automorphism recognition, not a desired character-stabilizer input.
The carrier intersection is derived to be the SAME P, and the original
rank-one series construction supplies the pair and its lower field.
The cited source identifies P as its standard proper parabolic; no new
finite-group, root-system or Jordan theory is reconstructed here. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8RankOneOriginalFullActorR48
open CyclicAutomorphismAmbient
open E6TwistedTwoCommonReturnR45 MultiplicityOneTheoremR6
open CoprimeMultiplicitySourceGeometryR2

variable {S : Type} [Group S] [Fintype S]
  (phi : MulAut S) (P : Subgroup S) (hP : P.map phi.toMonoidHom = P)

local notation "N" => normal phi
local notation "H" => CyclicLiftQuotientR14.carrier phi P 1

include hP in
theorem original_intersection :
    N ⊓ H = CyclicLiftGeometryR14.lower phi P := by
  rw [inf_comm]
  exact CyclicLiftQuotientR14.intersection phi P 1 hP (Subgroup.one_mem _)
    (orderOf phi) rfl (map_one phi) (by simpa only [one_pow] using P.one_mem)

include hP in
theorem original_intersection_proper (hproper : P < ⊤) : N ⊓ H < N := by
  rw [original_intersection phi P hP]
  have h := (Subgroup.map_lt_map_iff_of_injective
    (f := (SemidirectProduct.inl : S →* Ambient phi))
    SemidirectProduct.inl_injective).mpr hproper
  simpa only [CyclicLiftGeometryR14.lower, ← MonoidHom.range_eq_map,
    SemidirectProduct.range_inl_eq_ker_rightHom, normal] using h

include hP in
theorem original_parabolic_image :
    ((H).subgroupOf N).map (normalEquiv phi).symm.toMonoidHom = P := by
  ext s
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hl : (n : Ambient phi) ∈ CyclicLiftGeometryR14.lower phi P := by
      rw [← original_intersection phi P hP]
      exact ⟨n.property, hn⟩
    obtain ⟨t, ht, he⟩ := hl
    change (n : Ambient phi).left ∈ P
    have hleft : t = (n : Ambient phi).left :=
      congrArg (fun a : Ambient phi => a.left) he
    exact hleft ▸ ht
  · intro hs
    refine ⟨normalEquiv phi s, ?_, ?_⟩
    · change (SemidirectProduct.inl s : Ambient phi) ∈ H
      exact Subgroup.mem_sup_left ⟨s, hs, rfl⟩
    · exact (normalEquiv phi).symm_apply_apply s

theorem original_centralizer
    (hfaithful : Function.Injective (CyclicLiftSourceTransportR14.action phi)) :
    Subgroup.centralizer (N : Set (Ambient phi)) = ⊥ := by
  rw [← conjugationAction_ker, MonoidHom.ker_eq_bot_iff]
  intro x y h
  apply hfaithful
  exact congrArg (MulAut.congr (normalEquiv phi).symm) h

theorem original_conjugation_surjective
    (hfull : Function.Surjective (CyclicLiftSourceTransportR14.action phi)) :
    Function.Surjective (conjugationAction N) := by
  intro a
  obtain ⟨x, hx⟩ := hfull ((MulAut.congr (normalEquiv phi).symm) a)
  exact ⟨x, (MulAut.congr (normalEquiv phi).symm).injective hx⟩

/-- Internal final adapter; its pair is constructed by the series theorem below. -/
def originalRealization
    (chi : Irr N) (rhoS : OrdinaryIrreducibleCharacter S)
    (hchar : ∀ n : N, chi n = rhoS.character ((normalEquiv phi).symm n))
    (hfull : Function.Surjective (CyclicLiftSourceTransportR14.action phi))
    (D : CyclotomicMatchedPairData N H chi.realization (conjugationImage N)) :
    CyclotomicMatchedPairRealization S rhoS rhoS.automorphismStabilizer := by
  have hNfull := original_conjugation_surjective phi hfull
  have hNstab : chi.realization.automorphismStabilizer = ⊤ := by
    rw [← E7NaturalFullActorCoverR43.full_actor D hNfull]
    exact MonoidHom.range_eq_top.mpr hNfull
  have htrace (n : N) : chi.realization.character n =
      rhoS.character ((normalEquiv phi).symm n) :=
    (congrFun chi.realization_character n).trans (hchar n)
  have hSstab : rhoS.automorphismStabilizer = ⊤ := by
    apply top_unique
    intro a _ s
    have ha : (MulAut.congr (normalEquiv phi) a) ∈ chi.realization.automorphismStabilizer := by
      rw [hNstab]
      trivial
    have hh := ha (normalEquiv phi s)
    change chi.realization.character (normalEquiv phi (a s)) =
      chi.realization.character (normalEquiv phi s) at hh
    simpa only [htrace, (normalEquiv phi).symm_apply_apply] using hh
  have himage : (conjugationImage N).map
      (MulAut.congr (normalEquiv phi).symm).toMonoidHom = ⊤ := by
    rw [← MonoidHom.range_comp]
    change (CyclicLiftSourceTransportR14.action phi).range = ⊤
    exact MonoidHom.range_eq_top.mpr hfull
  exact D.realizationOfUpperTrace rhoS rhoS.automorphismStabilizer (normalEquiv phi).symm
    (fun n => (D.upper_affords n).trans (htrace n)) (himage.trans hSstab.symm)

include hP in
theorem original_series_full_actor
    (hproper : P < ⊤)
    (hfaithful : Function.Injective (CyclicLiftSourceTransportR14.action phi))
    (hfull : Function.Surjective (CyclicLiftSourceTransportR14.action phi))
    {I : Type} (theta : I → Irr ((N).subgroupOf H)) (chi0 chi1 : I → Irr N)
    (htheta : ∀ i (a : H) (m : (N).subgroupOf H),
      theta i (conjugationAction ((N).subgroupOf H) a m) = theta i m)
    (q : ℕ) (hq : 1 < q) (hGM : ∀ i, (chi1 i).degree = q * (chi0 i).degree)
    (hdecomp : ∀ i, inducedCharacterFunction ((H).subgroupOf N)
      (intersectionCharacter N H (theta i)) = fun n => chi0 i n + chi1 i n)
    (series : Set (Irr N))
    (hsource : ∀ chi ∈ series, ∃ i b, chi = branch (chi0 i) (chi1 i) b)
    (hA : BrauerRealisationInput (Ambient phi)) (hN : BrauerRealisationInput N)
    (hH : BrauerRealisationInput H) (chi : Irr N) (hchi : chi ∈ series)
    (rhoS : OrdinaryIrreducibleCharacter S)
    (hchar : ∀ n : N, chi n = rhoS.character ((normalEquiv phi).symm n)) :
    ∃ i, ∃ R : CyclotomicMatchedPairRealization S rhoS rhoS.automorphismStabilizer,
      R.ambient = Ambient phi ∧ HEq R.normal N ∧ HEq R.lower H ∧
      (R.lower.subgroupOf R.normal).map R.normalEquiv.toMonoidHom = P ∧
      HEq R.pair.alpha ((theta i).realization.pullbackOfEquiv (intersectionEquiv N H).symm) ∧
      R.pair.alpha.field = (theta i).field ∧ rhoS.field ≤ (theta i).field := by
  obtain ⟨i, D, hlow, hfield, hupperfield⟩ := E8RankOneOriginalSeriesR48.original_series_matched
    N H (CyclicLiftQuotientR14.ambient_cover phi P 1)
    (original_intersection_proper phi P hP hproper) (original_centralizer phi hfaithful)
    theta chi0 chi1 htheta q hq hGM hdecomp series hsource hA hN hH chi hchi
  have hcharfield : chi.field = rhoS.field := by
    change characterField (chi : N → ℂ) = characterField rhoS.character
    rw [show (chi : N → ℂ) = rhoS.character ∘ (normalEquiv phi).symm from funext hchar]
    exact characterField_comp_eq_of_surjective rhoS.character (normalEquiv phi).symm
      (normalEquiv phi).symm.surjective
  let R := originalRealization phi P chi rhoS hchar hfull D
  refine ⟨i, R, rfl, HEq.rfl, HEq.rfl, ?_, ?_, hfield, ?_⟩
  · exact original_parabolic_image phi P hP
  · exact heq_of_eq hlow
  · rwa [hcharfield] at hupperfield

end Feit.E8RankOneOriginalFullActorR48
