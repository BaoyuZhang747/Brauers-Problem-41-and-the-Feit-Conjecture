import Feit.E6FaithfulOrbitFieldsR54
import Feit.E6FaithfulOddMatchedR54
import Feit.E6FaithfulFullActorR54
import Feit.TypeASourceTransportR43

/-! Original faithful E6 odd-order constituent-orbit construction. Select
the actual duality point once, derive its field and field-generator
invariance from the raw torsor maps, construct its upper/lower pair, and
attach the full actor. Other constituents use the SAME pair through their
actual diagonal automorphisms. The chosen diagonal lifts are NOT assumed
to form a homomorphism or commute. Actual E6 orbit/trace/cover geometry
remains an internal population obligation; no whole E6 assertion is made. -/
noncomputable section
set_option Elab.async false
namespace Feit.E6FaithfulOddOrbitR54
open CyclicAutomorphismAmbient

variable {D T N : Type} [CommGroup D] [Finite D] [Torsor D T]
  [Group N] [Fintype N] (rho : T → OrdinaryIrreducibleCharacter N)

/-- Raw trace covariance on the free actual torsor excludes the two
nonidentity diagonal cosets without assuming the desired stabilizer. -/
theorem diagonal_nonfixed
    (hlabels : Function.Injective (fun t => (rho t).character))
    (d : D) (hd : orderOf d = 3) (delta : MulAut N)
    (htrace : ∀ (j : Fin 3) t n,
      (rho (d ^ (j : ℕ) • t)).character n = (rho t).character ((delta ^ (j : ℕ)) n)) :
    ∀ t (j : Fin 3), j ≠ 0 →
      ¬ ∀ n, (rho t).character ((delta ^ (j : ℕ)) n) = (rho t).character n := by
  intro t j hj hfix
  have he : d ^ (j : ℕ) • t = t := hlabels (funext (fun n => (htrace j t n).trans (hfix n)))
  have hone : d ^ (j : ℕ) = 1 := smul_right_cancel t (by simpa only [one_smul] using he)
  have hpos : (j : ℕ) ≠ 0 := by
    intro h
    apply hj
    exact Fin.ext h
  exact pow_ne_one_of_lt_orderOf hpos (by rw [hd]; exact j.isLt) hone

variable [IsCyclic (Subgroup.center N)]
  (hcard : Nat.card D = 3) (hcenter : Nat.card (Subgroup.center N) = 3)
  (hfaithful : ∀ t, Function.Injective (rho t).centralCharacter)
  (hnonabelian : ¬ IsMulCommutative N)
  (hlabels : Function.Injective (fun t => (rho t).character))
  (d : D) (hd : orderOf d = 3) (phi delta gamma : MulAut N)
  (hdiagonal : ∀ (j : Fin 3) t n,
    (rho (d ^ (j : ℕ) • t)).character n = (rho t).character ((delta ^ (j : ℕ)) n))
  (hform : E6FaithfulFullActorR54.CenterKernelNormalForm phi delta)
  (iota : T → T) (hiota : OddAffineTorsor.IsAffineInversion (G := D) iota)
  (hduality : ∀ t n, (rho (iota t)).character (gamma n) = star ((rho t).character n))
  (s : T → T) (hs : Function.Commute iota s)
  (htranslate : ∀ (d : D) t, s (d • t) = d • s t)
  (hdomain : ∀ t n, (rho (s t)).character n = (rho t).character (phi n))
  (hB : BrauerRealisationInput N)
  (hK : cyclotomicField 3 ≤ cyclotomicClosure)
  (coefficient : (IntermediateField.restrict hK).fixingSubgroup → T → T)
  (hcommute : ∀ sigma, Function.Commute iota (coefficient sigma))
  (hcoefficient_translate : ∀ sigma (d : D) t,
    coefficient sigma (d • t) = d • coefficient sigma t)
  (hcoefficient_trace : ∀ sigma t,
    Irr.galoisConjugate hB sigma.val (Irr.ofOrdinary (rho t)) =
      Irr.ofOrdinary (rho (coefficient sigma t)))
  (hodd : Odd (orderOf phi)) (hA : BrauerRealisationInput (Ambient phi))
  (houter : ∀ q : Subgroup.zpowers phi,
    q.val ∈ (MulAut.conj : N →* MulAut N).range → q = 1)
  (j : MulAut (Ambient phi)) (hj : (normal phi).map j.toMonoidHom = normal phi)
  (hrestriction : ∀ n,
    (normalEquiv phi).symm
      (CharacterExtensions.subgroupAut (normal phi) j hj (normalEquiv phi n)) = gamma n)
  (hquot : ∀ a : Ambient phi,
    QuotientGroup.mk' (normal phi) (j a) = QuotientGroup.mk' (normal phi) a)

include hcard hcenter hfaithful hnonabelian hlabels hd hdiagonal hform hiota
  hduality hs htranslate hdomain hB hK hcommute hcoefficient_translate
  hcoefficient_trace hodd hA houter hrestriction hquot in
/-- The selected actual constituent gets a full-stabilizer realization
from raw original data, with no field, invariant-character or pair premise. -/
theorem exists_selected_pair :
    ∃ t, iota t = t ∧ Nonempty (CyclotomicMatchedPairRealization N (rho t)
      (rho t).automorphismStabilizer) := by
  obtain ⟨t,ht,_⟩ := E6FaithfulOrbitFieldsR54.exists_unique_duality rho hcard
    iota hiota gamma hduality
  have hinv := E6FaithfulOrbitFieldsR54.domain_values_fixed rho hcard iota hiota
    phi s hs htranslate hdomain t
  have hfield := E6FaithfulOrbitFieldsR54.fields_eq_cubic rho hcard hcenter
    hfaithful iota hiota hB hK coefficient hcommute hcoefficient_translate hcoefficient_trace t
  have hdual : ∀ x : normal phi,
      ((rho t).pullbackOfEquiv (normalEquiv phi).symm).character
        (CharacterExtensions.subgroupAut (normal phi) j hj x) =
      star (((rho t).pullbackOfEquiv (normalEquiv phi).symm).character x) := by
    intro x
    obtain ⟨n,rfl⟩ := (normalEquiv phi).surjective x
    change (rho t).character ((normalEquiv phi).symm
      (CharacterExtensions.subgroupAut (normal phi) j hj (normalEquiv phi n))) =
      star ((rho t).character ((normalEquiv phi).symm (normalEquiv phi n)))
    rw [hrestriction, MulEquiv.symm_apply_apply]
    exact ht.2 n
  obtain ⟨X,Y,P,_⟩ := E6FaithfulOddMatchedR54.exists_same_pair phi (rho t)
    (hfaithful t) hcenter hnonabelian hfield hodd hA hinv houter j hj hdual hquot
  refine ⟨t,ht.1,?_⟩
  exact ⟨E6FaithfulFullActorR54.preserve_pair phi delta (rho t) hform (hfaithful t)
    (diagonal_nonfixed rho hlabels d hd delta hdiagonal t) P⟩

include hcard hcenter hfaithful hnonabelian hlabels hd hdiagonal hform hiota
  hduality hs htranslate hdomain hB hK hcommute hcoefficient_translate
  hcoefficient_trace hodd hA houter hrestriction hquot in
/-- Transport the selected construction to every constituent by its
literal diagonal automorphism. No group law for the chosen lifts is used. -/
theorem exists_orbit_pairs
    (diagonal : D → MulAut N)
    (htransport : ∀ d t n,
      (rho (d • t)).character n = (rho t).character (diagonal d n)) :
    ∀ t, Nonempty (CyclotomicMatchedPairRealization N (rho t)
      (rho t).automorphismStabilizer) := by
  obtain ⟨t0,_,⟨P⟩⟩ := exists_selected_pair rho hcard hcenter hfaithful hnonabelian
    hlabels d hd phi delta gamma hdiagonal hform iota hiota hduality s hs htranslate
    hdomain hB hK coefficient hcommute hcoefficient_translate hcoefficient_trace
    hodd hA houter j hj hrestriction hquot
  intro t
  let e : N ≃* N := (diagonal (t /ₛ t0)).symm
  have htrace : ∀ n, (rho t0).character n = (rho t).character (e n) := by
    intro n
    have he := htransport (t /ₛ t0) t0 (e n)
    rw [sdiv_smul] at he
    change (rho t).character (e n) =
      (rho t0).character ((diagonal (t /ₛ t0)) ((diagonal (t /ₛ t0)).symm n)) at he
    rw [MulEquiv.apply_symm_apply] at he
    exact he.symm
  exact ⟨TypeASourceTransportR43.onEquiv P (rho t) e htrace (rho t).automorphismStabilizer
    (TypeASourceTransportR43.stabilizer_map_of_trace (rho t) e htrace)⟩

end Feit.E6FaithfulOddOrbitR54
