import Feit.CyclicLeviInvariantExtensionR31

/-! Character invariance constructs an extension on the original cyclic
carrier with a prescribed lift n. Its quotient is the full ambient cyclic
factor. The extension uses the same Fin d space and restricts exactly to rho;
neither n^r = 1 nor an extension or return witness is assumed. -/
noncomputable section
namespace Feit.CyclicLiftInvariantExtensionR31

open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier generator lowerNormal eta)
open CyclicLiftSourceTransportR14 (lowerHom)
open CyclicLiftRestrictionR15 (lowerEquiv)
open CyclicLiftInflatedSourceR14 (lowerAction lowerHom_conjugate)
open OriginalCoefficientQuotientReturnR15 (coordinate)

variable {S : Type*} [Group S] [Fintype S]
  (phi : MulAut S) (L : Subgroup S) (n : S)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set S))
  (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) (hpow : n ^ r ∈ L)

local notation "HL" => carrier phi L n
local notation "NL" => Subgroup.subgroupOf (lower phi L) HL

set_option Elab.async false

include r horder hfix hpow in
/-- The original lift generates the full ambient cyclic quotient. -/
theorem quotient_generator :
    letI := lowerNormal phi L n hL hn
    Subgroup.zpowers (QuotientGroup.mk' NL (generator phi L n)) = ⊤ := by
  letI := lowerNormal phi L n hL hn
  let e := eta phi L n hL hn r horder hfix hpow
  apply top_unique
  intro q _
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
    (CyclicAutomorphismAmbient.generator_spans phi (e q))
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨z, e.injective ?_⟩
  rw [map_zpow, CyclicLiftQuotientR14.eta_generator]
  exact hz

variable {d : ℕ} (rho : Representation ℂ L (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho)

include r horder hfix hpow in
/-- Invariance under the literal n-phi action gives full carrier invariance. -/
theorem lower_character_invariant
    (hinv : ∀ l : L, rho.character (lowerAction phi L n hL hn l) = rho.character l) :
    letI := lowerNormal phi L n hL hn
    let theta := Irr.ofOrdinary (({
      dimension := d, representation := rho, irreducible := hirr } :
        OrdinaryIrreducibleCharacter L).pullbackOfEquiv (lowerEquiv phi L n).symm)
    ∀ a : HL, ∀ m : NL, theta (conjugationAction NL a m) = theta m := by
  classical
  letI := lowerNormal phi L n hL hn
  let theta : Irr NL := Irr.ofOrdinary (({
    dimension := d, representation := rho, irreducible := hirr } :
      OrdinaryIrreducibleCharacter L).pullbackOfEquiv (lowerEquiv phi L n).symm)
  change ∀ a : HL, ∀ m : NL, theta (conjugationAction NL a m) = theta m
  let K := (CyclicAutomorphismAmbient.characterStabilizer theta).comap
    (conjugationAction NL)
  have hi (m : NL) : (m : HL) ∈ K := by
    change ∀ v : NL, theta (conjugationAction NL (m : HL) v) = theta v
    intro v
    change theta (m * v * m⁻¹) = theta v
    exact theta.apply_conj v m
  have hg : generator phi L n ∈ K := by
    change ∀ m : NL, theta (conjugationAction NL (generator phi L n) m) = theta m
    intro m
    obtain ⟨l, rfl⟩ := (lowerEquiv phi L n).surjective m
    have hc : conjugationAction NL (generator phi L n) (lowerEquiv phi L n l) =
        lowerEquiv phi L n (lowerAction phi L n hL hn l) := by
      apply Subtype.ext
      exact lowerHom_conjugate phi L n hL hn l
    rw [hc]
    change rho.character ((lowerEquiv phi L n).symm
      (lowerEquiv phi L n (lowerAction phi L n hL hn l))) =
      rho.character ((lowerEquiv phi L n).symm (lowerEquiv phi L n l))
    simpa only [MulEquiv.symm_apply_apply] using hinv l
  intro a m
  obtain ⟨x, rfl⟩ := CyclicQuotientActionExtension.toAmbient_surjective
    NL (generator phi L n) (quotient_generator phi L n hL hn r horder hfix hpow) a
  have hx : CyclicQuotientActionExtension.toAmbient NL (generator phi L n) x ∈ K := by
    change (x.left : HL) * generator phi L n ^ Multiplicative.toAdd x.right ∈ K
    exact K.mul_mem (hi x.left) (K.zpow_mem hg _)
  exact hx m

include hirr r horder hfix hpow in
/-- Choose one extension on the same original coordinate space. -/
theorem exists_representation
    (hinv : ∀ l : L, rho.character (lowerAction phi L n hL hn l) = rho.character l) :
    ∃ Xi : Representation ℂ HL (Fin d → ℂ),
      ∀ l : L, Xi (lowerHom phi L n l) = rho l := by
  classical
  letI := lowerNormal phi L n hL hn
  letI : IsCyclic (HL ⧸ NL) := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨QuotientGroup.mk' NL (generator phi L n),
      quotient_generator phi L n hL hn r horder hfix hpow⟩
  letI : Representation.IsIrreducible rho := hirr
  let rho0 : OrdinaryIrreducibleCharacter L :=
    { dimension := d, representation := rho, irreducible := hirr }
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp rho0.degree_pos
  let theta : Irr NL := Irr.ofOrdinary (rho0.pullbackOfEquiv (lowerEquiv phi L n).symm)
  let X : CharacterExtensions NL theta := Classical.choice
    (CyclicIrreducibleExtension.nonempty_characterExtensions NL theta
      (lower_character_invariant phi L n hL hn r horder hfix hpow rho hirr hinv))
  let R := X.val.realization.representation
  have hchar : rho.character = Representation.character (R.comp (lowerHom phi L n)) := by
    funext l
    have hx := X.property (lowerEquiv phi L n l)
    change X.val (lowerHom phi L n l) =
      rho.character ((lowerEquiv phi L n).symm (lowerEquiv phi L n l)) at hx
    rw [MulEquiv.symm_apply_apply] at hx
    change rho.character l = Representation.character R (lowerHom phi L n l)
    exact hx.symm.trans (congrFun (Irr.realization_character X.val) _).symm
  obtain ⟨e⟩ := nonempty_representationEquiv_of_character_eq_of_irreducible_left
    rho (R.comp (lowerHom phi L n)) hchar
  let Xi := coordinate e.toLinearEquiv.symm R
  refine ⟨Xi, ?_⟩
  intro l
  apply LinearMap.ext
  intro x
  change e.toLinearEquiv.symm
    (R (lowerHom phi L n l) (e.toLinearEquiv x)) = rho l x
  have he := Representation.IntertwiningMap.isIntertwining
    rho (R.comp (lowerHom phi L n)) e.toIntertwiningMap l x
  change e.toLinearEquiv (rho l x) = R (lowerHom phi L n l) (e.toLinearEquiv x) at he
  rw [← he, e.toLinearEquiv.symm_apply_apply]

#check quotient_generator
#check lower_character_invariant
#check exists_representation

end Feit.CyclicLiftInvariantExtensionR31
