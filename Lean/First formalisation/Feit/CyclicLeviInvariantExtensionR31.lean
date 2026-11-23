import Feit.CyclicLeviPrescribedCharacterR29
import Feit.CyclicLiftLeviProjectionR25
import Feit.CyclicAutomorphismCharacters

/-! Character invariance constructs a complex extension on the original
cyclic Levi carrier and the original coordinate space. The cyclic factor
remains the ambient automorphism group, even when its Levi action has kernel. -/
noncomputable section
namespace Feit.CyclicLeviInvariantExtensionR31

open CyclicLiftGeometryR14 (lower lift)
open CyclicLiftQuotientR14 (carrier generator lowerNormal)
open CyclicLiftSourceTransportR14 (lowerHom action)
open CyclicLiftRestrictionR15 (lowerEquiv)
open CyclicLiftInflatedSourceR14 (lowerAction lowerHom_conjugate)

variable {S : Type*} [Group S] [Fintype S]
  (phi : MulAut S) (L : Subgroup S) (hL : L.map phi.toMonoidHom = L)
  {d : ℕ} (rho : Representation ℂ L (Fin d → ℂ))
  (hirr : Representation.IsIrreducible rho)

local notation "HL" => carrier phi L 1
local notation "NL" => Subgroup.subgroupOf (lower phi L) HL

set_option Elab.async false

/-- Inner character invariance and the actual quotient generator give
invariance under the full original cyclic carrier. -/
theorem lower_character_invariant
    (hinv : ∀ l : L,
      rho.character (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = rho.character l) :
    letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
    let theta := Irr.ofOrdinary (({
      dimension := d, representation := rho, irreducible := hirr } :
        OrdinaryIrreducibleCharacter L).pullbackOfEquiv (lowerEquiv phi L 1).symm)
    ∀ a : HL, ∀ n : NL, theta (conjugationAction NL a n) = theta n := by
  classical
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  let theta : Irr NL := Irr.ofOrdinary (({
    dimension := d, representation := rho, irreducible := hirr } :
      OrdinaryIrreducibleCharacter L).pullbackOfEquiv (lowerEquiv phi L 1).symm)
  change ∀ a : HL, ∀ n : NL, theta (conjugationAction NL a n) = theta n
  let K := (CyclicAutomorphismAmbient.characterStabilizer theta).comap
    (conjugationAction NL)
  have hn (n : NL) : (n : HL) ∈ K := by
    change ∀ m : NL, theta (conjugationAction NL (n : HL) m) = theta m
    intro m
    change theta (n * m * n⁻¹) = theta m
    exact theta.apply_conj m n
  have hg : generator phi L 1 ∈ K := by
    change ∀ n : NL, theta (conjugationAction NL (generator phi L 1) n) = theta n
    intro n
    obtain ⟨l, rfl⟩ := (lowerEquiv phi L 1).surjective n
    have hc : conjugationAction NL (generator phi L 1) (lowerEquiv phi L 1 l) =
        lowerEquiv phi L 1 (lowerAction phi L 1 hL (Subgroup.one_mem _) l) := by
      apply Subtype.ext
      exact lowerHom_conjugate phi L 1 hL (Subgroup.one_mem _) l
    rw [hc]
    change rho.character ((lowerEquiv phi L 1).symm
      (lowerEquiv phi L 1 (lowerAction phi L 1 hL (Subgroup.one_mem _) l))) =
      rho.character ((lowerEquiv phi L 1).symm (lowerEquiv phi L 1 l))
    simpa only [MulEquiv.symm_apply_apply] using hinv l
  intro a n
  obtain ⟨x, rfl⟩ := CyclicQuotientActionExtension.toAmbient_surjective
    NL (generator phi L 1) (CyclicLiftLeviProjectionR25.quotient_generator phi L hL) a
  have hx : CyclicQuotientActionExtension.toAmbient NL (generator phi L 1) x ∈ K := by
    change (x.left : HL) * generator phi L 1 ^ Multiplicative.toAdd x.right ∈ K
    exact K.mul_mem (hn x.left) (K.zpow_mem hg _)
  exact hx n

include hirr in
/-- Choose one complex extension and put it on the prescribed original space. -/
theorem exists_representation
    (hinv : ∀ l : L,
      rho.character (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = rho.character l) :
    ∃ Xi : Representation ℂ HL (Fin d → ℂ),
      ∀ l : L, Xi (lowerHom phi L 1 l) = rho l := by
  classical
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  letI : IsCyclic (HL ⧸ NL) := isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨QuotientGroup.mk' NL (generator phi L 1),
      CyclicLiftLeviProjectionR25.quotient_generator phi L hL⟩
  let theta : Irr NL := Irr.ofOrdinary (({
    dimension := d, representation := rho, irreducible := hirr } :
      OrdinaryIrreducibleCharacter L).pullbackOfEquiv (lowerEquiv phi L 1).symm)
  let X : CharacterExtensions NL theta := Classical.choice
    (CyclicIrreducibleExtension.nonempty_characterExtensions NL theta
      (lower_character_invariant phi L hL rho hirr hinv))
  obtain ⟨Xi, hext, _⟩ :=
    CyclicLeviPrescribedCharacterR29.exists_representation phi L rho hirr X
  exact ⟨Xi, hext⟩

include hirr in
/-- Exceptional-source invariance supplies an extension for the ordinary
square field automorphism, on its full original cyclic carrier. -/
theorem exists_square_representation
    (hinv : ∀ l : L,
      rho.character (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = rho.character l) :
    ∃ Xi : Representation ℂ (carrier (phi ^ 2) L 1) (Fin d → ℂ),
      ∀ l : L, Xi (lowerHom (phi ^ 2) L 1 l) = rho l := by
  have hL2 : L.map (phi ^ 2).toMonoidHom = L := by
    rw [pow_two]
    change L.map (phi.toMonoidHom.comp phi.toMonoidHom) = L
    rw [← Subgroup.map_map, hL, hL]
  apply exists_representation (phi ^ 2) L hL2 rho hirr
  intro l
  have he : lowerAction (phi ^ 2) L 1 hL2 (Subgroup.one_mem _) l =
      lowerAction phi L 1 hL (Subgroup.one_mem _)
        (lowerAction phi L 1 hL (Subgroup.one_mem _) l) := by
    apply Subtype.ext
    change action (phi ^ 2) (lift (phi ^ 2) (1 : S)) (l : S) =
      action phi (lift phi (1 : S)) (action phi (lift phi (1 : S)) (l : S))
    simp only [CyclicLiftSourceTransportR14.action_lift, map_one, one_mul,
      pow_two, MulAut.mul_apply]
  rw [he, hinv, hinv]

#check lower_character_invariant
#check exists_representation
#check exists_square_representation

end Feit.CyclicLeviInvariantExtensionR31
