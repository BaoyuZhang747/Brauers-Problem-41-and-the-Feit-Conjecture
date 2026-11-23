import Feit.CyclicLiftFiniteCyclotomicModelR16
import Feit.CyclicCoprimeVirtualExtensionR11
import Feit.CyclicLiftRestrictionR15

/-! Original Levi traces and the uniqueness of their actual cyclic-automorphism
line. Uniqueness is the existing character-extension torsor transported through
the proved lower quotient and ambient quotient equivalences; no character-value
cancellation or arbitrary replacement group is used. -/
noncomputable section
namespace Feit.CyclicLeviCharacterLineR28
open CyclicAutomorphismAmbient
open CyclicLiftGeometryR14 (lower)
open CyclicLiftQuotientR14 (carrier lowerNormal eta)
open CyclicLiftSourceTransportR14 (lowerHom)

variable {S : Type*} [Group S] [Fintype S]
  (phi : MulAut S) (L : Subgroup S) (hL : L.map phi.toMonoidHom = L) {d : ℕ}
  (rho : Representation ℂ L (Fin d → ℂ)) (hirr : Representation.IsIrreducible rho)
  (Xi : Representation ℂ (carrier phi L 1) (Fin d → ℂ))
  (hext : ∀ l : L, Xi (lowerHom phi L 1 l) = rho l)

def sourceCharacter : Irr L :=
  Irr.ofOrdinary { dimension := d, representation := rho, irreducible := hirr }

def lowerCharacter : Irr (carrier phi L 1) :=
  Irr.ofOrdinary {
    dimension := d
    representation := Xi
    irreducible := CyclicLiftFiniteCyclotomicModelR16.original_irreducible
      phi L 1 rho Xi hext hirr }

include hL hirr hext in
theorem line_unique (a b : Subgroup.zpowers phi →* ℂˣ)
    (hab : ∀ h : carrier phi L 1,
      (a (h : Ambient phi).right : ℂ) * Xi.character h =
        (b (h : Ambient phi).right : ℂ) * Xi.character h) : a = b := by
  classical
  let N := (lower phi L).subgroupOf (carrier phi L 1)
  letI := lowerNormal phi L 1 hL (Subgroup.one_mem _)
  let theta0 : OrdinaryIrreducibleCharacter L :=
    { dimension := d, representation := rho, irreducible := hirr }
  let theta : Irr N := Irr.ofOrdinary
    (theta0.pullbackOfEquiv (CyclicLiftRestrictionR15.lowerEquiv phi L 1).symm)
  let base : CharacterExtensions N theta :=
    ⟨lowerCharacter phi L rho hirr Xi hext, fun l =>
      CyclicLiftRestrictionR15.restriction_character phi L 1 Xi rho hext l⟩
  let e : carrier phi L 1 ⧸ N ≃* Subgroup.zpowers phi :=
    (eta phi L 1 hL (Subgroup.one_mem _) (orderOf phi) rfl (map_one phi)
      (Subgroup.pow_mem L (Subgroup.one_mem _) (orderOf phi))).trans (quotientEquiv phi)
  have he (h : carrier phi L 1) : e (QuotientGroup.mk' N h) = (h : Ambient phi).right := by
    change quotientEquiv phi
      (eta phi L 1 hL (Subgroup.one_mem _) (orderOf phi) rfl (map_one phi)
        (Subgroup.pow_mem L (Subgroup.one_mem _) (orderOf phi)) (QuotientGroup.mk' N h)) = _
    rw [CyclicLiftQuotientR14.eta_mk, quotientEquiv_mk]
  let l1 := a.comp e.toMonoidHom
  let l2 := b.comp e.toMonoidHom
  have heq : l1 • base = l2 • base := by
    apply CharacterExtensions.ext N theta
    intro h
    rw [CharacterExtensions.smul_apply, CharacterExtensions.smul_apply]
    change (a (e (QuotientGroup.mk' N h)) : ℂ) * Xi.character h =
      (b (e (QuotientGroup.mk' N h)) : ℂ) * Xi.character h
    rw [he]
    exact hab h
  obtain ⟨ell, hell, huniq⟩ := CharacterExtensions.existsUnique_twist N theta base (l2 • base)
  have hl : l1 = l2 := (huniq l1 heq).trans (huniq l2 rfl).symm
  apply MonoidHom.ext
  intro z
  obtain ⟨q, rfl⟩ := e.surjective z
  exact DFunLike.congr_fun hl q

end Feit.CyclicLeviCharacterLineR28
