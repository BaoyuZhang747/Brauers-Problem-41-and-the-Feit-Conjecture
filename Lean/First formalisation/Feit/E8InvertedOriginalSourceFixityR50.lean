import Feit.CyclicLiftInvariantExtensionR31

/-! The actual lower cuspidal character in the E8 inverted-split proof.
The source facts describe the SAME central twist and unipotent character
under the SAME positive field action and opposition representative.
Their product is proved fixed by n*phi; an extension on the literal carrier
is then constructed. Neither source fixation nor an extension is assumed.
The period condition on the central twist is enough; no exact order or
field-of-values realization is required. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8InvertedOriginalSourceFixityR50

open CyclicLiftInflatedSourceR14 (lowerAction)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

variable {G : Type*} [Group G] [Fintype G]
  (phi : MulAut G) (L : Subgroup G) (n : G)
  (hL : L.map phi.toMonoidHom = L)
  (hn : n ∈ Subgroup.normalizer (L : Set G))

private theorem lower_action_composition (l : L) :
    lowerAction phi L n hL hn l =
      CoinducedAutomorphismTransportR13.subgroupEquiv (MulAut.conj n) L L
        (Subgroup.mem_normalizer_iff_map_conj_eq.mp hn)
        (lowerAction phi L 1 hL (Subgroup.one_mem _) l) := by
  apply Subtype.ext
  change CyclicLiftSourceTransportR14.action phi (CyclicLiftGeometryR14.lift phi n) l =
    MulAut.conj n (CyclicLiftSourceTransportR14.action phi
      (CyclicLiftGeometryR14.lift phi 1) l)
  rw [CyclicLiftSourceTransportR14.action_lift, CyclicLiftSourceTransportR14.action_lift]
  simp only [MulAut.mul_apply, MulAut.conj_apply, one_mul, inv_one, mul_one]

/-- The two inversions and the two unipotent fixities imply fixation of
the original twisted character by the literal corrected field lift. -/
theorem original_twisted_lower_fixed
    (p m : ℕ) (hresidue : m ∣ p + 1)
    (epsilon : L →* ℂˣ) (hperiod : epsilon ^ m = 1)
    (rho lam : OrdinaryIrreducibleCharacter L)
    (htwist : ∀ l : L, lam.character l = (epsilon l : ℂ) * rho.character l)
    (hFp : ∀ l : L,
      epsilon (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = epsilon l ^ p)
    (hN : ∀ l : L, epsilon (CoinducedAutomorphismTransportR13.subgroupEquiv
      (MulAut.conj n) L L (Subgroup.mem_normalizer_iff_map_conj_eq.mp hn) l) = (epsilon l)⁻¹)
    (hRhoFp : ∀ l : L,
      rho.character (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = rho.character l)
    (hRhoN : ∀ l : L, rho.character (CoinducedAutomorphismTransportR13.subgroupEquiv
      (MulAut.conj n) L L (Subgroup.mem_normalizer_iff_map_conj_eq.mp hn) l) = rho.character l) :
    ∀ l : L, lam.character (lowerAction phi L n hL hn l) = lam.character l := by
  have hp (l : L) : epsilon l ^ p = (epsilon l)⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    have hper := DFunLike.congr_fun hperiod l
    change epsilon l ^ m = 1 at hper
    rw [← pow_succ]
    obtain ⟨k, hk⟩ := hresidue
    rw [hk, pow_mul, hper, one_pow]
  intro l
  rw [htwist, lower_action_composition phi L n hL hn l,
    hN, hFp, hRhoN, hRhoFp, htwist]
  rw [hp l, inv_inv]

/-- Even field order requires only n² in L, not n^r=1. -/
theorem original_even_lift_power (r : ℕ) (hr : Even r) (hsquare : n ^ 2 ∈ L) :
    n ^ r ∈ L := by
  obtain ⟨k, hk⟩ := hr
  rw [hk, ← two_mul, pow_mul]
  exact L.pow_mem hsquare k

/-- Choose Xi on the original carrier after deriving its character invariance.
Its restriction equals the given lam representation on the SAME coordinate space. -/
theorem exists_original_lower_extension
    (r : ℕ) (hr : Even r) (horder : orderOf phi = r) (hfix : phi n = n)
    (hsquare : n ^ 2 ∈ L)
    (p m : ℕ) (hresidue : m ∣ p + 1)
    (epsilon : L →* ℂˣ) (hperiod : epsilon ^ m = 1)
    (rho lam : OrdinaryIrreducibleCharacter L)
    (htwist : ∀ l : L, lam.character l = (epsilon l : ℂ) * rho.character l)
    (hFp : ∀ l : L,
      epsilon (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = epsilon l ^ p)
    (hN : ∀ l : L, epsilon (CoinducedAutomorphismTransportR13.subgroupEquiv
      (MulAut.conj n) L L (Subgroup.mem_normalizer_iff_map_conj_eq.mp hn) l) = (epsilon l)⁻¹)
    (hRhoFp : ∀ l : L,
      rho.character (lowerAction phi L 1 hL (Subgroup.one_mem _) l) = rho.character l)
    (hRhoN : ∀ l : L, rho.character (CoinducedAutomorphismTransportR13.subgroupEquiv
      (MulAut.conj n) L L (Subgroup.mem_normalizer_iff_map_conj_eq.mp hn) l) = rho.character l) :
    ∃ Xi : Representation ℂ (carrier phi L n) (Fin lam.dimension → ℂ),
      ∀ l : L, Xi (lowerHom phi L n l) = lam.representation l := by
  apply CyclicLiftInvariantExtensionR31.exists_representation phi L n hL hn
    r horder hfix (original_even_lift_power L n r hr hsquare)
    lam.representation lam.irreducible
  exact original_twisted_lower_fixed phi L n hL hn p m hresidue epsilon hperiod
    rho lam htwist hFp hN hRhoFp hRhoN

#check original_twisted_lower_fixed
#check original_even_lift_power
#check exists_original_lower_extension
end Feit.E8InvertedOriginalSourceFixityR50
