import Feit.FixedCoverDerivedR36
import Feit.FixedCoverCarrierLineR36
import Feit.FiniteCyclicCarrierReturn

/-! The original fixed-cover carrier, using the actual quotient preimage and
derived complement. All disjointness and fixedness inputs of the line helper
are discharged here. The complementary group is retained literally; its
generator has square one, and may have order one. No finiteness of N is used.
-/
noncomputable section
namespace Feit.FixedCoverCarrierOriginalR36
open FixedCoverDerivedR36 FixedCoverCarrierLineR36

private theorem two_cases {G : Type*} [Group G] (z g : G)
    (hz : orderOf z = 2) (hg : g ∈ Subgroup.zpowers z) : g = 1 ∨ g = z := by
  classical
  have hf : IsOfFinOrder z := orderOf_pos_iff.mp (by rw [hz]; decide)
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp
    (hf.mem_zpowers_iff_mem_range_orderOf.mp hg)
  have hj2 : j < 2 := by simpa only [Finset.mem_range, hz] using hj
  have hcases : j = 0 ∨ j = 1 := by omega
  rcases hcases with rfl | rfl
  · exact Or.inl (by simpa only [pow_zero] using he.symm)
  · exact Or.inr (by simpa only [pow_one] using he.symm)

variable {N A : Type*} [Group N] [Group A]

/-- Every automorphism fixes the original two-element centre pointwise. -/
theorem centre_two_fixed (z : Subgroup.center N)
    (hz : ∀ c : Subgroup.center N, c ∈ Subgroup.zpowers z)
    (ho : orderOf z = 2) (a : MulAut N) (c : Subgroup.center N) : a c = c := by
  rcases two_cases z c ho (hz c) with hc | hc
  · subst c; exact map_one a
  · subst c
    let w := Subgroup.centerCongr a z
    rcases two_cases z w ho (hz w) with hw | hw
    · have hz1 : z = 1 := (Subgroup.centerCongr a).injective
        (hw.trans (map_one (Subgroup.centerCongr a)).symm)
      have : (1 : ℕ) = 2 := by simpa only [hz1, orderOf_one] using ho
      omega
    · exact congrArg Subtype.val hw

/-- The original lower/upper groups and one prescribed line, with exact fields. -/
theorem original_carrier
    (phi : A →* MulAut N) (gamma : A)
    (hgen : ∀ a : A, a ∈ Subgroup.zpowers gamma) (hgamma2 : gamma ^ 2 = 1)
    (z : Subgroup.center N) (hz : ∀ c : Subgroup.center N, c ∈ Subgroup.zpowers z)
    (hzorder : orderOf z = 2)
    (U : Subgroup (N ⧸ Subgroup.center N)) [Group.IsPerfect U]
    (hM : TrivialMultiplierInput U)
    (hgamma : ∀ g : N, QuotientGroup.mk' (Subgroup.center N) g ∈ U →
      QuotientGroup.mk' (Subgroup.center N) (phi gamma g) =
        QuotientGroup.mk' (Subgroup.center N) g)
    (x : commutator (U.comap (QuotientGroup.mk' (Subgroup.center N))))
    {n : ℕ} (hn : 0 < n) (horder : orderOf ((x : U.comap (QuotientGroup.mk' (Subgroup.center N))) : N) = n)
    (zeta : ℂˣ) (hzeta : IsPrimitiveRoot (zeta : ℂ) n) :
    let K := U.comap (QuotientGroup.mk' (Subgroup.center N))
    let xN : N := (x : K)
    let L := Subgroup.center N ⊔ Subgroup.zpowers xN
    let H := L.map (SemidirectProduct.inl : N →* N ⋊[phi] A) ⊔
      (SemidirectProduct.inr : A →* N ⋊[phi] A).range
    ∃ (_hL : Finite L) (hH : Finite H),
      letI := hH
      ∃ eL : Subgroup.center N × Subgroup.zpowers xN ≃* L,
        (∀ v, (eL v : N) = (v.1 : N) * (v.2 : N)) ∧
      ∃ e : L × A ≃* H,
        (∀ v, (e v : N ⋊[phi] A) = ⟨v.1, v.2⟩) ∧
        ∃ (theta : L →* ℂˣ) (Y : H →* ℂˣ),
          theta ⟨z, (show Subgroup.center N ≤ L from le_sup_left) z.property⟩ = -1 ∧
          theta ⟨xN, Subgroup.mem_sup_right (Subgroup.mem_zpowers xN)⟩ = zeta ∧
          (∀ l a, Y (e (l, a)) = theta l) ∧ Y (e (1, gamma)) = 1 ∧
          characterField (fun l => (theta l : ℂ)) = cyclotomicField n ∧
          characterField (fun h => (Y h : ℂ)) = cyclotomicField n ∧
          ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
            FixesFieldInCyclotomicClosure (cyclotomicField n) sigma →
              LinearCharacterGalois.coefficient sigma Y = Y := by
  classical
  let K := U.comap (QuotientGroup.mk' (Subgroup.center N))
  let C := (Subgroup.center N).subgroupOf K
  let D := commutator K
  let xN : N := (x : K)
  let L := Subgroup.center N ⊔ Subgroup.zpowers xN
  let H := L.map (SemidirectProduct.inl : N →* N ⋊[phi] A) ⊔
    (SemidirectProduct.inr : A →* N ⋊[phi] A).range
  obtain ⟨hZ, _, ⟨eD, heD⟩, _, hDfix⟩ := fixed_cover U hM (phi gamma) hgamma
  have hCD : Disjoint C D := by
    apply disjoint_iff.mpr
    apply bot_unique
    intro k hk
    let c : C := ⟨k, hk.1⟩
    let d : D := ⟨k, hk.2⟩
    have he : eD (c, 1) = eD (1, d) := by
      rw [heD, heD]
      simp only [OneMemClass.coe_one, mul_one, one_mul]
      rfl
    have hc : c = 1 := congrArg Prod.fst (eD.injective he)
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hc)
  have hd : Disjoint (Subgroup.center N) (Subgroup.zpowers xN) := by
    apply disjoint_iff.mpr
    apply bot_unique
    intro y hy
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hy.2
    let k : K := (x : K) ^ j
    have hkC : k ∈ C := by
      change xN ^ j ∈ Subgroup.center N
      rw [hj]; exact hy.1
    have hkD : k ∈ D := D.zpow_mem x.property j
    have hk1 : k = 1 := Subgroup.mem_bot.mp (hCD.eq_bot.le ⟨hkC, hkD⟩)
    exact Subgroup.mem_bot.mpr (hj.symm.trans (congrArg Subtype.val hk1))
  have hxfix : phi gamma xN = xN := hDfix x
  have hfix : ∀ a : A, ∀ l : L, phi a (l : N) = l := by
    intro a l
    have ha : phi a ∈ Subgroup.zpowers (phi gamma) := by
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hgen a)
      refine Subgroup.mem_zpowers_iff.mpr ⟨j, ?_⟩
      rw [← map_zpow, hj]
    have hLfix : L ≤ (phi gamma).toMonoidHom.eqLocus (MonoidHom.id N) :=
      sup_le (fun c hc => centre_two_fixed z hz hzorder (phi gamma) ⟨c, hc⟩)
        (Subgroup.zpowers_le.mpr hxfix)
    exact smul_eq_self_of_mem_zpowers ha (hLfix l.property)
  let epsilon : Subgroup.center N →* ℂˣ :=
    CyclicCarrierValueField.cyclicLine z hz (-1) (IsPrimitiveRoot.neg_one 0 (by decide)) hzorder
  have hepsilon : epsilon z = -1 :=
    CyclicCarrierValueField.cyclicLine_generator z hz (-1)
      (IsPrimitiveRoot.neg_one 0 (by decide)) hzorder
  have hsign : ∀ c, (epsilon c : ℂ) = 1 ∨ (epsilon c : ℂ) = -1 := by
    intro c
    rcases two_cases z c hzorder (hz c) with rfl | rfl
    · exact Or.inl (by rw [map_one, Units.val_one])
    · exact Or.inr (congrArg (fun u : ℂˣ => (u : ℂ)) hepsilon)
  obtain ⟨theta, hthetaZ, hthetax, hthetafield⟩ :=
    lower_line (Subgroup.center N) xN le_rfl hd epsilon hsign hn horder zeta hzeta
  obtain ⟨e0, he0, Y0, hY0, hY0field⟩ := upper_line phi L hfix theta
  let eRange := MulEquiv.subgroupCongr (upper_range phi L hfix)
  let e : L × A ≃* H := e0.trans eRange
  let Y : H →* ℂˣ := Y0.comp eRange.symm.toMonoidHom
  have he (v : L × A) : (e v : N ⋊[phi] A) = ⟨v.1, v.2⟩ := he0 v
  have hY (l : L) (a : A) : Y (e (l, a)) = theta l := by
    change Y0 (eRange.symm (eRange (e0 (l, a)))) = theta l
    rw [MulEquiv.symm_apply_apply]
    exact hY0 l a
  have hYfield : characterField (fun h => (Y h : ℂ)) = cyclotomicField n :=
    (characterField_comp_eq_of_surjective (fun h => (Y0 h : ℂ))
      eRange.symm eRange.symm.surjective).trans (hY0field.trans hthetafield)
  letI : Finite (Subgroup.zpowers z) := Finite.of_equiv (Fin (orderOf z))
    (finEquivZPowers (orderOf_pos_iff.mp (by rw [hzorder]; decide)))
  letI : Finite (Subgroup.center N) := Finite.of_surjective
    (Subgroup.zpowers z).subtype (fun c => ⟨⟨c, hz c⟩, rfl⟩)
  letI : Finite (Subgroup.zpowers xN) := Finite.of_equiv (Fin (orderOf xN))
    (finEquivZPowers (orderOf_pos_iff.mp (horder.symm ▸ hn)))
  let eL := productEquiv (Subgroup.center N) (Subgroup.zpowers xN)
    (fun c y => (Subgroup.mem_center_iff.mp c.property (y : N)).symm) hd
  letI : Finite L := Finite.of_equiv (Subgroup.center N × Subgroup.zpowers xN) eL.toEquiv
  letI : Finite (Subgroup.zpowers gamma) := Finite.of_equiv (Fin (orderOf gamma))
    (finEquivZPowers (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hgamma2⟩))
  letI : Finite A := Finite.of_surjective (Subgroup.zpowers gamma).subtype
    (fun a => ⟨⟨a, hgen a⟩, rfl⟩)
  letI : Finite H := Finite.of_equiv (L × A) e.toEquiv
  refine ⟨inferInstance, inferInstance, eL,
    (fun v => productEquiv_apply _ _ _ _ v), e, he, theta, Y,
    (hthetaZ z).trans hepsilon, hthetax, hY, ?_, hthetafield, hYfield, ?_⟩
  · rw [hY, map_one]
  · intro sigma hsigma
    apply MonoidHom.ext
    intro h
    apply Units.ext
    rw [LinearCharacterGalois.coefficient_coe]
    have hf := hsigma (LinearCharacterGalois.closure Y h) (by
      rw [LinearCharacterGalois.closure_coe]
      exact hYfield.le (mem_characterField _ h))
    rw [hf, LinearCharacterGalois.closure_coe]

end Feit.FixedCoverCarrierOriginalR36
