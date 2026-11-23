import Feit.CyclicNormCarrierGalois

/-! The actual split-D carrier with its graph factor. The field factor alone
is cyclic; the graph group may be S3. No extension of the chosen line is an input. -/
noncomputable section
namespace Feit.SplitDCyclicCarrierGraphJoinR37
open CyclicNormCarrier

theorem actual_carrier_product
    {A F Gamma : Type*} [Group A] [Finite A] [Group F] [Group Gamma]
    (N L : Subgroup A) [N.Normal] (hLN : L ≤ N) (h : A)
    (hc : h ∈ Subgroup.centralizer (L : Set A))
    (hp : h ^ period N h ∈ L)
    (e : A ⧸ N ≃* F × Gamma) (t : F) (ht : Subgroup.zpowers t = ⊤)
    (heh : e (QuotientGroup.mk' N h) = (t, 1))
    (j : Gamma →* A) (hej : ∀ g, e (QuotientGroup.mk' N (j g)) = (1, g))
    (hjL : ∀ g, j g ∈ Subgroup.centralizer (L : Set A))
    (hjh : ∀ g, Commute h (j g)) :
    ∃ d : carrier L h × Gamma ≃* (carrier L h ⊔ j.range : Subgroup A),
      (∀ x g, (d (x, g) : A) = (x : A) * j g) ∧
      (carrier L h ⊔ j.range : Subgroup A) ⊓ N = L ∧
      N ⊔ (carrier L h ⊔ j.range : Subgroup A) = ⊤ := by
  classical
  let q := QuotientGroup.mk' N
  let K := carrier L h
  let H : Subgroup A := K ⊔ j.range
  let pi : A →* Gamma := (MonoidHom.snd F Gamma).comp (e.toMonoidHom.comp q)
  have hpiN : ∀ a ∈ N, pi a = 1 := by
    intro a ha
    have hqa : q a = 1 := (QuotientGroup.eq_one_iff a).mpr ha
    change (e (q a)).2 = 1
    rw [hqa, map_one]
    rfl
  have hpiK : K ≤ pi.ker := by
    change L ⊔ Subgroup.zpowers h ≤ pi.ker
    apply sup_le
    · intro a ha
      exact hpiN a (hLN ha)
    · apply Subgroup.zpowers_le.mpr
      exact congrArg Prod.snd heh
  have hpij : ∀ g, pi (j g) = g := fun g => congrArg Prod.snd (hej g)
  have hji : Function.Injective j := by
    intro g k hgk
    simpa only [hpij] using congrArg pi hgk
  have hdj : Disjoint K j.range := by
    apply Subgroup.disjoint_def.mpr
    intro a ha haj
    obtain ⟨g, rfl⟩ := haj
    have hg : g = 1 := (hpij g).symm.trans (hpiK ha)
    rw [hg, map_one]
  have hcomm : ∀ x : K, ∀ g : Gamma, Commute (x : A) (j g) := by
    intro x g
    have hKC : K ≤ Subgroup.centralizer ({j g} : Set A) := by
      apply sup_le
      · intro a ha
        exact Subgroup.mem_centralizer_singleton_iff.mpr (hjL g a ha)
      · exact Subgroup.zpowers_le.mpr
          (Subgroup.mem_centralizer_singleton_iff.mpr (hjh g).eq)
    exact Subgroup.mem_centralizer_singleton_iff.mp (hKC x.property)
  let kappa : K × Gamma →* A :=
    { toFun := fun x => (x.1 : A) * j x.2
      map_one' := by
        change (1 : A) * j 1 = 1
        rw [map_one, one_mul]
      map_mul' := by
        intro x y
        change ((x.1 : A) * (y.1 : A)) * j (x.2 * y.2) =
          ((x.1 : A) * j x.2) * ((y.1 : A) * j y.2)
        rw [map_mul]
        exact (hcomm y.1 x.2).mul_mul_mul_comm _ _ }
  have hki : Function.Injective kappa := by
    intro x y hxy
    have he : (x.1, (⟨j x.2, ⟨x.2, rfl⟩⟩ : j.range)) =
        (y.1, (⟨j y.2, ⟨y.2, rfl⟩⟩ : j.range)) :=
      Subgroup.mul_injective_of_disjoint hdj hxy
    exact Prod.ext (congrArg (fun p : K × j.range => p.1) he)
      (hji (congrArg (fun p : K × j.range => (p.2 : A)) he))
  have hkr : kappa.range = H := by
    apply le_antisymm
    · rintro a ⟨⟨x, g⟩, rfl⟩
      exact H.mul_mem ((show K ≤ H from le_sup_left) x.property)
        ((show j.range ≤ H from le_sup_right) ⟨g, rfl⟩)
    · apply sup_le
      · intro a ha
        refine ⟨(⟨a, ha⟩, 1), ?_⟩
        change a * j 1 = a
        rw [map_one, mul_one]
      · rintro a ⟨g, rfl⟩
        refine ⟨(1, g), ?_⟩
        change (1 : A) * j g = j g
        rw [one_mul]
  let d : K × Gamma ≃* H :=
    (MonoidHom.ofInjective hki).trans (MulEquiv.subgroupCongr hkr)
  have hd : ∀ x g, (d (x, g) : A) = (x : A) * j g := by
    intro x g
    rfl
  have hHN : H ⊓ N = L := by
    apply le_antisymm
    · intro a ha
      obtain ⟨⟨x, g⟩, hxg⟩ := d.surjective ⟨a, ha.1⟩
      have hv : (x : A) * j g = a :=
        (hd x g).symm.trans (congrArg Subtype.val hxg)
      have hg : g = 1 := by
        have he := congrArg pi hv
        have hpx : pi (x : A) = 1 := hpiK x.property
        simpa only [map_mul, hpx, one_mul, hpij, hpiN a ha.2] using he
      have hxa : (x : A) = a := by simpa only [hg, map_one, mul_one] using hv
      exact (intersection N L h hLN hc hp).le ⟨hxa ▸ x.property, ha.2⟩
    · exact le_inf ((le_carrier L h).trans le_sup_left) hLN
  have hcover : N ⊔ H = ⊤ := by
    apply top_unique
    intro a _
    have hz : (e (q a)).1 ∈ Subgroup.zpowers t := by rw [ht]; trivial
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hz
    let b : A := h ^ z * j (e (q a)).2
    have hbH : b ∈ H :=
      H.mul_mem ((show K ≤ H from le_sup_left)
        ((carrier L h).zpow_mem (generator_mem L h) z))
        ((show j.range ≤ H from le_sup_right) ⟨(e (q a)).2, rfl⟩)
    have hqb : q b = q a := by
      apply e.injective
      change e (q (h ^ z * j (e (q a)).2)) = e (q a)
      rw [map_mul, map_zpow, map_mul, map_zpow, heh, hej]
      apply Prod.ext
      · change t ^ z * 1 = (e (q a)).1
        simpa only [mul_one] using hz
      · change (1 : Gamma) ^ z * (e (q a)).2 = (e (q a)).2
        rw [one_zpow, one_mul]
    have hab : a * b⁻¹ ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (a * b⁻¹) = 1
      rw [map_mul, map_inv, hqb, mul_inv_cancel]
    have he : (a * b⁻¹) * b = a := by rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [← he]
    exact (N ⊔ H).mul_mem ((show N ≤ N ⊔ H from le_sup_left) hab)
      ((show H ≤ N ⊔ H from le_sup_right) hbH)
  exact ⟨d, hd, hHN, hcover⟩

theorem exists_same_line_and_return
    {A Gamma : Type*} [Group A] [Finite A] [Group Gamma]
    (K H : Subgroup A) (j : Gamma →* A)
    (d : K × Gamma ≃* H)
    (hd : ∀ x g, (d (x, g) : A) = (x : A) * j g)
    (Y0 : K →* ℂˣ) :
    ∃ Y : H →* ℂˣ,
      (∀ x g, Y (d (x, g)) = Y0 x) ∧
      (∀ g, Y (d (1, g)) = 1) ∧
      ∀ (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ell : A →* ℂˣ),
        LinearCharacterGalois.coefficient sigma Y0 = (ell.comp K.subtype) * Y0 →
        (∀ g, ell (j g) = 1) →
        LinearCharacterGalois.coefficient sigma Y = (ell.comp H.subtype) * Y := by
  let Y : H →* ℂˣ := Y0.comp ((MonoidHom.fst K Gamma).comp d.symm.toMonoidHom)
  have hY : ∀ x g, Y (d (x, g)) = Y0 x := by
    intro x g
    change Y0 (d.symm (d (x, g))).1 = Y0 x
    rw [d.symm_apply_apply]
  refine ⟨Y, hY, ?_, ?_⟩
  · intro g
    rw [hY, map_one]
  · intro sigma ell hreturn hgraph
    apply MonoidHom.ext
    intro a
    obtain ⟨⟨x, g⟩, rfl⟩ := d.surjective a
    have hcl :
        (LinearCharacterGalois.closure Y (d (x, g)) : cyclotomicClosure) =
          (LinearCharacterGalois.closure Y0 x : cyclotomicClosure) := by
      apply Subtype.ext
      simp only [LinearCharacterGalois.closure_coe, hY]
    have hr := DFunLike.congr_fun hreturn x
    have hcoef : LinearCharacterGalois.coefficient sigma Y (d (x, g)) =
        LinearCharacterGalois.coefficient sigma Y0 x := by
      apply Units.ext
      rw [LinearCharacterGalois.coefficient_coe, LinearCharacterGalois.coefficient_coe, hcl]
    rw [hcoef, hr]
    change ell (x : A) * Y0 x = ell (d (x, g) : A) * Y (d (x, g))
    rw [hd, map_mul, hgraph, mul_one, hY]

end Feit.SplitDCyclicCarrierGraphJoinR37
