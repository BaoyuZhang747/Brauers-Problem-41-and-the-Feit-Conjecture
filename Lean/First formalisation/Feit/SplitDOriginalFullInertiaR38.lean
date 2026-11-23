import Feit.SplitDOriginalRootNormR37

/-! The original split-D field word inside its full pinned inertia group.
The product action and its natural group identification are structural data.
The same u/x, exact period f, graph fixedness and power are transported natively. -/
noncomputable section
set_option Elab.async false
namespace Feit.SplitDOriginalFullInertiaR38
open CyclicAutomorphismAmbient TrialityUnipotentNormCarrierR32

theorem same_word_full_inertia
    {S Gamma A : Type*} [Group S] [Finite S] [Group Gamma] [Group A]
    (phi : MulAut S)
    (rho : Subgroup.zpowers phi × Gamma →* MulAut S)
    (hfield : ∀ z : Subgroup.zpowers phi, rho (z, 1) = (z : MulAut S))
    (E : S ⋊[rho] (Subgroup.zpowers phi × Gamma) ≃* A)
    (u x : S) (hu : orderOf u = 4) (hfu : phi u = u) (hx : Commute x u)
    (hgu : ∀ g : Gamma, rho (1, g) u = u)
    (hgx : ∀ g : Gamma, rho (1, g) x = x)
    (f n : ℕ) (hf : orderOf phi = f)
    (hpower : word phi x ^ f = SemidirectProduct.inl (u ^ n)) :
    let q : A →* Subgroup.zpowers phi × Gamma :=
      SemidirectProduct.rightHom.comp E.symm.toMonoidHom
    let N := q.ker
    let uA := E (SemidirectProduct.inl u)
    let L := Subgroup.zpowers uA
    let h := E ⟨x, (generatorAut phi, 1)⟩
    let j : Gamma →* A := E.toMonoidHom.comp
      (SemidirectProduct.inr.comp ((1 : Gamma →* Subgroup.zpowers phi).prod
        (MonoidHom.id Gamma)))
    orderOf uA = 4 ∧ L ≤ N ∧
      h ∈ Subgroup.centralizer (L : Set A) ∧
      CyclicNormCarrier.period N h = f ∧ h ^ f = uA ^ n ∧
      (∀ g, j g ∈ Subgroup.centralizer (L : Set A)) ∧
      (∀ g, Commute h (j g)) ∧
      ∃ e : A ⧸ N ≃* Subgroup.zpowers phi × Gamma,
        e (QuotientGroup.mk' N h) = (generatorAut phi, 1) ∧
        ∀ g, e (QuotientGroup.mk' N (j g)) = (1, g) := by
  dsimp only
  let F : Subgroup.zpowers phi →* Subgroup.zpowers phi × Gamma :=
    (MonoidHom.id _).prod 1
  have hF : Function.Injective F := by
    intro a b hab
    exact congrArg Prod.fst hab
  have hcompat (z : Subgroup.zpowers phi) :
      (MonoidHom.id S).comp ((Subgroup.zpowers phi).subtype z).toMonoidHom =
        (rho (F z)).toMonoidHom.comp (MonoidHom.id S) := by
    apply MonoidHom.ext
    intro s
    change (z : MulAut S) s = rho (z, 1) s
    rw [hfield]
  let lift : Ambient phi →* A := E.toMonoidHom.comp
    (SemidirectProduct.map (MonoidHom.id S) F hcompat)
  let q : A →* Subgroup.zpowers phi × Gamma :=
    SemidirectProduct.rightHom.comp E.symm.toMonoidHom
  let N := q.ker
  let uA := E (SemidirectProduct.inl u)
  let L := Subgroup.zpowers uA
  let h := E ⟨x, (generatorAut phi, 1)⟩
  let j : Gamma →* A := E.toMonoidHom.comp
    (SemidirectProduct.inr.comp ((1 : Gamma →* Subgroup.zpowers phi).prod
      (MonoidHom.id Gamma)))
  have hq : Function.Surjective q :=
    SemidirectProduct.rightHom_surjective.comp E.symm.surjective
  let e : A ⧸ N ≃* Subgroup.zpowers phi × Gamma :=
    QuotientGroup.quotientKerEquivOfSurjective q hq
  have heh : e (QuotientGroup.mk' N h) = F (generatorAut phi) := by
    change q h = F (generatorAut phi)
    simp only [q, h, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
    rfl
  have hej (g : Gamma) : e (QuotientGroup.mk' N (j g)) = (1, g) := by
    change q (j g) = (1, g)
    simp only [q, j, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
    rfl
  have hliftu : lift (SemidirectProduct.inl u) = uA := by
    change E (SemidirectProduct.map (MonoidHom.id S) F hcompat
      (SemidirectProduct.inl u)) = E (SemidirectProduct.inl u)
    exact congrArg E
      (SemidirectProduct.map_inl (MonoidHom.id S) F hcompat u)
  have hlifth : lift (word phi x) = h := rfl
  have hcomm : Commute uA h := by
    have hc : Commute (SemidirectProduct.inl u : Ambient phi) (word phi x) :=
      word_centralizes phi u x hfu hx _ (Subgroup.mem_zpowers _)
    simpa only [hliftu, hlifth] using hc.map lift
  have hLN : L ≤ N := by
    apply Subgroup.zpowers_le.mpr
    change q uA = 1
    simp only [q, uA, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply, SemidirectProduct.rightHom_inl]
  have hc : h ∈ Subgroup.centralizer (L : Set A) := by
    intro a ha
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    exact (hcomm.zpow_left k).eq
  have hperiod : CyclicNormCarrier.period N h = f := by
    change orderOf (QuotientGroup.mk' N h) = f
    calc
      orderOf (QuotientGroup.mk' N h) = orderOf (e (QuotientGroup.mk' N h)) :=
        (orderOf_injective e.toMonoidHom e.injective _).symm
      _ = orderOf (F (generatorAut phi)) := congrArg orderOf heh
      _ = orderOf (generatorAut phi) := orderOf_injective F hF _
      _ = orderOf phi :=
        (orderOf_injective (Subgroup.zpowers phi).subtype Subtype.val_injective
          (generatorAut phi)).symm
      _ = f := hf
  have hp : h ^ f = uA ^ n := by
    have hh := congrArg lift hpower
    simpa only [map_pow, hlifth, hliftu] using hh
  have hjL (g : Gamma) : j g ∈ Subgroup.centralizer (L : Set A) := by
    have hg : Commute (SemidirectProduct.inl u : S ⋊[rho] _) (SemidirectProduct.inr (1, g)) := by
      apply SemidirectProduct.ext
      · change u * rho (1 : Subgroup.zpowers phi × Gamma) 1 = 1 * rho (1, g) u
        rw [map_one, mul_one, one_mul, hgu]
      · simp
    have hgA : Commute uA (j g) := hg.map E.toMonoidHom
    intro a ha
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    exact (hgA.zpow_left k).eq
  have hjh (g : Gamma) : Commute h (j g) := by
    apply (show Commute (⟨x, (generatorAut phi, 1)⟩ : S ⋊[rho] _)
      (SemidirectProduct.inr (1, g)) from ?_).map E.toMonoidHom
    apply SemidirectProduct.ext
    · change x * rho (generatorAut phi, 1) 1 = 1 * rho (1, g) x
      rw [map_one, mul_one, one_mul, hgx]
    · simp
  exact ⟨(orderOf_injective E.toMonoidHom E.injective _).trans
      ((orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective u).trans hu),
    hLN, hc, hperiod, hp, hjL, hjh, e, heh, hej⟩

end Feit.SplitDOriginalFullInertiaR38
