import Feit.TitsFieldFixedPairR37
import Feit.TitsLocalQuotientLineR37

/-! The fixed Gaussian-field branch on the literal involution centralizer.
The class and index are derived from the two published centralizer orders;
the chosen line and common pair remain on that same original subgroup. -/
noncomputable section
namespace Feit.TitsFixedLocalOriginalR37

private theorem involution_centralizer_geometry
    {E : Type*} [Group E] [Finite E] (T : Subgroup E) [T.Normal]
    (hindex : T.index = 2) (hTcard : Nat.card T = 17971200)
    (houter : ∀ g : E, g ∉ T → orderOf g ≠ 2)
    (hclasses : ∀ u : T, orderOf u = 2 →
      Nat.card (Subgroup.centralizer ({u} : Set T)) = 10240 ∨
      Nat.card (Subgroup.centralizer ({u} : Set T)) = 1536)
    (z : E) (hz : orderOf z = 2)
    (hHcard : Nat.card (Subgroup.centralizer ({z} : Set E)) = 20480) :
    z ∈ T ∧
      Nat.card (T.subgroupOf (Subgroup.centralizer ({z} : Set E))) = 10240 ∧
      (T.subgroupOf (Subgroup.centralizer ({z} : Set E))).index = 2 ∧
      T ⊓ Subgroup.centralizer ({z} : Set E) < T := by
  have hzT : z ∈ T := by
    by_contra hn
    exact houter z hn hz
  let H := Subgroup.centralizer ({z} : Set E)
  let L := T.subgroupOf H
  let zT : T := ⟨z, hzT⟩
  let e : L ≃* Subgroup.centralizer ({zT} : Set T) := {
    toFun := fun x => ⟨⟨x.val.val, x.property⟩, by
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      apply Subtype.ext
      exact Subgroup.mem_centralizer_singleton_iff.mp x.val.property⟩
    invFun := fun y => ⟨⟨y.val.val, by
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      exact congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp y.property)⟩,
      y.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }
  have hzTorder : orderOf zT = 2 := (Subgroup.orderOf_mk z hzT).trans hz
  have hcards : Nat.card L = 10240 ∨ Nat.card L = 1536 := by
    rw [Nat.card_congr e.toEquiv]
    exact hclasses zT hzTorder
  have hi : L.index ∣ 2 := by
    rw [← hindex]
    exact T.relIndex_dvd_index_of_normal H
  have hmul : Nat.card L * L.index = 20480 := L.card_mul_index.trans hHcard
  have hboth : Nat.card L = 10240 ∧ L.index = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hi with h1 | h2
    · rcases hcards with hc | hc <;> norm_num [h1, hc] at hmul
    · rcases hcards with hc | hc
      · exact ⟨hc, h2⟩
      · norm_num [h2, hc] at hmul
  let eI : (T ⊓ H : Subgroup E) ≃* L := {
    toFun := fun x => ⟨⟨x.val, x.property.2⟩, x.property.1⟩
    invFun := fun y => ⟨y.val.val, ⟨y.property, y.val.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }
  have hIcard : Nat.card (T ⊓ H : Subgroup E) = 10240 :=
    (Nat.card_congr eI.toEquiv).trans hboth.1
  refine ⟨hzT, hboth.1, hboth.2, lt_of_le_of_ne inf_le_left ?_⟩
  intro he
  rw [he, hTcard] at hIcard
  norm_num at hIcard

theorem exists_same_local_pair
    {E N K : Type*} [Group E] [Finite E] [CommGroup N] [Finite N]
    [Group K] [Finite K] [IsCyclic K]
    (T H : Subgroup E) [T.Normal]
    (hindex : T.index = 2) (hTcard : Nat.card T = 17971200)
    (houter : ∀ g : E, g ∉ T → orderOf g ≠ 2)
    (hclasses : ∀ u : T, orderOf u = 2 →
      Nat.card (Subgroup.centralizer ({u} : Set T)) = 10240 ∨
      Nat.card (Subgroup.centralizer ({u} : Set T)) = 1536)
    (z : E) (hz : orderOf z = 2) (hH : H = Subgroup.centralizer ({z} : Set E))
    (hHcard : Nat.card H = 20480)
    (Q : Subgroup H) [Q.Normal] (hQ : Q = NormalPCoreR6.pCore 2 H)
    (hQcard : Nat.card Q = 1024)
    (phi : K →* MulAut N) (hphi : Function.Injective phi)
    (hNcard : Nat.card N = 5) (hKcard : Nat.card K = 4)
    (eQ : H ⧸ Q ≃* SemidirectProduct N K phi)
    (hclassData : Nat.card (T.subgroupOf H) = 10240 →
      ∃ f : T.subgroupOf H →* SemidirectProduct N K phi,
        Function.Surjective f ∧ IsPGroup 2 f.ker ∧ Nat.card f.ker = 512)
    (rho : OrdinaryIrreducibleCharacter T) (X : OrdinaryIrreducibleCharacter E)
    (hX : ∀ t : T, X.character t.val = rho.character t)
    (hC : Subgroup.centralizer (T : Set E) = ⊥)
    (hfield : X.field = IntermediateField.adjoin ℚ {Complex.I}) (hB : BrauerRealisationInput E) :
    ∃ Y : H →* ℂˣ, ∃ P : CyclotomicMatchedPairData T H rho (conjugationImage T),
      P.alpha.field = cyclotomicField 4 ∧ P.lowerDimension = 1 ∧
      characterField (fun h => (Y h : ℂ)) = cyclotomicField 4 ∧
      (∀ g : E, (P.upper.character g : ℂ) = X.character g) ∧
      (∀ h : H, (P.lower.character h : ℂ) = (Y h : ℂ)) := by
  have hfield4 : X.field ≤ cyclotomicField 4 := by
    rw [hfield, ← cyclotomicField_eq_adjoin_primitiveRoot (by decide : 0 < 4) Complex.isPrimitiveRoot_I]
  have hgeo := involution_centralizer_geometry T hindex hTcard houter hclasses z hz
    (hH ▸ hHcard)
  rw [← hH] at hgeo
  obtain ⟨_, hLcard, hLindex, hproper⟩ := hgeo
  obtain ⟨f, hf, hker, hkercard⟩ := hclassData hLcard
  have hQp : IsPGroup 2 Q := by
    rw [hQ]
    exact NormalPCoreR6.pCore_isPGroup 2 H
  obtain ⟨hnot, _, Y, hYfield, hLfield, _⟩ :=
    TitsLocalQuotientLineR37.exists_same_quotient_line (T.subgroupOf H) Q phi eQ
      hphi hNcard hKcard hLindex hQp hQcard f hf hker hkercard
  obtain ⟨q, _, hqL⟩ : ∃ q : H, q ∈ Q ∧ q ∉ T.subgroupOf H := by
    by_contra hn
    apply hnot
    intro q hq
    by_contra hqL
    exact hn ⟨q, hq, hqL⟩
  have hqT : q.val ∉ T := hqL
  have hcover : T ⊔ H = ⊤ := by
    apply top_unique
    intro g _
    by_cases hg : g ∈ T
    · exact (show T ≤ T ⊔ H from le_sup_left) hg
    · have hprod : g * q.val ∈ T :=
        (Subgroup.mul_mem_iff_of_index_two hindex).2
          ⟨fun he => False.elim (hg he), fun he => False.elim (hqT he)⟩
      have hm : g * q.val * q.val⁻¹ ∈ T ⊔ H :=
        (T ⊔ H).mul_mem ((show T ≤ T ⊔ H from le_sup_left) hprod) ((show H ≤ T ⊔ H from le_sup_right) (H.inv_mem q.property))
      simpa only [mul_inv_cancel_right] using hm
  let eI : (T ⊓ H : Subgroup E) ≃* T.subgroupOf H := {
    toFun := fun x => ⟨⟨x.val, x.property.2⟩, x.property.1⟩
    invFun := fun y => ⟨y.val.val, ⟨y.property, y.val.property⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }
  let alpha := OrdinaryIrreducibleCharacter.ofLinearCharacter
    (Y.comp (Subgroup.inclusion (show T ⊓ H ≤ H from inf_le_right)))
  have ha : alpha.field = cyclotomicField 4 := by
    have he := (characterField_comp_eq_of_surjective
      (fun l : T.subgroupOf H => (Y l.val : ℂ)) eI eI.surjective).trans hLfield
    have hchar : alpha.character =
        (fun l : T.subgroupOf H => (Y l.val : ℂ)) ∘ eI := by
      funext x
      exact OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ x
    rw [OrdinaryIrreducibleCharacter.field, hchar]
    exact he
  have hY (m : (T ⊓ H : Subgroup E)) : (Y ⟨m.val, m.property.2⟩ : ℂ) = alpha.character m := by
    exact (OrdinaryIrreducibleCharacter.ofLinearCharacter_character _ _).symm
  obtain ⟨P, hPa, hd, hu, hl⟩ := TitsFieldFixedPairR37.exists_same_pair T H rho X hX
    Y alpha hY hC hcover hproper (hfield4.trans_eq ha.symm) (by rw [hYfield, ha]) hB
  exact ⟨Y, P, by rw [hPa]; exact ha, hd, hYfield, hu, hl⟩

end Feit.TitsFixedLocalOriginalR37
