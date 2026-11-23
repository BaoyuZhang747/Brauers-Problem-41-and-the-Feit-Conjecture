import Feit.PerfectCentralExtension

/-!
The original fixed-cover lemma, with the inverse image and its derived subgroup
formed inside the original group. The only multiplier input concerns perfect
central extensions of the actual quotient subgroup; no complement or fixed
subgroup is assumed. Finite centre of order two and the order of the outer
automorphism are not needed for this stronger group-theoretic conclusion.
-/

noncomputable section
namespace Feit.FixedCoverDerivedR36
open scoped commutatorElement
universe u

/-- Precise standard consequence of a perfect group's trivial Schur multiplier. -/
def TrivialMultiplierInput (U : Type u) [Group U] : Prop :=
  ∀ (E : Type u) [Group E] [Group.IsPerfect E] (p : E →* U),
    Function.Surjective p → p.ker ≤ Subgroup.center E → Function.Injective p

variable {K U : Type u} [Group K] [Group U]

/-- A perfect supplement to a central kernel is necessarily the derived group. -/
theorem perfect_supplement_eq_derived (C : Subgroup K) [C.Normal]
    (hC : C ≤ Subgroup.center K) (V : Subgroup K) [Group.IsPerfect V]
    (hV : V ⊔ C = ⊤) : V = commutator K := by
  apply le_antisymm
  · rw [← Subgroup.commutator_eq_self (H := V), commutator_def]
    exact Subgroup.commutator_mono le_top le_top
  · rw [commutator_def]
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    have hx : x ∈ V ⊔ C := by rw [hV]; exact Subgroup.mem_top x
    have hy : y ∈ V ⊔ C := by rw [hV]; exact Subgroup.mem_top y
    obtain ⟨v, hv, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
    obtain ⟨w, hw, d, hd, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hy
    rw [Feit.commutator_mul_central_factors v w c d (hC hc) (hC hd)]
    exact Subgroup.commutator_le_self V
      (Subgroup.commutator_mem_commutator hv hw)

/-- The literal central-kernel/derived-group product, its uniqueness and fixedness. -/
theorem central_projection [Group.IsPerfect U] (p : K →* U)
    (hp : Function.Surjective p) (hc : p.ker ≤ Subgroup.center K)
    (hM : TrivialMultiplierInput U) :
    Group.IsPerfect (commutator K) ∧
    (∃ e : p.ker × commutator K ≃* K,
      ∀ x, e x = (x.1 : K) * (x.2 : K)) ∧
    (∀ V : Subgroup K, Group.IsPerfect V → V ⊔ p.ker = ⊤ →
      V = commutator K) ∧
    (∀ a : K →* K, (∀ k, p (a k) = p k) →
      ∀ d : commutator K, a (d : K) = (d : K)) := by
  let eqv := QuotientGroup.quotientKerEquivOfSurjective p hp
  letI : Group.IsPerfect (K ⧸ p.ker) :=
    Group.IsPerfect.ofSurjective (f := eqv.symm.toMonoidHom) eqv.symm.surjective
  letI : Group.IsPerfect (commutator K) :=
    Feit.commutator_isPerfect_of_central_perfect_quotient p.ker hc
  let pD : commutator K →* U := p.comp (commutator K).subtype
  have hmap : (commutator K).map p = ⊤ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top_of_surjective _ hp]
    exact Group.IsPerfect.commutator_eq_top
  have hpD : Function.Surjective pD := by
    intro u
    have hu : u ∈ (commutator K).map p := by rw [hmap]; exact Subgroup.mem_top u
    obtain ⟨d, hd, hdu⟩ := hu
    exact ⟨⟨d, hd⟩, hdu⟩
  have hcD : pD.ker ≤ Subgroup.center (commutator K) := by
    intro d hd
    apply Subgroup.mem_center_iff.mpr
    intro e
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp (hc hd) (e : K)
  have hi : Function.Injective pD := hM (commutator K) pD hpD hcD
  let multiply : p.ker × commutator K →* K :=
    { toFun := fun x => (x.1 : K) * (x.2 : K)
      map_one' := by simp
      map_mul' := by
        intro x y
        change (x.1 : K) * (y.1 : K) * ((x.2 : K) * (y.2 : K)) =
          ((x.1 : K) * (x.2 : K)) * ((y.1 : K) * (y.2 : K))
        have hcomm : (y.1 : K) * (x.2 : K) = (x.2 : K) * (y.1 : K) :=
          (Subgroup.mem_center_iff.mp (hc y.1.property) (x.2 : K)).symm
        calc
          _ = (x.1 : K) * ((y.1 : K) * (x.2 : K)) * (y.2 : K) := by
            simp only [mul_assoc]
          _ = (x.1 : K) * ((x.2 : K) * (y.1 : K)) * (y.2 : K) := by rw [hcomm]
          _ = _ := by simp only [mul_assoc] }
  have hmul : Function.Bijective multiply := by
    constructor
    · rintro ⟨c, d⟩ ⟨c', d'⟩ h
      change (c : K) * (d : K) = (c' : K) * (d' : K) at h
      have hd : d = d' := hi (by
        have he := congrArg p h
        change p (d : K) = p (d' : K)
        simpa only [map_mul, show p (c : K) = 1 from c.property,
          show p (c' : K) = 1 from c'.property, one_mul] using he)
      subst d'
      exact Prod.ext (Subtype.ext (mul_right_cancel h)) rfl
    · intro k
      obtain ⟨d, hd, c, hc', hdc⟩ :=
        Feit.exists_commutator_mul_of_perfect_quotient p.ker k
      refine ⟨(⟨c, hc'⟩, ⟨d, hd⟩), ?_⟩
      change c * d = k
      exact (Subgroup.mem_center_iff.mp (hc hc') d).symm.trans hdc
  refine ⟨inferInstance, ⟨MulEquiv.ofBijective multiply hmul, fun _ => rfl⟩, ?_, ?_⟩
  · intro V hperfect hsupplement
    letI := hperfect
    exact perfect_supplement_eq_derived p.ker hc V hsupplement
  · intro a ha d
    have hstable : (commutator K).map a ≤ commutator K := by
      rw [commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    let aD : commutator K →* commutator K :=
      (a.comp (commutator K).subtype).codRestrict (commutator K)
        (fun x => hstable ⟨x, x.property, rfl⟩)
    have hfixed : aD d = d := hi (ha (d : K))
    exact congrArg Subtype.val hfixed

variable {N : Type u} [Group N]

/-- The original quotient map restricted to its full inverse image of U. -/
def preimageProjection (U : Subgroup (N ⧸ Subgroup.center N)) :
    U.comap (QuotientGroup.mk' (Subgroup.center N)) →* U :=
  ((QuotientGroup.mk' (Subgroup.center N)).comp
    (U.comap (QuotientGroup.mk' (Subgroup.center N))).subtype).codRestrict U
      (fun x => x.property)

/-- The exact inverse-image/derived-subgroup conclusion of exc:fixed-cover-lemma. -/
theorem fixed_cover (U : Subgroup (N ⧸ Subgroup.center N)) [Group.IsPerfect U]
    (hM : TrivialMultiplierInput U) (gamma : MulAut N)
    (hgamma : ∀ x : N, QuotientGroup.mk' (Subgroup.center N) x ∈ U →
      QuotientGroup.mk' (Subgroup.center N) (gamma x) =
        QuotientGroup.mk' (Subgroup.center N) x) :
    let K := U.comap (QuotientGroup.mk' (Subgroup.center N))
    let C := (Subgroup.center N).subgroupOf K
    Subgroup.center N ≤ K ∧ Group.IsPerfect (commutator K) ∧
    (∃ e : C × commutator K ≃* K,
      ∀ x, e x = (x.1 : K) * (x.2 : K)) ∧
    (∀ V : Subgroup K, Group.IsPerfect V → V ⊔ C = ⊤ →
      V = commutator K) ∧
    (∀ d : commutator K, gamma ((d : K) : N) = ((d : K) : N)) := by
  let K := U.comap (QuotientGroup.mk' (Subgroup.center N))
  let C := (Subgroup.center N).subgroupOf K
  let p : K →* U := preimageProjection U
  have hZ : Subgroup.center N ≤ K := by
    intro z hz
    change QuotientGroup.mk' (Subgroup.center N) z ∈ U
    have hz0 : QuotientGroup.mk' (Subgroup.center N) z = 1 :=
      (QuotientGroup.eq_one_iff z).mpr hz
    rw [hz0]
    exact U.one_mem
  have hp : Function.Surjective p := by
    intro u
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (Subgroup.center N) (u : N ⧸ Subgroup.center N)
    refine ⟨⟨x, ?_⟩, ?_⟩
    · change QuotientGroup.mk' (Subgroup.center N) x ∈ U
      rw [hx]
      exact u.property
    · apply Subtype.ext
      exact hx
  have hker : p.ker = C := by
    ext x
    constructor
    · intro hx
      have hx0 := congrArg Subtype.val (show p x = 1 from hx)
      exact (QuotientGroup.eq_one_iff (x : N)).mp hx0
    · intro hx
      change p x = 1
      apply Subtype.ext
      exact (QuotientGroup.eq_one_iff (x : N)).mpr hx
  have hc : p.ker ≤ Subgroup.center K := by
    intro c hc
    have hcC : c ∈ C := by rw [← hker]; exact hc
    have hcN : (c : N) ∈ Subgroup.center N := hcC
    apply Subgroup.mem_center_iff.mpr
    intro k
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp hcN (k : N)
  obtain ⟨hperfect, he, hunique, hfixed⟩ := central_projection p hp hc hM
  let a : K →* K := (gamma.toMonoidHom.comp K.subtype).codRestrict K (by
    intro x
    change QuotientGroup.mk' (Subgroup.center N) (gamma (x : N)) ∈ U
    rw [hgamma (x : N) x.property]
    exact x.property)
  have ha : ∀ x : K, p (a x) = p x := by
    intro x
    apply Subtype.ext
    exact hgamma (x : N) x.property
  refine ⟨hZ, hperfect, ?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := he
    refine ⟨(MulEquiv.prodCongr (MulEquiv.subgroupCongr hker).symm
      (MulEquiv.refl (commutator K))).trans e, ?_⟩
    intro x
    exact he _
  · simpa only [hker] using hunique
  · intro d
    exact congrArg Subtype.val (hfixed a ha d)

end Feit.FixedCoverDerivedR36
