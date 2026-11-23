import Feit.E8PointProductAttachmentR38

/-! The stronger auxiliary subgroup conclusion uses the actual quotient period
and the SAME lower-product coordinates. Orders alone are not sufficient. -/
noncomputable section
namespace Feit.E8SubgroupDirectProductR54

variable {A G H : Type*} [Group A] [Finite A] [Group G] [Group H]

/-- A power of the lift in the right factor has quotient exponent divisible
by the actual period; the original lower-product coordinates then separate it. -/
theorem lift_right_disjoint
    (N L : Subgroup A) [N.Normal] (h : A) (f : ℕ)
    (hLN : L ≤ N) (e : G × H ≃* L) (g : G) (y : H)
    (hperiod : CyclicNormCarrier.period N h = f)
    (hpower : h ^ f = (e (g, 1) : A)) :
    Disjoint (Subgroup.zpowers h) (Subgroup.zpowers (e (1, y) : A)) := by
  have epow (u : G) (v : H) (j : ℤ) :
      (e (u ^ j, v ^ j) : A) = (e (u, v) : A) ^ j := by
    simpa using congrArg (fun l : L => (l : A)) (map_zpow e (u, v) j)
  apply Subgroup.disjoint_def.mpr
  intro x hx hy
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp hx
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hxN : x ∈ N := by
    rw [← hj]
    exact N.zpow_mem (hLN (e (1, y)).property) j
  have hq : QuotientGroup.mk' N h ^ i = 1 := by
    rw [← map_zpow, hi]
    exact (QuotientGroup.eq_one_iff _).mpr hxN
  have hd : (f : ℤ) ∣ i := by
    rw [← hperiod]
    exact orderOf_dvd_iff_zpow_eq_one.mpr hq
  obtain ⟨k, hk⟩ := hd
  have hleft : (e (g ^ k, 1) : A) = x := by
    calc
      (e (g ^ k, 1) : A) = (e (g, 1) : A) ^ k := by
        simpa only [one_zpow] using epow g 1 k
      _ = (h ^ f) ^ k := by rw [hpower]
      _ = h ^ i := by rw [hk, zpow_mul, zpow_natCast]
      _ = x := hi
  have hright : (e (1, y ^ j) : A) = x := by
    calc
      (e (1, y ^ j) : A) = (e (1, y) : A) ^ j := by
        simpa only [one_zpow] using epow 1 y j
      _ = x := hj
  have he : e (g ^ k, 1) = e (1, y ^ j) :=
    Subtype.ext (hleft.trans hright.symm)
  have hyone : y ^ j = 1 := (congrArg Prod.snd (e.injective he)).symm
  rw [hyone] at hright
  have heone : (e (1, 1) : A) = 1 :=
    congrArg (fun l : L => (l : A)) (map_one e)
  exact hright.symm.trans heone

/-- The actual generated carrier is an internal direct product of the lift
and the original right factor. Its normal intersection has the stated two
factors too; all maps retain the literal multiplication on original points. -/
theorem exists_original_direct_product
    (N L : Subgroup A) [N.Normal] (h : A) (f : ℕ)
    (hLN : L ≤ N) (hc : h ∈ Subgroup.centralizer (L : Set A))
    (e : G × H ≃* L) (g : G) (y : H)
    (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (hy : ∀ x, x ∈ Subgroup.zpowers y)
    (hperiod : CyclicNormCarrier.period N h = f)
    (hpower : h ^ f = (e (g, 1) : A)) :
    Disjoint (Subgroup.zpowers h) (Subgroup.zpowers (e (1, y) : A)) ∧
      ∃ d : Subgroup.zpowers h × Subgroup.zpowers (e (1, y) : A) ≃*
          CyclicNormCarrier.carrier L h,
        (∀ u v, (d (u, v) : A) = (u : A) * (v : A)) ∧
        CyclicNormCarrier.carrier L h ⊓ N =
          Subgroup.zpowers (h ^ f) ⊔ Subgroup.zpowers (e (1, y) : A) ∧
        Disjoint (Subgroup.zpowers (h ^ f)) (Subgroup.zpowers (e (1, y) : A)) := by
  let P := Subgroup.zpowers h
  let Q := Subgroup.zpowers (e (1, y) : A)
  let U := CyclicNormCarrier.carrier L h
  have hd : Disjoint P Q := lift_right_disjoint N L h f hLN e g y hperiod hpower
  have hcy : Commute h (e (1, y) : A) :=
    (Subgroup.mem_centralizer_iff.mp hc _ (e (1, y)).property).symm
  have hcomm (u : P) (v : Q) : Commute (u : A) (v : A) := by
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp u.property
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp v.property
    rw [← hi, ← hj]
    exact hcy.zpow_zpow i j
  let m : P × Q →* A :=
    { toFun := fun x => (x.1 : A) * (x.2 : A)
      map_one' := by change (1 : A) * 1 = 1; exact one_mul 1
      map_mul' := by
        intro x z
        change ((x.1 : A) * (z.1 : A)) * ((x.2 : A) * (z.2 : A)) =
          ((x.1 : A) * (x.2 : A)) * ((z.1 : A) * (z.2 : A))
        exact (hcomm z.1 x.2).mul_mul_mul_comm _ _ }
  have hmi : Function.Injective m := Subgroup.mul_injective_of_disjoint hd
  have hmr : m.range = P ⊔ Q := by
    apply le_antisymm
    · rintro x ⟨⟨u, v⟩, rfl⟩
      exact (P ⊔ Q).mul_mem ((show P ≤ P ⊔ Q from le_sup_left) u.property)
        ((show Q ≤ P ⊔ Q from le_sup_right) v.property)
    · apply sup_le
      · intro x hx
        refine ⟨(⟨x, hx⟩, 1), ?_⟩
        change x * 1 = x
        exact mul_one x
      · intro x hx
        refine ⟨(1, ⟨x, hx⟩), ?_⟩
        change 1 * x = x
        exact one_mul x
  have hU : U = P ⊔ Q :=
    E8PointProductAttachmentR38.original_carrier_presentation L h f e g y hg hy hpower
  let d : P × Q ≃* U :=
    (MonoidHom.ofInjective hmi).trans (MulEquiv.subgroupCongr (hmr.trans hU.symm))
  have hL : L = Subgroup.zpowers (h ^ f) ⊔ Q := by
    have hpres := E8PointProductAttachmentR38.original_carrier_presentation
      L (e (g, 1) : A) 1 e g y hg hy (pow_one _)
    change L ⊔ Subgroup.zpowers (e (g, 1) : A) =
      Subgroup.zpowers (e (g, 1) : A) ⊔ Q at hpres
    rw [sup_eq_left.mpr (Subgroup.zpowers_le.mpr (e (g, 1)).property)] at hpres
    simpa only [hpower] using hpres
  have hp : h ^ CyclicNormCarrier.period N h ∈ L := by
    rw [hperiod, hpower]
    exact (e (g, 1)).property
  have hsmall : Subgroup.zpowers (h ^ f) ≤ P :=
    Subgroup.zpowers_le.mpr (P.pow_mem (Subgroup.mem_zpowers h) f)
  exact ⟨hd, d, fun _ _ => rfl,
    (CyclicNormCarrier.intersection N L h hLN hc hp).trans hL,
    hd.mono_left hsmall⟩

end Feit.E8SubgroupDirectProductR54
