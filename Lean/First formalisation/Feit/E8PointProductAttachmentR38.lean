import Feit.E8DisplayedMatrixTableR37
import Feit.LangCarrierGeometryR11
import Feit.FieldCyclicTwelveLowerR32

/-! The literal E8 point product and the SAME Lang witness.  The two pinned
SL5 images commute.  The displayed y has no nonidentity scalar power, so its
cyclic subgroup is disjoint from the other image.  No cyclicity of the product
or faithfulness of its later character is required. -/
noncomputable section
namespace Feit.E8PointProductAttachmentR38
open scoped MatrixGroups
open E8DisplayedMatrixTableR37

variable {k X : Type*} [Field k] [Group X]

/-- Scalar separation of the SAME displayed y proves disjointness on points. -/
theorem carrier_disjoint (p : ℕ) [CharP k p] (hp : Nat.Prime p)
    (jA jB : SL(5, k) →* X) (hjB : Function.Injective jB)
    (hcomm : ∀ a b, Commute (jA a) (jB b)) :
    Disjoint jA.range (Subgroup.zpowers (jB (carrierElement p))) := by
  classical
  let y0 : SL(5, k) := carrierElement p
  let y : X := jB y0
  have hyo : orderOf y = if p = 2 then 8 else 4 * p :=
    (orderOf_injective jB hjB y0).trans (carrierElement_order p hp)
  have hyfin : IsOfFinOrder y := orderOf_pos_iff.mp (by
    rw [hyo]
    split_ifs
    · decide
    · exact Nat.mul_pos (by decide) hp.pos)
  apply Subgroup.disjoint_def.mpr
  intro x hxA hxY
  obtain ⟨r, hr⟩ := hyfin.mem_powers_iff_mem_zpowers.mpr hxY
  change y ^ r = x at hr
  obtain ⟨a, ha⟩ := hxA
  have hc : y0 ^ r ∈ Subgroup.center (SL(5, k)) := by
    apply Subgroup.mem_center_iff.mpr
    intro b
    apply hjB
    rw [map_mul, map_mul, map_pow]
    change jB b * y ^ r = y ^ r * jB b
    rw [hr, ← ha]
    exact (hcomm a b).eq.symm
  have hs := Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center hc (0 : Fin 5)
  have hs' : ((y0 ^ r : SL(5, k)) : Matrix (Fin 5) (Fin 5) k) =
      ((y0 ^ r : SL(5, k)) 0 0) • 1 := by
    simpa only [Matrix.scalar_apply, Matrix.smul_one_eq_diagonal] using hs.symm
  have hy1 : y0 ^ r = 1 := carrierElement_scalar_power p r _ hs'
  calc
    x = y ^ r := hr.symm
    _ = jB (y0 ^ r) := (map_pow jB y0 r).symm
    _ = 1 := by rw [hy1, map_one]

/-- The actual product, its pointwise Frobenius fixedness, and commutativity
are derived from the displayed generators and the pinned commuting images. -/
theorem exists_original_product (p t : ℕ) [CharP k p] (hp : Nat.Prime p)
    (jA jB : SL(5, k) →* X) (hjB : Function.Injective jB)
    (hcomm : ∀ a b, Commute (jA a) (jB b)) (sigma : X →* X)
    (hz : sigma (jA (tableElement p t)) = jA (tableElement p t))
    (hy : sigma (jB (carrierElement p)) = jB (carrierElement p)) :
    let H := Subgroup.zpowers (jA (tableElement p t))⁻¹
    let K := Subgroup.zpowers (jB (carrierElement p))
    IsMulCommutative (H ⊔ K : Subgroup X) ∧
      (∀ l : (H ⊔ K : Subgroup X), sigma l.val = l.val) ∧
      ∃ e : H × K ≃* (H ⊔ K : Subgroup X),
        ∀ x y, (e (x, y) : X) = (x : X) * (y : X) := by
  classical
  let H := Subgroup.zpowers (jA (tableElement p t))⁻¹
  let K := Subgroup.zpowers (jB (carrierElement p))
  let L : Subgroup X := H ⊔ K
  have hHA : H ≤ jA.range := Subgroup.zpowers_le.mpr
    (jA.range.inv_mem ⟨tableElement p t, rfl⟩)
  have hKB : K ≤ jB.range := Subgroup.zpowers_le.mpr ⟨carrierElement p, rfl⟩
  have hd : Disjoint H K := Subgroup.disjoint_def.mpr (by
    intro x hx hy
    exact Subgroup.disjoint_def.mp (carrier_disjoint p hp jA jB hjB hcomm) (hHA hx) hy)
  have hc (x : H) (y : K) : Commute (x : X) (y : X) := by
    obtain ⟨a, ha⟩ := hHA x.property
    obtain ⟨b, hb⟩ := hKB y.property
    rw [← ha, ← hb]
    exact hcomm a b
  let m : H × K →* X :=
    { toFun := fun x => (x.1 : X) * (x.2 : X)
      map_one' := by change (1 : X) * 1 = 1; exact one_mul 1
      map_mul' := by
        intro x y
        change ((x.1 : X) * (y.1 : X)) * ((x.2 : X) * (y.2 : X)) =
          ((x.1 : X) * (x.2 : X)) * ((y.1 : X) * (y.2 : X))
        exact (hc y.1 x.2).mul_mul_mul_comm _ _ }
  have hmi : Function.Injective m := Subgroup.mul_injective_of_disjoint hd
  have hmr : m.range = L := by
    apply le_antisymm
    · rintro x ⟨⟨u, v⟩, rfl⟩
      exact L.mul_mem ((show H ≤ L from le_sup_left) u.property)
        ((show K ≤ L from le_sup_right) v.property)
    · apply sup_le
      · intro x hx
        refine ⟨(⟨x, hx⟩, 1), ?_⟩
        change x * 1 = x
        exact mul_one x
      · intro x hx
        refine ⟨(1, ⟨x, hx⟩), ?_⟩
        change 1 * x = x
        exact one_mul x
  let e : H × K ≃* L :=
    (MonoidHom.ofInjective hmi).trans (MulEquiv.subgroupCongr hmr)
  have hab : IsMulCommutative L := isMulCommutative_iff.mpr (by
    intro x y
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    rw [← map_mul, ← map_mul]
    exact congrArg e (isMulCommutative_iff.mp inferInstance u v))
  have hfix : L ≤ sigma.eqLocus (MonoidHom.id X) := by
    apply sup_le
    · apply Subgroup.zpowers_le.mpr
      change sigma (jA (tableElement p t))⁻¹ = (jA (tableElement p t))⁻¹
      rw [map_inv, hz]
    · exact Subgroup.zpowers_le.mpr hy
  exact ⟨hab, fun l => hfix l.property, e, fun _ _ => rfl⟩

/-- Composing the actual point product with the existing Lang equivalence
retains the original y, the same lift power, and the same quotient period. -/
theorem same_lang_product (p t : ℕ) (jA jB : SL(5, k) →* X)
    (hcomm : ∀ a b, Commute (jA a) (jB b))
    (sigma : X →* X) (f : ℕ) (hf : 0 < f)
    (L0 : Subgroup X) [IsMulCommutative L0]
    (hL0 : ∀ l : L0, sigma l.val = l.val)
    (e0 : Subgroup.zpowers (jA (tableElement p t))⁻¹ ×
      Subgroup.zpowers (jB (carrierElement p)) ≃* L0)
    (he0 : ∀ x y, (e0 (x, y) : X) = (x : X) * (y : X))
    (a : X) (ha : a ∈ jA.range)
    (hLang : a⁻¹ * sigma^[f] a =
      (e0 (⟨(jA (tableElement p t))⁻¹, Subgroup.mem_zpowers _⟩, 1) : X)⁻¹)
    (horder : orderOf (EndomorphismFixedPeriodR11.automorphism sigma f hf) = f) :
    let n : L0 := e0 (⟨(jA (tableElement p t))⁻¹, Subgroup.mem_zpowers _⟩, 1)
    let e := e0.trans (LangCarrierGeometryR11.lowerEquiv sigma f hf L0 hL0 n a hLang)
    let h := LangCarrierGeometryR11.element sigma f hf L0 hL0 n a hLang
    h ^ f = (e (⟨(jA (tableElement p t))⁻¹, Subgroup.mem_zpowers _⟩, 1) :
      LangCarrierGeometryR11.Ambient sigma f hf) ∧
      (e (1, ⟨jB (carrierElement p), Subgroup.mem_zpowers _⟩)).val.left.val =
        jB (carrierElement p) ∧
      CyclicNormCarrier.period (LangCarrierGeometryR11.normal sigma f hf) h = f := by
  dsimp only
  refine ⟨LangCarrierGeometryR11.element_power sigma f hf L0 hL0 _ a hLang, ?_,
    LangCarrierGeometryR11.element_period sigma f hf L0 hL0 _ a hLang horder⟩
  change a * (e0 (1, ⟨jB (carrierElement p), Subgroup.mem_zpowers _⟩) : X) * a⁻¹ = _
  rw [he0, Subgroup.coe_one, one_mul]
  obtain ⟨b, hb⟩ := ha
  have hc : Commute a (jB (carrierElement p)) := hb ▸ hcomm b (carrierElement p)
  rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]

/-- The SAME nontrivial y and commutative product force the Lang lower
subgroup to be proper under the actual faithful inner-plus-field action. -/
theorem same_lang_lower_proper (p t : ℕ) [CharP k p] (hp : Nat.Prime p)
    (jA jB : SL(5, k) →* X) (hjB : Function.Injective jB)
    (sigma : X →* X) (f : ℕ) (hf : 0 < f)
    [Fintype (EndomorphismFixedPeriodR11.fixed sigma f)]
    (L0 : Subgroup X) [IsMulCommutative L0]
    (e0 : Subgroup.zpowers (jA (tableElement p t))⁻¹ ×
      Subgroup.zpowers (jB (carrierElement p)) ≃* L0)
    (he0 : ∀ x y, (e0 (x, y) : X) = (x : X) * (y : X))
    (hL0 : ∀ l : L0, sigma l.val = l.val) (n : L0) (a : X)
    (hLang : a⁻¹ * sigma^[f] a = (n : X)⁻¹)
    (hfaith : Function.Injective (CyclicLiftSourceTransportR14.action
      (EndomorphismFixedPeriodR11.automorphism sigma f hf))) :
    LangCarrierGeometryR11.lower sigma f hf L0 hL0 n a hLang <
      LangCarrierGeometryR11.normal sigma f hf := by
  have hC := FieldCyclicTwelveLowerR32.centralizer_eq_bot sigma f hf hfaith
  refine lt_iff_le_and_ne.mpr ⟨LangCarrierGeometryR11.lower_le_normal
    sigma f hf L0 hL0 n a hLang, ?_⟩
  intro he
  let e := LangCarrierGeometryR11.lowerEquiv sigma f hf L0 hL0 n a hLang
  let yL : L0 := e0 (1, ⟨jB (carrierElement p), Subgroup.mem_zpowers _⟩)
  have hc : (e yL : LangCarrierGeometryR11.Ambient sigma f hf) ∈
      Subgroup.centralizer (LangCarrierGeometryR11.normal sigma f hf :
        Set (LangCarrierGeometryR11.Ambient sigma f hf)) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro x hx
    have hxl : x ∈ LangCarrierGeometryR11.lower sigma f hf L0 hL0 n a hLang := by
      rw [he]
      exact hx
    let m := e.symm ⟨x, hxl⟩
    have hm : (e m : LangCarrierGeometryR11.Ambient sigma f hf) = x :=
      congrArg Subtype.val (e.apply_symm_apply ⟨x, hxl⟩)
    rw [← hm]
    have hh := congrArg (fun l : L0 =>
      (e l : LangCarrierGeometryR11.Ambient sigma f hf))
      (isMulCommutative_iff.mp inferInstance m yL)
    simpa only [map_mul, Subgroup.coe_mul] using hh
  rw [hC] at hc
  have hyL : yL = 1 := by
    apply e.injective
    apply Subtype.ext
    simpa only [map_one, Subgroup.coe_one] using Subgroup.mem_bot.mp hc
  have hy : jB (carrierElement p) = 1 := by
    have hv := congrArg (fun l : L0 => (l : X)) hyL
    change (e0 (1, ⟨jB (carrierElement p), Subgroup.mem_zpowers _⟩) : X) = 1 at hv
    simpa only [he0, Subgroup.coe_one, one_mul] using hv
  have hy0 : carrierElement (k := k) p = 1 := hjB (hy.trans (map_one jB).symm)
  have ho : (if p = 2 then 8 else 4 * p) = 1 :=
    (carrierElement_order (k := k) p hp).symm.trans (by rw [hy0, orderOf_one])
  split_ifs at ho
  · exact (by decide : (8 : ℕ) ≠ 1) ho
  · exact (by decide : (4 : ℕ) ≠ 1) (Nat.eq_one_of_mul_eq_one_right ho)

/-- The native carrier is the printed subgroup generated by h and the SAME y. -/
theorem original_carrier_presentation {A G H : Type*} [Group A] [Group G] [Group H]
    (L : Subgroup A) (h : A) (f : ℕ) (e : G × H ≃* L) (g : G) (y : H)
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (hy : ∀ x, x ∈ Subgroup.zpowers y)
    (hpower : h ^ f = (e (g, 1) : A)) :
    CyclicNormCarrier.carrier L h =
      Subgroup.zpowers h ⊔ Subgroup.zpowers (e (1, y) : A) := by
  let U : Subgroup A := Subgroup.zpowers h ⊔ Subgroup.zpowers (e (1, y) : A)
  let ep : G × H →* A := L.subtype.comp e.toMonoidHom
  have hG : ep (g, 1) ∈ U := by
    change (e (g, 1) : A) ∈ U
    rw [← hpower]
    exact pow_mem ((show Subgroup.zpowers h ≤ U from le_sup_left)
      (Subgroup.mem_zpowers h)) f
  have hH : ep (1, y) ∈ U :=
    (show Subgroup.zpowers (e (1, y) : A) ≤ U from le_sup_right)
      (Subgroup.mem_zpowers _)
  apply le_antisymm
  · change L ⊔ Subgroup.zpowers h ≤ U
    refine sup_le ?_ (show Subgroup.zpowers h ≤ U from le_sup_left)
    intro x hx
    obtain ⟨⟨u, v⟩, huv⟩ := e.surjective ⟨x, hx⟩
    have hm : (e (u, v) : A) ∈ U := by
      obtain ⟨i, hi⟩ := hg u
      obtain ⟨j, hj⟩ := hy v
      have hp : (g ^ i, y ^ j) = (g, (1 : H)) ^ i * ((1 : G), y) ^ j := by
        apply Prod.ext
        · change g ^ i = g ^ i * (1 : G) ^ j
          rw [one_zpow, mul_one]
        · change y ^ j = (1 : H) ^ i * y ^ j
          rw [one_zpow, one_mul]
      change ep (u, v) ∈ U
      rw [← hi, ← hj, hp, map_mul, map_zpow, map_zpow]
      exact U.mul_mem (zpow_mem hG i) (zpow_mem hH j)
    have huv' : (e (u, v) : A) = x := congrArg (fun l : L => (l : A)) huv
    exact Eq.mp (congrArg (fun a : A => a ∈ U) huv') hm
  · change Subgroup.zpowers h ⊔ Subgroup.zpowers (e (1, y) : A) ≤
      L ⊔ Subgroup.zpowers h
    refine sup_le le_sup_right (Subgroup.zpowers_le.mpr ?_)
    exact (show L ≤ L ⊔ Subgroup.zpowers h from le_sup_left) (e (1, y)).property

/-- The same quotient period and lift power give the original full lift order. -/
theorem original_lift_order {A G H : Type*} [Group A] [Group G] [Group H]
    (N L : Subgroup A) [N.Normal] (h : A) (f t : ℕ) (hf : 0 < f)
    (e : G × H ≃* L) (g : G) (hgo : orderOf g = t)
    (hperiod : CyclicNormCarrier.period N h = f)
    (hpower : h ^ f = (e (g, 1) : A)) : orderOf h = t * f := by
  have hd : f ∣ orderOf h := by
    rw [← hperiod]
    exact orderOf_map_dvd (QuotientGroup.mk' N) h
  have hp : orderOf (h ^ f) = t := by
    rw [hpower, Subgroup.orderOf_coe, e.orderOf_eq, Prod.orderOf,
      hgo, orderOf_one, Nat.lcm_one_right]
  have hdiv : orderOf h / f = t := (orderOf_pow_of_dvd hf.ne' hd).symm.trans hp
  calc
    orderOf h = orderOf h / f * f := (Nat.div_mul_cancel hd).symm
    _ = t * f := by rw [hdiv]

end Feit.E8PointProductAttachmentR38
