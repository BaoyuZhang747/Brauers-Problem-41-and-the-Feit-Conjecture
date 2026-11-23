import Feit.NormalizerCyclicQuotientR14
import Feit.CyclicAutomorphismAmbient

/-! Literal geometry of h = n * phi in S semidirect <phi>. The source
normalizer, fixed-n and power hypotheses derive the quotient dictionary;
no centralization or desired intersection is assumed. -/
noncomputable section
namespace Feit.CyclicLiftGeometryR14

variable {S : Type*} [Group S] (phi : MulAut S) (L : Subgroup S) (n : S)

def lower : Subgroup (CyclicAutomorphismAmbient.Ambient phi) :=
  L.map (SemidirectProduct.inl : S →* CyclicAutomorphismAmbient.Ambient phi)

def lowerEquiv : L ≃* lower phi L :=
  L.equivMapOfInjective SemidirectProduct.inl SemidirectProduct.inl_injective

theorem lowerEquiv_val (l : L) :
    (lowerEquiv phi L l : CyclicAutomorphismAmbient.Ambient phi) =
      SemidirectProduct.inl (l : S) := rfl

def lift : CyclicAutomorphismAmbient.Ambient phi :=
  ⟨n, CyclicAutomorphismAmbient.generatorAut phi⟩

theorem lift_eq : lift phi n = SemidirectProduct.inl n *
    SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut phi) :=
  SemidirectProduct.mk_eq_inl_mul_inr _ _

theorem lower_le_normal : lower phi L ≤ CyclicAutomorphismAmbient.normal phi := by
  rintro x ⟨l, hl, rfl⟩
  exact SemidirectProduct.rightHom_inl l

theorem inl_normalizes (hn : n ∈ Subgroup.normalizer (L : Set S)) :
    (SemidirectProduct.inl n : CyclicAutomorphismAmbient.Ambient phi) ∈
      Subgroup.normalizer (lower phi L : Set (CyclicAutomorphismAmbient.Ambient phi)) :=
  L.le_normalizer_map SemidirectProduct.inl ⟨n, hn, rfl⟩

theorem inr_normalizes (hL : L.map phi.toMonoidHom = L) :
    (SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut phi) :
      CyclicAutomorphismAmbient.Ambient phi) ∈
      Subgroup.normalizer (lower phi L : Set (CyclicAutomorphismAmbient.Ambient phi)) := by
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  have hc : (MulAut.conj (SemidirectProduct.inr
      (CyclicAutomorphismAmbient.generatorAut phi) : CyclicAutomorphismAmbient.Ambient phi)).toMonoidHom.comp
      (SemidirectProduct.inl : S →* CyclicAutomorphismAmbient.Ambient phi) =
      SemidirectProduct.inl.comp phi.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    change SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut phi) *
      SemidirectProduct.inl x * (SemidirectProduct.inr
        (CyclicAutomorphismAmbient.generatorAut phi) : CyclicAutomorphismAmbient.Ambient phi)⁻¹ =
      SemidirectProduct.inl (phi x)
    have he : ((Subgroup.zpowers phi).subtype
        (CyclicAutomorphismAmbient.generatorAut phi)) x = phi x := rfl
    simpa only [map_inv] using
      (SemidirectProduct.inl_aut (CyclicAutomorphismAmbient.generatorAut phi) x).symm.trans
        (congrArg SemidirectProduct.inl he)
  unfold lower
  rw [Subgroup.map_map]
  change L.map ((MulAut.conj (SemidirectProduct.inr
    (CyclicAutomorphismAmbient.generatorAut phi) : CyclicAutomorphismAmbient.Ambient phi)).toMonoidHom.comp
    (SemidirectProduct.inl : S →* CyclicAutomorphismAmbient.Ambient phi)) =
    L.map (SemidirectProduct.inl : S →* CyclicAutomorphismAmbient.Ambient phi)
  rw [hc, ← Subgroup.map_map, hL]

theorem lift_normalizes (hL : L.map phi.toMonoidHom = L)
    (hn : n ∈ Subgroup.normalizer (L : Set S)) :
    lift phi n ∈ Subgroup.normalizer
      (lower phi L : Set (CyclicAutomorphismAmbient.Ambient phi)) := by
  rw [lift_eq]
  exact (Subgroup.normalizer _).mul_mem (inl_normalizes phi L n hn)
    (inr_normalizes phi L hL)

theorem lift_quotient : QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi) (lift phi n) =
    CyclicAutomorphismAmbient.generator phi :=
  (CyclicAutomorphismAmbient.quotientEquiv phi).injective rfl

theorem lift_period (r : ℕ) (horder : orderOf phi = r) :
    orderOf (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi) (lift phi n)) = r := by
  rw [lift_quotient, CyclicAutomorphismAmbient.generator_order, horder]

theorem lift_power (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n) :
    lift phi n ^ r = (SemidirectProduct.inl (n ^ r) : CyclicAutomorphismAmbient.Ambient phi) := by
  have hc : Commute (SemidirectProduct.inl n : CyclicAutomorphismAmbient.Ambient phi)
      (SemidirectProduct.inr (CyclicAutomorphismAmbient.generatorAut phi)) := by
    apply SemidirectProduct.ext
    · change n * 1 = 1 * phi n
      rw [mul_one, one_mul, hfix]
    · change 1 * CyclicAutomorphismAmbient.generatorAut phi =
        CyclicAutomorphismAmbient.generatorAut phi * 1
      simp only [one_mul, mul_one]
  have hg : CyclicAutomorphismAmbient.generatorAut phi ^ r = 1 := by
    apply Subtype.ext
    change phi ^ r = 1
    rw [← horder, pow_orderOf_eq_one]
  rw [lift_eq, hc.mul_pow,
    ← map_pow (SemidirectProduct.inl : S →* CyclicAutomorphismAmbient.Ambient phi),
    ← map_pow (SemidirectProduct.inr : Subgroup.zpowers phi →*
      CyclicAutomorphismAmbient.Ambient phi), hg, map_one, mul_one]

theorem lift_power_mem (r : ℕ) (horder : orderOf phi = r) (hfix : phi n = n)
    (hpow : n ^ r ∈ L) :
    lift phi n ^ orderOf (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi) (lift phi n)) ∈
      lower phi L := by
  rw [lift_period phi n r horder, lift_power phi n r horder hfix]
  exact ⟨n ^ r, hpow, rfl⟩

theorem lift_generates :
    Subgroup.zpowers (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi) (lift phi n)) = ⊤ := by
  rw [lift_quotient]
  exact top_unique (fun x _ => CyclicAutomorphismAmbient.generator_spans phi x)

end Feit.CyclicLiftGeometryR14
