import Feit.OuterActions
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Homomorphisms over an actual cyclic quotient

This proves the group-theoretic extension step in `skew_levi.tex`,
`red:skew-relations` and the following paragraph. The normal subgroup is
literal, the quotient generator is an actual element, and its power in
the subgroup is retained. No splitting of the cyclic quotient is used.

The construction uses the surjection from the actual semidirect product
with the infinite cyclic group, and descends a homomorphism after proving
the required kernel inclusion. The target may in particular be an
automorphism group, giving the finite group action needed there.
-/

noncomputable section
namespace Feit.CyclicQuotientActionExtension

variable {B E : Type*} [Group B] [Group E]

/-- Pairs of automorphisms intertwining a fixed homomorphism. -/
def intertwiningPairs {H : Type*} [Group H] (D : H →* E) :
    Subgroup (MulAut H × MulAut E) where
  carrier p := ∀ h, D (p.1 h) = p.2 (D h)
  one_mem' _ := rfl
  mul_mem' {p q} hp hq h := by
    change D (p.1 (q.1 h)) = p.2 (q.2 (D h))
    rw [hp, hq]
  inv_mem' {p} hp h := by
    apply p.2.injective
    change p.2 (D (p.1.symm h)) = p.2 (p.2.symm (D h))
    rw [p.2.apply_symm_apply]
    exact (hp (p.1.symm h)).symm.trans (congrArg D (p.1.apply_symm_apply h))

variable (H : Subgroup B) [H.Normal] (a : B)

/-- The actual power of the chosen quotient generator lying in H. -/
def powerElement : H :=
  ⟨a ^ orderOf (QuotientGroup.mk' H a), by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' H (a ^ orderOf (QuotientGroup.mk' H a)) = 1
    rw [map_pow, pow_orderOf_eq_one]⟩

@[simp] theorem powerElement_coe :
    (powerElement H a : B) = a ^ orderOf (QuotientGroup.mk' H a) := rfl

def integerAction : Multiplicative ℤ →* MulAut H :=
  (conjugationAction H).comp (zpowersHom B a)

/-- The group H semidirect the infinite cyclic group, before imposing the
actual finite-quotient power relation. -/
abbrev IntegerExtension := H ⋊[integerAction H a] Multiplicative ℤ

def toAmbient : IntegerExtension H a →* B :=
  SemidirectProduct.lift H.subtype (zpowersHom B a) (by intro n; rfl)

@[simp] theorem toAmbient_apply (x : IntegerExtension H a) :
    toAmbient H a x = (x.left : B) * a ^ Multiplicative.toAdd x.right := rfl

include a in
theorem toAmbient_surjective
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤) :
    Function.Surjective (toAmbient H a) := by
  intro b
  have hb : QuotientGroup.mk' H b ∈ Subgroup.zpowers (QuotientGroup.mk' H a) := by
    rw [hgen]; trivial
  obtain ⟨n, hn⟩ := hb
  change QuotientGroup.mk' H a ^ n = QuotientGroup.mk' H b at hn
  have hm : b * (a ^ n)⁻¹ ∈ H := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' H (b * (a ^ n)⁻¹) = 1
    rw [map_mul, map_inv, map_zpow, hn, mul_inv_cancel]
  refine ⟨⟨⟨b * (a ^ n)⁻¹, hm⟩, Multiplicative.ofAdd n⟩, ?_⟩
  change b * (a ^ n)⁻¹ * a ^ n = b
  simp [mul_assoc]

variable (D : H →* E) (s : E)
  (hconj : D.comp (conjugationAction H a).toMonoidHom =
    (MulAut.conj s).toMonoidHom.comp D)

include hconj in
theorem intertwines_integer (n : Multiplicative ℤ) :
    D.comp (integerAction H a n).toMonoidHom =
      (MulAut.conj (zpowersHom E s n)).toMonoidHom.comp D := by
  have hm : (conjugationAction H a, MulAut.conj s) ∈ intertwiningPairs D := by
    intro h
    exact DFunLike.congr_fun hconj h
  have hz := (intertwiningPairs D).zpow_mem hm (Multiplicative.toAdd n)
  ext h
  change D (conjugationAction H (a ^ Multiplicative.toAdd n) h) =
    MulAut.conj (s ^ Multiplicative.toAdd n) (D h)
  rw [map_zpow, map_zpow]
  exact hz h

def toTarget : IntegerExtension H a →* E :=
  SemidirectProduct.lift D (zpowersHom E s) (intertwines_integer H a D s hconj)

@[simp] theorem toTarget_apply (x : IntegerExtension H a) :
    toTarget H a D s hconj x = D x.left * s ^ Multiplicative.toAdd x.right := rfl

include hconj in
theorem kernel_le
    (hpower : s ^ orderOf (QuotientGroup.mk' H a) = D (powerElement H a)) :
    (toAmbient H a).ker ≤ (toTarget H a D s hconj).ker := by
  intro x hx
  have hxB : (x.left : B) * a ^ Multiplicative.toAdd x.right = 1 := hx
  have hq : QuotientGroup.mk' H a ^ Multiplicative.toAdd x.right = 1 := by
    have h := congrArg (QuotientGroup.mk' H) hxB
    have hl : QuotientGroup.mk' H (x.left : B) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr x.left.property
    simpa only [map_mul, map_zpow, map_one, hl, one_mul] using h
  obtain ⟨k, hk⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hq
  have hleft : x.left * (powerElement H a) ^ k = 1 := by
    apply Subtype.ext
    change (x.left : B) * (a ^ orderOf (QuotientGroup.mk' H a)) ^ k = 1
    rw [← zpow_natCast a, ← zpow_mul, ← hk]
    exact hxB
  change D x.left * s ^ Multiplicative.toAdd x.right = 1
  rw [hk, zpow_mul, zpow_natCast, hpower, ← map_zpow, ← map_mul, hleft, map_one]

/-- The actual extension to B, including the nonsplit power relation. -/
def extend
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤)
    (hpower : s ^ orderOf (QuotientGroup.mk' H a) = D (powerElement H a)) : B →* E :=
  (toAmbient H a).liftOfSurjective (toAmbient_surjective H a hgen)
    ⟨toTarget H a D s hconj, kernel_le H a D s hconj hpower⟩

@[simp] theorem extend_toAmbient
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤)
    (hpower : s ^ orderOf (QuotientGroup.mk' H a) = D (powerElement H a))
    (x : IntegerExtension H a) :
    extend H a D s hconj hgen hpower (toAmbient H a x) = toTarget H a D s hconj x :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

@[simp] theorem extend_subgroup
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤)
    (hpower : s ^ orderOf (QuotientGroup.mk' H a) = D (powerElement H a)) (h : H) :
    extend H a D s hconj hgen hpower h = D h := by
  have he := extend_toAmbient H a D s hconj hgen hpower (SemidirectProduct.inl h)
  change extend H a D s hconj hgen hpower ((h : B) * a ^ (0 : ℤ)) = D h * s ^ (0 : ℤ) at he
  simpa only [zpow_zero, mul_one] using he

@[simp] theorem extend_generator
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤)
    (hpower : s ^ orderOf (QuotientGroup.mk' H a) = D (powerElement H a)) :
    extend H a D s hconj hgen hpower a = s := by
  have he := extend_toAmbient H a D s hconj hgen hpower
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))
  change extend H a D s hconj hgen hpower (1 * a ^ (1 : ℤ)) = D 1 * s ^ (1 : ℤ) at he
  simpa only [zpow_one, map_one, one_mul] using he

include a in
theorem hom_ext
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤)
    {f g : B →* E} (hH : f.comp H.subtype = g.comp H.subtype) (ha : f a = g a) : f = g := by
  ext b
  obtain ⟨x, rfl⟩ := toAmbient_surjective H a hgen b
  rw [toAmbient_apply, map_mul, map_mul, map_zpow, map_zpow, ha]
  exact congrArg (fun t => t * g a ^ Multiplicative.toAdd x.right) (DFunLike.congr_fun hH x.left)

include hconj in
/-- The conjugation and actual generator-power relations determine a unique
homomorphism on the whole group. -/
theorem existsUnique_extension
    (hgen : Subgroup.zpowers (QuotientGroup.mk' H a) = ⊤)
    (hpower : s ^ orderOf (QuotientGroup.mk' H a) = D (powerElement H a)) :
    ∃! f : B →* E, f.comp H.subtype = D ∧ f a = s := by
  refine ⟨extend H a D s hconj hgen hpower, ⟨?_, extend_generator H a D s hconj hgen hpower⟩, ?_⟩
  · ext h
    exact extend_subgroup H a D s hconj hgen hpower h
  · intro f hf
    apply hom_ext H a hgen
    · rw [hf.1]
      ext h
      exact (extend_subgroup H a D s hconj hgen hpower h).symm
    · rw [hf.2, extend_generator]

end Feit.CyclicQuotientActionExtension
