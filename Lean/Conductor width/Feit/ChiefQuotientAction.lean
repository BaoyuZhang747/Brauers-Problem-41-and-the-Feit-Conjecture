import Feit.SolvableResidual

/-!
# The actual ambient action on a maximal normal section

Conjugation of two ambient-normal subgroups descends to their actual
quotient. Ambient maximality forces every invariant subgroup of that
quotient to be trivial or the whole group. No simple-power decomposition
or character assertion is assumed here.
-/

noncomputable section
namespace Feit.ChiefQuotient

variable {G : Type*} [Group G] (R Z : Subgroup G) [R.Normal] [Z.Normal]

theorem conjugation_preserves (g : G) :
    (Z.subgroupOf R).map ((MulAut.conjNormal g : MulAut R) : R →* R) = Z.subgroupOf R := by
  apply le_antisymm
  · rintro x ⟨z, hz, rfl⟩
    exact (inferInstance : Z.Normal).conj_mem (z : G) hz g
  · intro r hr
    refine ⟨MulAut.conjNormal g⁻¹ r, (inferInstance : Z.Normal).conj_mem (r : G) hr g⁻¹, ?_⟩
    change (MulAut.conjNormal g : MulAut R) ((MulAut.conjNormal g⁻¹ : MulAut R) r) = r
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

/-- The actual conjugation action of the original ambient group on R/Z. -/
def action : G →* MulAut (R ⧸ Z.subgroupOf R) where
  toFun g := QuotientGroup.congr (Z.subgroupOf R) (Z.subgroupOf R)
    (MulAut.conjNormal g : MulAut R) (conjugation_preserves R Z g)
  map_one' := by
    ext q
    obtain ⟨r, rfl⟩ := QuotientGroup.mk'_surjective (Z.subgroupOf R) q
    simp only [QuotientGroup.congr_mk', map_one, MulAut.one_apply]
  map_mul' g h := by
    ext q
    obtain ⟨r, rfl⟩ := QuotientGroup.mk'_surjective (Z.subgroupOf R) q
    simp only [MulAut.mul_apply, QuotientGroup.congr_mk']
    congr 1
    exact DFunLike.congr_fun (map_mul (MulAut.conjNormal : G →* MulAut R) g h) r

@[simp] theorem action_mk (g : G) (r : R) :
    action R Z g (QuotientGroup.mk' (Z.subgroupOf R) r) =
      QuotientGroup.mk' (Z.subgroupOf R) (MulAut.conjNormal g r) :=
  QuotientGroup.congr_mk' _ _ (MulAut.conjNormal g : MulAut R)
    (conjugation_preserves R Z g) r

/-- Invariance under the actual ambient quotient action. -/
def Invariant (K : Subgroup (R ⧸ Z.subgroupOf R)) : Prop :=
  ∀ g q, q ∈ K → action R Z g q ∈ K

def lift (K : Subgroup (R ⧸ Z.subgroupOf R)) : Subgroup G :=
  (K.comap (QuotientGroup.mk' (Z.subgroupOf R))).map R.subtype

theorem lift_normal (K : Subgroup (R ⧸ Z.subgroupOf R)) (hK : Invariant R Z K) :
    (lift R Z K).Normal := by
  constructor
  rintro x ⟨r, hr, rfl⟩ g
  refine ⟨MulAut.conjNormal g r, ?_, rfl⟩
  change QuotientGroup.mk' (Z.subgroupOf R) (MulAut.conjNormal g r) ∈ K
  rw [← action_mk]
  exact hK g (QuotientGroup.mk' (Z.subgroupOf R) r) hr

omit [R.Normal] in
theorem lift_le (K : Subgroup (R ⧸ Z.subgroupOf R)) : lift R Z K ≤ R := by
  rintro x ⟨r, _, rfl⟩
  exact r.property

omit [R.Normal] in
theorem le_lift (hZR : Z ≤ R) (K : Subgroup (R ⧸ Z.subgroupOf R)) : Z ≤ lift R Z K := by
  intro z hz
  refine ⟨⟨z, hZR hz⟩, ?_, rfl⟩
  change QuotientGroup.mk' (Z.subgroupOf R) ⟨z, hZR hz⟩ ∈ K
  have he : QuotientGroup.mk' (Z.subgroupOf R) ⟨z, hZR hz⟩ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hz
  rw [he]
  exact K.one_mem

/-- The chief-section minimality follows from maximality among original
ambient-normal subgroups, using the explicit conjugation action. -/
theorem invariant_eq_bot_or_top (hZR : Z < R)
    (hmax : ∀ L : Subgroup G, L.Normal → Z ≤ L → L < R → L = Z)
    (K : Subgroup (R ⧸ Z.subgroupOf R)) (hK : Invariant R Z K) : K = ⊥ ∨ K = ⊤ := by
  by_cases hL : lift R Z K = R
  · right
    apply top_unique
    intro q _
    obtain ⟨r, rfl⟩ := QuotientGroup.mk'_surjective (Z.subgroupOf R) q
    have hr : (r : G) ∈ lift R Z K := hL.symm ▸ r.property
    obtain ⟨s, hs, he⟩ := hr
    have he' : s = r := Subtype.ext he
    exact he' ▸ hs
  · left
    have hz := hmax (lift R Z K) (lift_normal R Z K hK) (le_lift R Z hZR.le K)
      (lt_of_le_of_ne (lift_le R Z K) hL)
    apply le_bot_iff.mp
    intro q hq
    obtain ⟨r, rfl⟩ := QuotientGroup.mk'_surjective (Z.subgroupOf R) q
    have hr : (r : G) ∈ lift R Z K := ⟨r, hq, rfl⟩
    have hrZ : (r : G) ∈ Z := hz ▸ hr
    exact (QuotientGroup.eq_one_iff _).mpr hrZ

theorem quotient_nontrivial (hZR : Z < R) : Nontrivial (R ⧸ Z.subgroupOf R) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro hs
  apply hZR.not_ge
  intro r hr
  have he : QuotientGroup.mk' (Z.subgroupOf R) ⟨r, hr⟩ = 1 := Subsingleton.elim _ _
  exact (QuotientGroup.eq_one_iff (N := Z.subgroupOf R) (⟨r, hr⟩ : R)).mp he

instance quotient_perfect [Group.IsPerfect R] : Group.IsPerfect (R ⧸ Z.subgroupOf R) := inferInstance

/-- Characteristic subgroups are in particular invariant under this action. -/
theorem invariant_of_characteristic (K : Subgroup (R ⧸ Z.subgroupOf R)) [K.Characteristic] :
    Invariant R Z K := by
  intro g q hq
  have he := Subgroup.characteristic_iff_comap_eq.mp (inferInstance : K.Characteristic) (action R Z g)
  exact (show q ∈ K.comap (action R Z g).toMonoidHom from he.symm ▸ hq)

theorem characteristic_eq_bot_or_top (hZR : Z < R)
    (hmax : ∀ L : Subgroup G, L.Normal → Z ≤ L → L < R → L = Z)
    (K : Subgroup (R ⧸ Z.subgroupOf R)) [K.Characteristic] : K = ⊥ ∨ K = ⊤ :=
  invariant_eq_bot_or_top R Z hZR hmax K (invariant_of_characteristic R Z K)

end Feit.ChiefQuotient
