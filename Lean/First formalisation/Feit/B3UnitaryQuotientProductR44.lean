import Feit.B3FaithfulProductLineR43

/-! The two cyclic-product lower branches in b3:unitary.
The SAME Spin factor carrier is sent through the actual centre quotient.
Its kernel is derived from the factor injection and the precise mu2 kernel;
the torus order halves, whereas the root order is unchanged. The product
then gives a proper cyclic subgroup and a literal line of field CF(Bp),
for B=4 or8. The source's actual Spin/quotient/Frobenius identifications
remain explicit; no lower subgroup, line or field equality is an input. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3UnitaryQuotientProductR44
open scoped MatrixGroups
open E6CyclicSubgroupR38

variable {F K N S : Type*} [Field F] [Field K] [Group N] [Group S]
  (j : SL(2, K) × SL(2, F) →* N) (pi : N →* S)
  (hneg : (-1 : F) ≠ 1)
  (hker : ∀ x, j x = 1 ↔ x = 1 ∨
    (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
    (x.2 : Matrix (Fin 2) (Fin 2) F) = -1)
  (hpi : ∀ n, pi n = 1 ↔ n = 1 ∨ n = j (diagonalHom (-1), 1))

def quotientCarrier : Kˣ × Multiplicative F →* S := pi.comp (carrier j)

include hneg hker hpi in
theorem quotient_carrier_kernel (x : Kˣ × Multiplicative F) :
    quotientCarrier j pi x = 1 ↔
      (x.1 = 1 ∧ x.2 = 1) ∨ (x.1 = -1 ∧ x.2 = 1) := by
  have hinj := carrier_injective j hneg hker
  have hz : carrier j (-1, 1) = j (diagonalHom (-1), 1) := by
    change j (diagonalHom (-1), SL2BruhatCoordinatesR19.upperHom 1) = _
    rw [map_one]
  change pi (carrier j x) = 1 ↔ _
  rw [hpi, ← hz]
  constructor
  · rintro (hx | hx)
    · have he := hinj (hx.trans (map_one (carrier j)).symm)
      exact Or.inl ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    · have he := hinj hx
      exact Or.inr ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩)
    · left
      have he : x = 1 := Prod.ext h1 h2
      rw [he, map_one]
    · right
      exact congrArg (carrier j) (Prod.ext h1 h2)

private theorem unit_sign_iff_square_one (d : Kˣ) :
    (d = 1 ∨ d = -1) ↔ d ^ 2 = 1 := by
  constructor
  · rintro (rfl | rfl) <;> simp
  · intro hd
    have hv : (d : K) ^ 2 = 1 := congrArg Units.val hd
    rcases sq_eq_one_iff.mp hv with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)

include hneg hker hpi in
theorem quotient_torus_order (d : Kˣ) (B : ℕ) (hd : orderOf d = 2 * B) :
    orderOf (quotientCarrier j pi (d, 1)) = B := by
  have hk (n : ℕ) : (quotientCarrier j pi (d, 1)) ^ n = 1 ↔ d ^ (2 * n) = 1 := by
    rw [← map_pow, quotient_carrier_kernel j pi hneg hker hpi]
    simp only [Prod.pow_mk, Prod.fst, Prod.snd, one_pow, and_true]
    rw [unit_sign_iff_square_one, ← pow_mul, Nat.mul_comm n 2]
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    apply (hk B).mpr
    rw [← hd]
    exact pow_orderOf_eq_one d
  · have hh := (hk (orderOf (quotientCarrier j pi (d, 1)))).mp
      (pow_orderOf_eq_one (quotientCarrier j pi (d, 1)))
    have hdiv := orderOf_dvd_of_pow_eq_one hh
    rw [hd] at hdiv
    obtain ⟨a, ha⟩ := hdiv
    refine ⟨a, ?_⟩
    have he : 2 * orderOf (quotientCarrier j pi (d, 1)) = 2 * (B * a) := by
      simpa only [Nat.mul_assoc] using ha
    omega

include hneg hker hpi in
theorem quotient_root_order (p : ℕ) [CharP F p] :
    orderOf (quotientCarrier j pi (1, Multiplicative.ofAdd (1 : F))) = p := by
  let root : Multiplicative F →* S := (quotientCarrier j pi).comp (MonoidHom.inr _ _)
  have hinj : Function.Injective root := by
    apply (injective_iff_map_eq_one root).mpr
    intro u hu
    have he := (quotient_carrier_kernel j pi hneg hker hpi (1, u)).mp hu
    exact he.elim And.right And.right
  have hu : orderOf (Multiplicative.ofAdd (1 : F)) = p :=
    (orderOf_ofAdd_eq_addOrderOf (1 : F)).trans
      (CharP.eq F (CharP.addOrderOf_one F) inferInstance)
  exact (orderOf_injective root hinj (Multiplicative.ofAdd (1 : F))).trans hu

theorem sixteen_dvd_square_sub_one (p : ℕ) (hp : p % 8 = 7) : 16 ∣ p ^ 2 - 1 := by
  have he : p = 8 * (p / 8) + 7 := by omega
  have hpow : p ^ 2 = 16 * (4 * (p / 8) ^ 2 + 7 * (p / 8) + 3) + 1 := by
    conv_lhs => rw [he]
    ring
  exact ⟨4 * (p / 8) ^ 2 + 7 * (p / 8) + 3, by omega⟩

include hker hpi in
/-- The original C4*Cp and C8*Cp quotient lower lines, with properness and
ordinary field fixation derived on the literal subgroup. -/
theorem exists_original_lower [Finite K]
    (p B : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
    (hK : Nat.card K = p ^ 2) (hB : B = 4 ∨ B = 8)
    (hresidue : B = 8 → p % 8 = 7)
    (phi : MulAut S)
    (hT : ∀ d : Kˣ, phi (quotientCarrier j pi (d, 1)) = quotientCarrier j pi (d, 1))
    (hU : phi (quotientCarrier j pi (1, Multiplicative.ofAdd (1 : F))) =
      quotientCarrier j pi (1, Multiplicative.ofAdd (1 : F)))
    (hnoncomm : ¬ IsMulCommutative S) :
    ∃ d : Kˣ, orderOf d = 2 * B ∧
    ∃ u : S, u = quotientCarrier j pi (d, Multiplicative.ofAdd (1 : F)) ∧
      orderOf u = B * p ∧ Subgroup.zpowers u < ⊤ ∧
      (∀ x : Subgroup.zpowers u, phi x = x) ∧
      ∃ beta : Subgroup.zpowers u →* ℂˣ,
        beta ⟨u, Subgroup.mem_zpowers u⟩ = CyclicComplexPairingR3.complexRoot (B * p) ∧
        characterField (fun x => (beta x : ℂ)) = cyclotomicField (B * p) := by
  have hp2 : 2 < p := by
    have hpge := hp.two_le
    obtain ⟨k,hk⟩ := hodd
    omega
  letI : Fact (2 < p) := ⟨hp2⟩
  have hneg' := CharP.neg_one_ne_one (R := F) p
  have hdiv : 2 * B ∣ Nat.card K - 1 := by
    rw [hK]
    rcases hB with rfl | rfl
    · simpa using Nat.eight_dvd_sq_sub_one_of_odd hodd
    · exact sixteen_dvd_square_sub_one p (hresidue rfl)
  obtain ⟨d,hd⟩ := FiniteFieldNormLine.exists_unit_order K hdiv
  let t := quotientCarrier j pi (d, 1)
  let v := quotientCarrier j pi (1, Multiplicative.ofAdd (1 : F))
  let u := t * v
  have ht : orderOf t = B := quotient_torus_order j pi hneg' hker hpi d B hd
  have hv : orderOf v = p := quotient_root_order j pi hneg' hker hpi p
  have hc : Commute t v := (Commute.all (d, (1 : Multiplicative F))
    (1, Multiplicative.ofAdd (1 : F))).map (quotientCarrier j pi)
  have hcop : B.Coprime p := by
    rcases hB with rfl | rfl
    · simpa using hodd.coprime_two_left.pow_left 2
    · simpa using hodd.coprime_two_left.pow_left 3
  have hu : orderOf u = B * p := by
    simpa only [ht,hv] using hc.orderOf_mul_eq_mul_orderOf_of_coprime
      (show (orderOf t).Coprime (orderOf v) by rw [ht,hv]; exact hcop)
  have hproper : Subgroup.zpowers u < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    apply hnoncomm
    refine ⟨⟨fun x y => ?_⟩⟩
    have hx : x ∈ Subgroup.zpowers u := by rw [he]; trivial
    have hy : y ∈ Subgroup.zpowers u := by rw [he]; trivial
    exact congrArg Subtype.val (mul_comm' (⟨x,hx⟩ : Subgroup.zpowers u) ⟨y,hy⟩)
  have hfix : phi u = u := by
    change phi (t * v) = t * v
    rw [map_mul, hT, hU]
  have hBpos : 0 < B := by rcases hB with rfl | rfl <;> decide
  obtain ⟨beta,hbeta,hfield⟩ := prescribed_line u (B * p) (Nat.mul_pos hBpos hp.pos) hu
  refine ⟨d,hd,u,?_,hu,hproper,?_,beta,hbeta,hfield⟩
  · change quotientCarrier j pi (d, 1) * quotientCarrier j pi
        (1, Multiplicative.ofAdd (1 : F)) = _
    rw [← map_mul]
    simp
  · intro x
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
    rw [← hk, map_zpow, hfix]

end Feit.B3UnitaryQuotientProductR44
