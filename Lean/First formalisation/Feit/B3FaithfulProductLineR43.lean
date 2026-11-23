import Feit.E6CyclicSubgroupR38
import Feit.B3UnitaryEightMinusPlaneR43

/-! The actual C8 x Cp subgroup and prescribed line in b3_small_rank.tex,
lines 44--66. Reuse the retained two-factor diagonal-sign-kernel injection
on SL2(Fp²) x SL2(Fp), which is exactly the Spin4-minus / Spin3 shape here.
The original orthogonal-subspace/Spin factor dictionary remains explicit.
No carrier, lower line, lower field or matched relation is an input.
The upper norm-matching application and torus/Frobenius dictionary are
separate. The same literal exponential primitive roots are retained. -/

noncomputable section
set_option Elab.async false
namespace Feit.B3FaithfulProductLineR43
open scoped MatrixGroups
open E6CyclicSubgroupR38 CyclicComplexPairingR3

variable {F K N : Type*} [Field F] [Field K] [Group N]
  (j : SL(2, K) × SL(2, F) →* N)

abbrev Factors (d : Kˣ) := Subgroup.zpowers d ×
  Subgroup.zpowers (Multiplicative.ofAdd (1 : F))

def productMap (d : Kˣ) : Factors (F := F) d →* N :=
  (carrier j).comp ((Subgroup.zpowers d).subtype.prodMap
    (Subgroup.zpowers (Multiplicative.ofAdd (1 : F))).subtype)

theorem productMap_injective (hneg : (-1 : F) ≠ 1)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) F) = -1) (d : Kˣ) :
    Function.Injective (productMap j d) := by
  intro a b h
  have he := carrier_injective j hneg hker h
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst he)
  · exact Subtype.ext (congrArg Prod.snd he)

theorem productMap_proper (d : Kˣ) (hnoncomm : ¬ IsMulCommutative N) :
    (productMap j d).range < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro he
  apply hnoncomm
  refine ⟨⟨fun x y => ?_⟩⟩
  obtain ⟨a, rfl⟩ := (MonoidHom.range_eq_top.mp he) x
  obtain ⟨b, rfl⟩ := (MonoidHom.range_eq_top.mp he) y
  rw [← map_mul, ← map_mul, mul_comm' a b]

def torusGenerator (d : Kˣ) : Subgroup.zpowers d := ⟨d, Subgroup.mem_zpowers d⟩

def rootGenerator : Subgroup.zpowers (Multiplicative.ofAdd (1 : F)) :=
  ⟨Multiplicative.ofAdd 1, Subgroup.mem_zpowers _⟩

theorem root_eight_fourth : (complexRoot 8 : ℂ) ^ 4 = -1 := by
  change Complex.exp (2 * Real.pi * Complex.I / 8) ^ 4 = -1
  rw [← Complex.exp_nat_mul]
  simp only [Nat.cast_ofNat]
  rw [show (4 : ℂ) * (2 * Real.pi * Complex.I / 8) = Real.pi * Complex.I by ring]
  exact Complex.exp_pi_mul_I

variable [Finite K]

/-- The lower character has the prescribed values on the actual torus/root
factors and the exact field CF8p. Its fourth torus power is the original
central scalar in the first Spin factor, with character value minus one. -/
theorem exists_original_product_line (p : ℕ) (hp : p.Prime) (hodd : Odd p)
    [CharP F p] (hK : Nat.card K = p ^ 2)
    (hker : ∀ x, j x = 1 ↔ x = 1 ∨
      (x.1 : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      (x.2 : Matrix (Fin 2) (Fin 2) F) = -1)
    (hnoncomm : ¬ IsMulCommutative N) :
    ∃ d : Kˣ, orderOf d = 8 ∧
      ∃ e : Factors (F := F) d ≃* (productMap j d).range,
        (∀ x, (e x : N) = productMap j d x) ∧
        (productMap j d).range < ⊤ ∧
        (e (torusGenerator d, 1) : N) ^ 4 = j (diagonalHom (-1), 1) ∧
        ∃ beta : (productMap j d).range →* ℂˣ,
          beta (e (torusGenerator d, 1)) = complexRoot 8 ∧
          beta (e (1, rootGenerator (F := F))) = complexRoot p ∧
          characterField (fun x => (beta x : ℂ)) = cyclotomicField (8 * p) ∧
          (beta (e (torusGenerator d, 1) ^ 4) : ℂ) = -1 := by
  have hp2 : 2 < p := by
    have hpge := hp.two_le
    have htwo : p ≠ 2 := by
      intro h
      obtain ⟨k, hk⟩ := hodd
      omega
    omega
  letI : Fact (2 < p) := ⟨hp2⟩
  obtain ⟨d, hd⟩ := FiniteFieldNormLine.exists_unit_order K
    (show 8 ∣ Nat.card K - 1 by rw [hK]; exact Nat.eight_dvd_sq_sub_one_of_odd hodd)
  let u : Multiplicative F := Multiplicative.ofAdd 1
  have hu : orderOf u = p :=
    (orderOf_ofAdd_eq_addOrderOf (1 : F)).trans
      (CharP.eq F (CharP.addOrderOf_one F) inferInstance)
  obtain ⟨chi, hchi, hchiField⟩ := prescribed_line d 8 (by decide) hd
  obtain ⟨psi, hpsi, hpsiField⟩ := prescribed_line u p hp.pos hu
  let e := MonoidHom.ofInjective (productMap_injective j (CharP.neg_one_ne_one (R := F) p) hker d)
  let beta0 : Factors (F := F) d →* ℂˣ := chi.coprod psi
  let beta : (productMap j d).range →* ℂˣ := beta0.comp e.symm.toMonoidHom
  have hbeta (x : Factors (F := F) d) : beta (e x) = beta0 x := by simp [beta]
  have hbD : beta (e (torusGenerator d, 1)) = complexRoot 8 := by
    rw [hbeta]
    simpa only [beta0, MonoidHom.coprod_apply, map_one, mul_one, torusGenerator] using hchi
  have hbU : beta (e (1, rootGenerator (F := F))) = complexRoot p := by
    rw [hbeta]
    simpa only [beta0, MonoidHom.coprod_apply, map_one, one_mul, rootGenerator, u] using hpsi
  have hcop : Nat.Coprime 8 p := by
    have h2 : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hodd
    simpa using h2.pow_left 3
  have hfield : characterField (fun x => (beta x : ℂ)) = cyclotomicField (8 * p) := by
    change characterField ((fun x => (beta0 x : ℂ)) ∘ e.symm) = _
    rw [characterField_comp_eq_of_surjective _ _ e.symm.surjective]
    rw [show beta0 = chi.coprod psi from rfl, CyclicCarrierValueField.coprod_field,
      hchiField, hpsiField, cyclotomicField_sup (by decide) hp.pos, hcop.lcm_eq_mul]
  have hd4 : d ^ 4 = -1 := Units.ext (by
    simpa only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] using
      B3UnitaryEightMinusPlaneR43.fourth_power d hd)
  have hcentral : (e (torusGenerator d, 1) : N) ^ 4 = j (diagonalHom (-1), 1) := by
    change (carrier j (d, 1)) ^ 4 = _
    rw [← map_pow]
    change j (diagonalHom (d ^ 4), SL2BruhatCoordinatesR19.upperHom (1 ^ 4)) = _
    rw [hd4, one_pow, map_one]
  refine ⟨d, hd, e, (fun _ => rfl), productMap_proper j d hnoncomm,
    hcentral, beta, hbD, hbU, hfield, ?_⟩
  rw [map_pow, hbD, Units.val_pow_eq_pow_val]
  exact root_eight_fourth

end Feit.B3FaithfulProductLineR43
