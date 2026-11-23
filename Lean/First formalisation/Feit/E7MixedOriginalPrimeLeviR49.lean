import Feit.E7DiagonalPrimeLeviR44
import Feit.E7MixedOriginalIndexR49

/-! The mixed E7 proof uses the first TWO original prime-field Levi factors.
The cyclic order is B=lcm(24,2(p-1)), not the earlier diagonal torusOrder.
The determinant-corrected SL3 map, root-unipotent map and cyclic line APIs
are reused. The actual product subgroup, its generators, prescribed line,
exact line field and prime-field fixation are derived. Centre separation and
the later Lang conjugation remain separate original geometric deductions. -/
noncomputable section
namespace Feit.E7MixedOriginalPrimeLeviR49
open Matrix E7DiagonalPrimeLeviR44 CyclicCarrierValueField CyclicComplexPairingR3

variable {F E X : Type} [Field F] [Field E] [Algebra F E] [Group X]

abbrev Levi (F : Type) [Field F] :=
  SpecialLinearGroup (Fin 3) F × SpecialLinearGroup (Fin 2) F

abbrev Factors (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :=
  Subgroup.zpowers (normCorrected basis d) × Subgroup.zpowers (rootUnipotent (F := F))

def factorsInclusion (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :
    Factors basis d →* Levi F :=
  (Subgroup.zpowers (normCorrected basis d)).subtype.prodMap
    (Subgroup.zpowers (rootUnipotent (F := F))).subtype

theorem factorsInclusion_injective (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :
    Function.Injective (factorsInclusion basis d) := by
  intro x y h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

def embedding (iota : Levi F →* X) (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :
    Factors basis d →* X := iota.comp (factorsInclusion basis d)

def lower (iota : Levi F →* X) (basis : Module.Basis (Fin 2) F E) (d : Eˣ) : Subgroup X :=
  (embedding iota basis d).range

def lowerEquiv (iota : Levi F →* X) (hiota : Function.Injective iota)
    (basis : Module.Basis (Fin 2) F E) (d : Eˣ) : Factors basis d ≃* lower iota basis d :=
  MonoidHom.ofInjective (hiota.comp (factorsInclusion_injective basis d))

def c (iota : Levi F →* X) (hiota : Function.Injective iota)
    (basis : Module.Basis (Fin 2) F E) (d : Eˣ) : lower iota basis d :=
  lowerEquiv iota hiota basis d (generator (normCorrected basis d), 1)

def u (iota : Levi F →* X) (hiota : Function.Injective iota)
    (basis : Module.Basis (Fin 2) F E) (d : Eˣ) : lower iota basis d :=
  lowerEquiv iota hiota basis d (1, generator (rootUnipotent (F := F)))

theorem c_val (iota : Levi F →* X) (hiota : Function.Injective iota)
    (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :
    (c iota hiota basis d).val = iota (normCorrected basis d, 1) := rfl

theorem u_val (iota : Levi F →* X) (hiota : Function.Injective iota)
    (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :
    (u iota hiota basis d).val = iota (1, rootUnipotent (F := F)) := rfl

theorem c_order (iota : Levi F →* X) (hiota : Function.Injective iota)
    (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :
    orderOf (c iota hiota basis d) = orderOf d := by
  rw [c, (lowerEquiv iota hiota basis d).orderOf_eq]
  simp only [Prod.orderOf, orderOf_one, Nat.lcm_one_right, generator_order]
  exact orderOf_injective (normCorrected basis) (normCorrected_injective basis) d

theorem u_order (iota : Levi F →* X) (hiota : Function.Injective iota)
    (basis : Module.Basis (Fin 2) F E) (d : Eˣ) (p : ℕ) [CharP F p] :
    orderOf (u iota hiota basis d) = p := by
  rw [u, (lowerEquiv iota hiota basis d).orderOf_eq]
  simp only [Prod.orderOf, orderOf_one, Nat.lcm_one_left, generator_order]
  exact rootUnipotent_order p

theorem c_u_commute (iota : Levi F →* X) (hiota : Function.Injective iota)
    (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :
    Commute (c iota hiota basis d) (u iota hiota basis d) :=
  (show Commute (generator (normCorrected basis d),
      (1 : Subgroup.zpowers (rootUnipotent (F := F))))
      (1, generator (rootUnipotent (F := F))) by
    apply Prod.ext <;> simp).map (lowerEquiv iota hiota basis d).toMonoidHom

theorem lower_fixed (iota : Levi F →* X) (basis : Module.Basis (Fin 2) F E)
    (d : Eˣ) (Frob : X →* X) (hprime : ∀ x, Frob (iota x) = iota x)
    (l : lower iota basis d) : Frob l.val = l.val := by
  obtain ⟨x, hx⟩ := l.property
  rw [← hx]
  exact hprime _

theorem exists_original_line [Finite F] [Finite E]
    (iota : Levi F →* X) (hiota : Function.Injective iota)
    (p : ℕ) (hp : p.Prime) (hres : p % 12 = 5 ∨ p % 12 = 7) [CharP F p]
    (hF : Nat.card F = p) (hE : Nat.card E = p ^ 2) :
    let basis := FiniteFieldMatrixCarrier.quadraticBasis p hp hF hE
    ∃ d : Eˣ, orderOf d = E7MixedOriginalIndexR49.index p ∧
      orderOf (c iota hiota basis d) = E7MixedOriginalIndexR49.index p ∧
      orderOf (u iota hiota basis d) = p ∧
      ∃ kappa : lower iota basis d →* ℂˣ,
        kappa (c iota hiota basis d) = complexRoot (E7MixedOriginalIndexR49.index p) ∧
        kappa (u iota hiota basis d) = complexRoot p ∧
        characterField (fun l => (kappa l : ℂ)) =
          cyclotomicField (E7MixedOriginalIndexR49.index p * p) := by
  intro basis
  obtain ⟨d, hd⟩ := FiniteFieldNormLine.exists_unit_order E
    (show E7MixedOriginalIndexR49.index p ∣ Nat.card E - 1 by
      rw [hE]; exact E7MixedOriginalIndexR49.index_dvd_quadratic p hres)
  have hc : orderOf (generator (normCorrected basis d)) = E7MixedOriginalIndexR49.index p :=
    (generator_order _).trans ((orderOf_injective (normCorrected basis)
      (normCorrected_injective basis) d).trans hd)
  have hu : orderOf (generator (rootUnipotent (F := F))) = p :=
    (generator_order _).trans (rootUnipotent_order p)
  have hB := E7MixedOriginalIndexR49.index_positive p hp.one_lt
  let chiB := cyclicLine (generator (normCorrected basis d)) (generator_spans _)
    (complexRoot (E7MixedOriginalIndexR49.index p))
    (IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive _ (Nat.ne_of_gt hB))) hc
  let chip := cyclicLine (generator (rootUnipotent (F := F))) (generator_spans _)
    (complexRoot p) (IsPrimitiveRoot.coe_units_iff.mpr (complexRoot_primitive p hp.ne_zero)) hu
  have hchiB : chiB (generator (normCorrected basis d)) =
      complexRoot (E7MixedOriginalIndexR49.index p) := cyclicLine_generator _ _ _ _ _
  have hchip : chip (generator (rootUnipotent (F := F))) = complexRoot p :=
    cyclicLine_generator _ _ _ _ _
  have hfieldB : characterField (fun x => (chiB x : ℂ)) =
      cyclotomicField (E7MixedOriginalIndexR49.index p) := cyclicLine_field _ _ hB _ _ hc
  have hfieldp : characterField (fun x => (chip x : ℂ)) = cyclotomicField p :=
    cyclicLine_field _ _ hp.pos _ _ hu
  let e := lowerEquiv iota hiota basis d
  let kappa0 := chiB.coprod chip
  let kappa := kappa0.comp e.symm.toMonoidHom
  have hk (x : Factors basis d) : kappa (e x) = kappa0 x := by simp [kappa]
  refine ⟨d, hd, (c_order iota hiota basis d).trans hd,
    u_order iota hiota basis d p, kappa, ?_, ?_, ?_⟩
  · change kappa (e (generator (normCorrected basis d), 1)) = _
    rw [hk]
    simp only [kappa0, MonoidHom.coprod_apply, map_one, mul_one, hchiB]
  · change kappa (e (1, generator (rootUnipotent (F := F)))) = _
    rw [hk]
    simp only [kappa0, MonoidHom.coprod_apply, map_one, one_mul, hchip]
  · have hfield : characterField (fun x => (kappa0 x : ℂ)) =
        cyclotomicField (E7MixedOriginalIndexR49.index p * p) := by
      rw [coprod_field, hfieldB, hfieldp, cyclotomicField_sup hB hp.pos,
        (E7MixedOriginalIndexR49.index_coprime p hp hres).lcm_eq_mul]
    exact (characterField_comp_eq_of_surjective (fun x => (kappa0 x : ℂ))
      e.symm e.symm.surjective).trans hfield

set_option pp.maxSteps 20000 in
#check lowerEquiv
set_option pp.maxSteps 20000 in
#check c_order
set_option pp.maxSteps 20000 in
#check u_order
set_option pp.maxSteps 20000 in
#check lower_fixed
set_option pp.maxSteps 20000 in
#check exists_original_line
end Feit.E7MixedOriginalPrimeLeviR49
