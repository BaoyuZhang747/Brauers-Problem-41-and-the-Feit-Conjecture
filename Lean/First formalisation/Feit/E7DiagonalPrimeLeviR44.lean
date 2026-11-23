import Feit.FiniteFieldMatrixCarrier
import Feit.StandardLinearCharacterCoordinatesR3
import Feit.FieldPrimeCyclicTwelveMatricesR32
import Feit.E7DiagonalProductLineR38
import Feit.PrimeFieldMatrixCarrier

/-! The literal prime-field Levi construction in e7_field_diagonal.tex,
lines 129--152. The order-eight matrix is multiplication on F_(p^2) with
its inverse determinant correction, reindexed once to SL3. The other two
factors are the displayed order-three and root-unipotent SL2 matrices.
Only the injective original SL3 x SL2 x SL2 Levi map is a structural input;
the subgroup, its prescribed line, exact field and phase element are derived.
The two order-three factors remain separate when p=3. -/

noncomputable section
namespace Feit.E7DiagonalPrimeLeviR44
open Matrix CyclicComplexPairingR3 PrimeFieldMatrixCarrier

variable {F E X : Type} [Field F] [Field E] [Algebra F E] [Group X]

abbrev Levi (F : Type) [Field F] :=
  SpecialLinearGroup (Fin 3) F ×
    (SpecialLinearGroup (Fin 2) F × SpecialLinearGroup (Fin 2) F)

def normCorrected (basis : Module.Basis (Fin 2) F E) :
    Eˣ →* SpecialLinearGroup (Fin 3) F :=
  (StandardLinearCharacterCoordinatesR3.specialReindex F finSumFinEquiv).toMonoidHom.comp
    (MatrixNormCarrier.correctedHom.comp (FiniteFieldMatrixCarrier.regular basis))

theorem normCorrected_injective (basis : Module.Basis (Fin 2) F E) :
    Function.Injective (normCorrected basis) :=
  (StandardLinearCharacterCoordinatesR3.specialReindex F finSumFinEquiv).injective.comp
    (MatrixNormCarrier.corrected_injective.comp (FiniteFieldMatrixCarrier.regular_injective basis))

abbrev third : SpecialLinearGroup (Fin 2) F := FieldPrimeCyclicTwelveMatricesR32.third
abbrev rootUnipotent : SpecialLinearGroup (Fin 2) F :=
  MatrixNormCarrier.unipotentHom (Multiplicative.ofAdd (1 : F))

theorem rootUnipotent_order (p : ℕ) [CharP F p] :
    orderOf (rootUnipotent (F := F)) = p := by
  exact (orderOf_injective (MatrixNormCarrier.unipotentHom (F := F))
    MatrixNormCarrier.unipotent_injective (Multiplicative.ofAdd (1 : F))).trans
      (CharP.eq F (CharP.addOrderOf_one F) (inferInstance : CharP F p))

abbrev Factors (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :=
  Subgroup.zpowers (normCorrected basis d) ×
    (Subgroup.zpowers (third (F := F)) × Subgroup.zpowers (rootUnipotent (F := F)))

def factorsInclusion (basis : Module.Basis (Fin 2) F E) (d : Eˣ) : Factors basis d →* Levi F :=
  (Subgroup.zpowers (normCorrected basis d)).subtype.prodMap
    ((Subgroup.zpowers (third (F := F))).subtype.prodMap
      (Subgroup.zpowers (rootUnipotent (F := F))).subtype)

theorem factorsInclusion_injective (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :
    Function.Injective (factorsInclusion basis d) := by
  intro x y h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
    (Prod.ext (Subtype.ext (congrArg (fun x : Levi F => x.2.1) h))
      (Subtype.ext (congrArg (fun x : Levi F => x.2.2) h)))

def embedding (iota : Levi F →* X) (basis : Module.Basis (Fin 2) F E) (d : Eˣ) :
    Factors basis d →* X := iota.comp (factorsInclusion basis d)

def lower (iota : Levi F →* X) (basis : Module.Basis (Fin 2) F E) (d : Eˣ) : Subgroup X :=
  (embedding iota basis d).range

def lowerEquiv (iota : Levi F →* X) (hiota : Function.Injective iota)
    (basis : Module.Basis (Fin 2) F E) (d : Eˣ) : Factors basis d ≃* lower iota basis d :=
  MonoidHom.ofInjective (hiota.comp (factorsInclusion_injective basis d))

def generator {G : Type*} [Group G] (g : G) : Subgroup.zpowers g :=
  ⟨g, Subgroup.mem_zpowers g⟩

theorem generator_spans {G : Type*} [Group G] (g : G) (x : Subgroup.zpowers g) :
    x ∈ Subgroup.zpowers (generator g) := by
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp x.property
  exact Subgroup.mem_zpowers_iff.mpr ⟨z, Subtype.ext hz⟩

theorem generator_order {G : Type*} [Group G] (g : G) :
    orderOf (generator g) = orderOf g :=
  (orderOf_injective (Subgroup.zpowers g).subtype Subtype.val_injective _).symm

def phase (basis : Module.Basis (Fin 2) F E) (d : Eˣ) (p : ℕ) : Factors basis d :=
  if p = 3 then (generator (normCorrected basis d), 1, 1)
  else (generator (normCorrected basis d) ^ 3, generator (third (F := F)) ^ 2, 1)

theorem lcm_field_index (p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    Nat.lcm 24 p = torusOrder p * p := by
  by_cases hp3 : p = 3
  · subst p
    norm_num [torusOrder]
  · have h8 : Nat.Coprime 8 p := by
      simpa using hodd.coprime_two_left.pow_left 3
    have h3 : Nat.Coprime 3 p :=
      (Nat.coprime_primes (by decide : Nat.Prime 3) hp).mpr (fun he => hp3 he.symm)
    have h24 : Nat.Coprime 24 p := h8.mul_left h3
    rw [h24.lcm_eq_mul, torusOrder, if_neg hp3]

theorem lower_fixed (iota : Levi F →* X) (basis : Module.Basis (Fin 2) F E)
    (d : Eˣ) (Frob : X →* X) (hprime : ∀ x, Frob (iota x) = iota x)
    (l : lower iota basis d) : Frob l.val = l.val := by
  obtain ⟨x, hx⟩ := l.property
  rw [← hx]
  exact hprime _

/-- The actual prime Levi map receives the same matrices and prescribed line.
No subgroup, line, phase value or exact lower field is supplied as a premise. -/
theorem exists_original_line [Finite F] [Finite E]
    (iota : Levi F →* X) (hiota : Function.Injective iota)
    (p : ℕ) (hp : p.Prime) (hodd : Odd p) [CharP F p]
    (hF : Nat.card F = p) (hE : Nat.card E = p ^ 2) :
    let basis := FiniteFieldMatrixCarrier.quadraticBasis p hp hF hE
    ∃ d : Eˣ, orderOf d = 8 ∧
      ∃ kappa : lower iota basis d →* ℂˣ,
        characterField (fun l => (kappa l : ℂ)) = cyclotomicField (torusOrder p * p) ∧
        kappa (lowerEquiv iota hiota basis d (phase basis d p)) = complexRoot (torusOrder p) ∧
        orderOf (lowerEquiv iota hiota basis d (phase basis d p)) = torusOrder p := by
  intro basis
  obtain ⟨d, hd⟩ := FiniteFieldNormLine.exists_unit_order E
    (show 8 ∣ Nat.card E - 1 by rw [hE]; exact Nat.eight_dvd_sq_sub_one_of_odd hodd)
  have hu : orderOf (generator (normCorrected basis d)) = 8 :=
    (generator_order _).trans ((orderOf_injective (normCorrected basis)
      (normCorrected_injective basis) d).trans hd)
  have hv : orderOf (generator (third (F := F))) = 3 :=
    (generator_order _).trans FieldPrimeCyclicTwelveMatricesR32.third_order
  have hw : orderOf (generator (rootUnipotent (F := F))) = p :=
    (generator_order _).trans (rootUnipotent_order p)
  obtain ⟨kappa0, h8, _h3, _hp, hK, h24, ho24⟩ := E7DiagonalProductLineR38.exists_line
    (generator (normCorrected basis d)) (generator (third (F := F)))
    (generator (rootUnipotent (F := F))) (generator_spans _) (generator_spans _)
    (generator_spans _) p hp.pos hu hv hw
  let e := lowerEquiv iota hiota basis d
  let kappa := kappa0.comp e.symm.toMonoidHom
  have hk (x : Factors basis d) : kappa (e x) = kappa0 x := by simp [kappa]
  refine ⟨d, hd, kappa, ?_, ?_, ?_⟩
  · exact (characterField_comp_eq_of_surjective (fun x => (kappa0 x : ℂ))
      e.symm e.symm.surjective).trans (hK.trans (congrArg cyclotomicField (lcm_field_index p hp hodd)))
  · rw [hk]
    by_cases hp3 : p = 3
    · simpa only [phase, torusOrder, if_pos hp3] using h8
    · simpa only [phase, torusOrder, if_neg hp3] using h24
  · rw [e.orderOf_eq]
    by_cases hp3 : p = 3
    · simpa [phase, torusOrder, hp3, Prod.orderOf, hu]
    · simpa only [phase, torusOrder, if_neg hp3] using ho24

end Feit.E7DiagonalPrimeLeviR44
