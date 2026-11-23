import Feit.HigherBSingletonPrimeTorusLineR54

/-! The same singleton beta on its actual C8 times Cp core and on the
full square-torus intersection. The field and primitive values are derived
from the constructed BS6 line. The core is disjoint from the whole third
torus; later norm lifts need only centralize this core, not the third torus. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonCoreLineR54
open Matrix CyclicComplexPairingR3 HigherBSingletonShortRootR54
open HigherBSingletonPrimeTorusLineR54
open scoped MatrixGroups

variable {F E k D : Type} [Field F] [Field E] [Algebra F E]
  [Field k] [Finite k] [Group D]
  (f : F →+* k) (basis : Module.Basis (Fin 2) F E)
  (iota : GL (Fin 3) k × (shortHom (F := k)).range →* D) (d : Eˣ)

def coreMap : Factors (k := k) d →* D :=
  (fullMap f basis iota d).comp (MonoidHom.inr _ _)

def torusMap : kˣ →* D :=
  (fullMap f basis iota d).comp (MonoidHom.inl _ _)

theorem coreMap_injective (hiota : Function.Injective iota) :
    Function.Injective (coreMap f basis iota d) := by
  intro a b h
  exact congrArg (fun z : kˣ × Factors (k := k) d => z.2)
    (fullMap_injective f basis iota hiota d h)

theorem core_torus_disjoint (hiota : Function.Injective iota) :
    (coreMap f basis iota d).range ⊓ (torusMap f basis iota d).range = ⊥ := by
  apply bot_unique
  rintro z ⟨⟨a, rfl⟩, ⟨t, ht⟩⟩
  have he : ((1 : kˣ), a) = (t, (1 : Factors (k := k) d)) :=
    fullMap_injective f basis iota hiota d ht.symm
  have ha : a = 1 := congrArg (fun z : kˣ × Factors (k := k) d => z.2) he
  rw [ha, map_one]
  exact Subgroup.one_mem _

/-- One choice of the BS6 line supplies both the core and the full lower
intersection. No field or lower-character conclusion is supplied as input. -/
theorem original_core_and_square_torus_line (hiota : Function.Injective iota)
    (hd : orderOf d = 8) (p : ℕ) [CharP k p] (hp : p.Prime) (hodd : Odd p) :
    ∃ eC : Factors (k := k) d ≃* (coreMap f basis iota d).range,
      (∀ a, (eC a : D) = coreMap f basis iota d a) ∧
      ∃ eM : (Squares (k := k) × Factors (k := k) d) ≃*
          (lowerMap f basis iota d).range,
        (∀ x, (eM x : D) = lowerMap f basis iota d x) ∧
        ∃ betaC : (coreMap f basis iota d).range →* ℂˣ,
        ∃ betaM : (lowerMap f basis iota d).range →* ℂˣ,
          (∀ t a, betaM (eM (t, a)) = betaC (eC a)) ∧
          (∀ t, betaM (eM (t, 1)) = 1) ∧
          betaC (eC (E7DiagonalPrimeLeviR44.generator d, 1)) = complexRoot 8 ∧
          betaC (eC (1, E7DiagonalPrimeLeviR44.generator
            (Multiplicative.ofAdd (1 : k)))) = complexRoot p ∧
          characterField (fun x => (betaC x : ℂ)) = cyclotomicField (8 * p) ∧
          characterField (fun x => (betaM x : ℂ)) = cyclotomicField (8 * p) := by
  obtain ⟨eM, heM, betaM, ht, hdv, huv, hf⟩ :=
    original_product_line f basis iota hiota d hd p hp hodd
  let beta0 : Factors (k := k) d →* ℂˣ :=
    (betaM.comp eM.toMonoidHom).comp (MonoidHom.inr _ _)
  have hfactor (t : Squares (k := k)) (a : Factors (k := k) d) :
      betaM (eM (t, a)) = beta0 a := by
    rw [show (t, a) = (t, 1) * (1, a) by simp,
      map_mul, map_mul, ht, one_mul]
    rfl
  have hf0 : characterField (fun a => (beta0 a : ℂ)) =
      characterField (fun x => (betaM x : ℂ)) := by
    apply le_antisymm
    · apply characterField_le_iff.mpr
      intro a
      exact mem_characterField (fun x => (betaM x : ℂ)) (eM (1, a))
    · apply characterField_le_iff.mpr
      intro x
      obtain ⟨⟨t, a⟩, rfl⟩ := eM.surjective x
      rw [hfactor]
      exact mem_characterField (fun a => (beta0 a : ℂ)) a
  let eC := MonoidHom.ofInjective (coreMap_injective f basis iota d hiota)
  let betaC := beta0.comp eC.symm.toMonoidHom
  have hC (a : Factors (k := k) d) : betaC (eC a) = beta0 a := by
    simp only [betaC, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
  refine ⟨eC, (fun _ => rfl), eM, heM, betaC, betaM, ?_, ht, ?_, ?_, ?_, hf⟩
  · intro t a
    exact (hfactor t a).trans (hC a).symm
  · exact (hC _).trans hdv
  · exact (hC _).trans huv
  · exact (characterField_comp_eq_of_surjective
      (fun a => (beta0 a : ℂ)) eC.symm eC.symm.surjective).trans (hf0.trans hf)

end Feit.HigherBSingletonCoreLineR54
