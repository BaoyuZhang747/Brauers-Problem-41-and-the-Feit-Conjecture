import Feit.ResidueBrauerAdditivity
import Feit.SimpleRepresentationClasses
import Feit.ModularScalarExtensionRepresentations

/-! Actual Jordan–Hoelder columns expand into actual residue-compatible
Brauer functions. This is derived from exact characteristic-polynomial
additivity and the constructed complete simple-class family. -/

noncomputable section
namespace Feit.ResidueBrauerCharacter

open CompositionMultiplicity SimpleRepresentationClasses

private theorem sum_of_steps {A : Type*} [AddCommMonoid A]
    (n : ℕ) (a : Fin (n + 1) → A) (b : Fin n → A)
    (h : ∀ i, a i.succ = a i.castSucc + b i) :
    a (Fin.last n) = a 0 + ∑ i, b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    change a (Fin.last n).succ = _
    rw [h (Fin.last n), Fin.sum_univ_castSucc]
    have hi := ih (fun i => a i.castSucc) (fun i => b i.castSucc) (fun i => h i.castSucc)
    simpa only [Fin.castSucc_zero, add_assoc] using congrArg (· + b (Fin.last n)) hi

universe u
variable {p : ℕ} {O k K G M : Type u} [CommRing O] [Field k] [Algebra O k]
  [Field K] [Algebra O K] [Group G] [Finite G]
  [AddCommGroup M] [Module k M] [Module (MonoidAlgebra k G) M]
  [IsScalarTower k (MonoidAlgebra k G) M] [FiniteDimensional k M]
  (r : CompatibleResidueRootLift O k (primeRegularExponent p G))

theorem moduleIntegral_step (s : CompositionSeries (Submodule (MonoidAlgebra k G) M))
    (i : Fin s.length) :
    moduleIntegral r (s i.succ) = moduleIntegral r (s i.castSucc) +
      moduleIntegral r (compositionFactor s i) := by
  let f := Submodule.inclusion (s.step i).le
  let J := (s i.castSucc).comap (s i.succ).subtype
  exact moduleIntegral_exact r f J.mkQ
    (Submodule.inclusion_injective (s.step i).le) J.mkQ_surjective
    (LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ, Submodule.range_inclusion]))

theorem moduleIntegral_eq_sum (s : CompositionSeries (Submodule (MonoidAlgebra k G) M))
    (hhead : s.head = ⊥) (hlast : s.last = ⊤) :
    moduleIntegral r M = ∑ i : Fin s.length, moduleIntegral r (compositionFactor s i) := by
  have h := sum_of_steps s.length (fun i => moduleIntegral r (s i))
    (fun i => moduleIntegral r (compositionFactor s i)) (moduleIntegral_step r s)
  change moduleIntegral r s.last = moduleIntegral r s.head + _ at h
  rw [hhead, hlast, moduleIntegral_subsingleton (M := (⊥ : Submodule (MonoidAlgebra k G) M)) r,
    zero_add] at h
  exact (moduleIntegral_equiv r (Submodule.topEquiv (R := MonoidAlgebra k G) (M := M))).symm.trans h

local instance : IsNoetherian (MonoidAlgebra k G) M := isNoetherian_of_tower k inferInstance
local instance : IsArtinian (MonoidAlgebra k G) M := isArtinian_of_tower k inferInstance

/-- The literal composition multiplicities are coefficients of the genuine
integral lifted-eigenvalue functions. Coverage is proved, not assumed. -/
theorem moduleIntegral_eq_sum_classes :
    moduleIntegral r M = ∑ c : Class k G,
      multiplicity (R := MonoidAlgebra k G) (Carrier k G c) M • moduleIntegral r (Carrier k G c) := by
  classical
  let s := chosenSeries (R := MonoidAlgebra k G) M
  rw [moduleIntegral_eq_sum r s (chosenSeries_head _) (chosenSeries_last _)]
  simp_rw [multiplicity_eq_series (R := MonoidAlgebra k G) _ M s
    (chosenSeries_head _) (chosenSeries_last _), seriesMultiplicity, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let : IsSimpleModule (MonoidAlgebra k G) (compositionFactor s i) := compositionFactor_isSimple s i
  obtain ⟨c, ⟨e⟩⟩ := RegularSimpleClasses.exists_carrier_equiv
    (MonoidAlgebra k G) (compositionFactor s i)
  have hc : ∀ d : Class k G,
      Nonempty (Carrier k G d ≃ₗ[MonoidAlgebra k G] compositionFactor s i) ↔ d = c := by
    intro d
    exact ⟨fun ⟨f⟩ => (RegularSimpleClasses.class_eq_iff _ _ _).mpr ⟨f.trans e⟩,
      fun h => h ▸ ⟨e.symm⟩⟩
  simp only [indicator, hc, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ c)]
  exact moduleIntegral_equiv r e

variable {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

local instance (ρ : Representation k G V) : IsNoetherian (MonoidAlgebra k G) ρ.asModule :=
  isNoetherian_of_tower k inferInstance
local instance (ρ : Representation k G V) : IsArtinian (MonoidAlgebra k G) ρ.asModule :=
  isArtinian_of_tower k inferInstance

/-- Every actual modular representation has the expected expansion in
irreducible Brauer functions with its actual JH coefficients. -/
theorem character_eq_sum_classes (ρ : Representation k G V) :
    character (K := K) r ρ = ∑ c : Class k G,
      multiplicity (R := MonoidAlgebra k G) (Carrier k G c) ρ.asModule •
        character (K := K) r (representation k G c) := by
  have h := moduleIntegral_eq_sum_classes (M := ρ.asModule) r
  have he : moduleIntegral r ρ.asModule = integralValue r ρ := by
    funext g
    exact integralValue_equiv r (ModularScalarExtension.asModuleRepresentationEquiv ρ) g
  rw [he] at h
  funext g
  have hg := congrArg (algebraMap O K) (congrFun h g)
  simpa only [character, moduleIntegral, Finset.sum_apply, Pi.smul_apply, map_sum, map_nsmul] using hg

end Feit.ResidueBrauerCharacter
