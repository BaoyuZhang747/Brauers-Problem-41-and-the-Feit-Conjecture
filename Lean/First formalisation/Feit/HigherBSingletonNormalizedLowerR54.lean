import Feit.HigherBSingletonCoreLineR54
import Feit.E7DiagonalProductCarrierR43
import Feit.E7DiagonalNormalizedCarrierLineR38
import Feit.CyclotomicStandardRoots

/-! The original singleton lower line on <B0,h>. The same constructed
core and square-torus line determine a line on the complete B0, trivial
on T3. Literal fixation of d and u and the coefficient action on T3 derive
normalization and invariance; h need not centralize T3. The nonsplit power
relation gives the prescribed generator value by the retained cyclic
extension theorem. No line, field equality, invariance, or matched result
is an input. Actual ambient/quotient interpretation and the later direct
norm-lift caller, returns, and full actor remain separate. -/
noncomputable section
set_option Elab.async false
namespace Feit.HigherBSingletonNormalizedLowerR54
open Matrix CyclicComplexPairingR3 HigherBSingletonShortRootR54
open HigherBSingletonPrimeTorusLineR54 HigherBSingletonCoreLineR54
open scoped MatrixGroups

variable {F E k A : Type} [Field F] [Field E] [Algebra F E]
  [Field k] [Finite k] [Group A] [Finite A]
  (f : F →+* k) (basis : Module.Basis (Fin 2) F E)
  (iota : GL (Fin 3) k × (shortHom (F := k)).range →* A) (d : Eˣ)

abbrev base : Subgroup A :=
  (coreMap f basis iota d).range ⊔ (torusMap f basis iota d).range

theorem fullMap_decompose (t : kˣ) (a : Factors (k := k) d) :
    fullMap f basis iota d (t, a) =
      coreMap f basis iota d a * torusMap f basis iota d t := by
  change fullMap f basis iota d (t, a) =
    fullMap f basis iota d (1, a) * fullMap f basis iota d (t, 1)
  rw [← map_mul]
  congr 1
  simp only [Prod.mul_def, one_mul, mul_one]

theorem base_eq_range : base f basis iota d = (fullMap f basis iota d).range := by
  apply le_antisymm
  · apply sup_le
    · rintro _ ⟨a, rfl⟩
      exact ⟨(1, a), rfl⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨(t, 1), rfl⟩
  · rintro _ ⟨⟨t, a⟩, rfl⟩
    rw [fullMap_decompose]
    exact (base f basis iota d).mul_mem
      ((show (coreMap f basis iota d).range ≤ base f basis iota d from le_sup_left) (show coreMap f basis iota d a ∈ (coreMap f basis iota d).range from ⟨a,rfl⟩))
      ((show (torusMap f basis iota d).range ≤ base f basis iota d from le_sup_right) (show torusMap f basis iota d t ∈ (torusMap f basis iota d).range from ⟨t,rfl⟩))

theorem lower_le_base : (lowerMap f basis iota d).range ≤ base f basis iota d := by
  rw [base_eq_range]
  rintro _ ⟨x, rfl⟩
  exact ⟨(x.1.val, x.2), rfl⟩

private theorem torus_injective (hiota : Function.Injective iota) :
    Function.Injective (torusMap f basis iota d) := by
  intro t s h
  exact congrArg (fun z : kˣ × Factors (k := k) d => z.1)
    (fullMap_injective f basis iota hiota d h)

private theorem core_torus_commute
    (a : (coreMap f basis iota d).range) (t : (torusMap f basis iota d).range) :
    Commute (a : A) (t : A) := by
  obtain ⟨v, hv⟩ := a.property
  obtain ⟨w, hw⟩ := t.property
  rw [← hv, ← hw]
  exact (Commute.all (1, v) (w, (1 : Factors (k := k) d))).map
    (fullMap f basis iota d)

private theorem fixes_core (h : A)
    (hd : Commute h (coreMap f basis iota d (E7DiagonalPrimeLeviR44.generator d, 1)))
    (hu : Commute h (coreMap f basis iota d (1,
      E7DiagonalPrimeLeviR44.generator (Multiplicative.ofAdd (1 : k)))))
    (a : (coreMap f basis iota d).range) : h * (a : A) * h⁻¹ = a := by
  obtain ⟨v, hv⟩ := a.property
  have h1 : Commute h (coreMap f basis iota d (v.1, 1)) := by
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
      (E7DiagonalPrimeLeviR44.generator_spans d v.1)
    change Commute h (((coreMap f basis iota d).comp (MonoidHom.inl _ _)) v.1)
    rw [← hz, map_zpow]
    exact hd.zpow_right z
  have h2 : Commute h (coreMap f basis iota d (1, v.2)) := by
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
      (E7DiagonalPrimeLeviR44.generator_spans (Multiplicative.ofAdd (1 : k)) v.2)
    change Commute h (((coreMap f basis iota d).comp (MonoidHom.inr _ _)) v.2)
    rw [← hz, map_zpow]
    exact hu.zpow_right z
  have hc : Commute h (coreMap f basis iota d v) := by
    rw [show v = (v.1, 1) * (1, v.2) by simp, map_mul]
    exact h1.mul_right h2
  rw [← hv, hc.eq, mul_assoc, mul_inv_cancel, mul_one]

/-- The SAME core choice extends to all of B0; its restriction is the
already constructed square-torus line, not a separately chosen character. -/
theorem original_base_line (hiota : Function.Injective iota)
    (hd8 : orderOf d = 8) (p : ℕ) [CharP k p] (hp : p.Prime) (hodd : Odd p)
    (h : A)
    (hd : Commute h (coreMap f basis iota d (E7DiagonalPrimeLeviR44.generator d, 1)))
    (hu : Commute h (coreMap f basis iota d (1,
      E7DiagonalPrimeLeviR44.generator (Multiplicative.ofAdd (1 : k)))))
    (sigma : MulAut kˣ)
    (ht : ∀ t, h * torusMap f basis iota d t = torusMap f basis iota d (sigma t) * h) :
    h ∈ Subgroup.normalizer (base f basis iota d : Set A) ∧
    ∃ beta : base f basis iota d →* ℂˣ,
      (∀ b : base f basis iota d, ∀ hb : h * (b : A) * h⁻¹ ∈ base f basis iota d,
        beta ⟨h * (b : A) * h⁻¹, hb⟩ = beta b) ∧
      characterField (fun b => (beta b : ℂ)) = cyclotomicField (8 * p) ∧
      (∀ t, beta ⟨torusMap f basis iota d t, (show (torusMap f basis iota d).range ≤ base f basis iota d from le_sup_right) ⟨t,rfl⟩⟩ = 1) ∧
      beta ⟨coreMap f basis iota d (E7DiagonalPrimeLeviR44.generator d, 1),
        (show (coreMap f basis iota d).range ≤ base f basis iota d from le_sup_left) ⟨_,rfl⟩⟩ = complexRoot 8 ∧
      beta ⟨coreMap f basis iota d (1,
        E7DiagonalPrimeLeviR44.generator (Multiplicative.ofAdd (1 : k))),
        (show (coreMap f basis iota d).range ≤ base f basis iota d from le_sup_left) ⟨_,rfl⟩⟩ = complexRoot p ∧
      ∃ betaM : (lowerMap f basis iota d).range →* ℂˣ,
        (∀ x, beta (Subgroup.inclusion (lower_le_base f basis iota d) x) = betaM x) ∧
        characterField (fun x => (betaM x : ℂ)) = cyclotomicField (8 * p) := by
  obtain ⟨eC, heC, eM, heM, betaC, betaM, hfactor, _htriv, hdv, huv, hCF, hMF⟩ :=
    original_core_and_square_torus_line f basis iota d hiota hd8 p hp hodd
  let eT := MonoidHom.ofInjective (torus_injective f basis iota d hiota)
  let tau : MulAut (torusMap f basis iota d).range := eT.symm.trans (sigma.trans eT)
  have hfield (t : (torusMap f basis iota d).range) :
      (tau t : A) = h * (t : A) * h⁻¹ := by
    obtain ⟨x, rfl⟩ := eT.surjective t
    change (eT (sigma (eT.symm (eT x))) : A) = h * (eT x : A) * h⁻¹
    rw [eT.symm_apply_apply]
    change torusMap f basis iota d (sigma x) = h * torusMap f basis iota d x * h⁻¹
    rw [ht, mul_assoc, mul_inv_cancel, mul_one]
  have hdis : Disjoint (coreMap f basis iota d).range (torusMap f basis iota d).range :=
    disjoint_iff.mpr (core_torus_disjoint f basis iota d hiota)
  obtain ⟨beta, hBF, hBC, hBT, hn, hinv⟩ := E7DiagonalProductCarrierR43.exists_product_line
    (coreMap f basis iota d).range (torusMap f basis iota d).range
    (core_torus_commute f basis iota d) hdis betaC h (fixes_core f basis iota d h hd hu)
    tau hfield
  refine ⟨hn, beta, hinv, hBF.trans hCF, ?_, ?_, ?_, betaM, ?_, hMF⟩
  · intro t
    exact hBT ⟨torusMap f basis iota d t, ⟨t,rfl⟩⟩
  · have he : (⟨coreMap f basis iota d (E7DiagonalPrimeLeviR44.generator d, 1),
        (show (coreMap f basis iota d).range ≤ base f basis iota d from le_sup_left) ⟨_,rfl⟩⟩ : base f basis iota d) =
        Subgroup.inclusion (show (coreMap f basis iota d).range ≤ base f basis iota d from le_sup_left) (eC (E7DiagonalPrimeLeviR44.generator d, 1)) :=
      Subtype.ext (heC _).symm
    rw [he]
    exact (hBC (eC (E7DiagonalPrimeLeviR44.generator d, 1))).trans hdv
  · have he : (⟨coreMap f basis iota d (1,
        E7DiagonalPrimeLeviR44.generator (Multiplicative.ofAdd (1 : k))),
        (show (coreMap f basis iota d).range ≤ base f basis iota d from le_sup_left) ⟨_,rfl⟩⟩ : base f basis iota d) =
        Subgroup.inclusion (show (coreMap f basis iota d).range ≤ base f basis iota d from le_sup_left) (eC (1,
          E7DiagonalPrimeLeviR44.generator (Multiplicative.ofAdd (1 : k)))) :=
      Subtype.ext (heC _).symm
    rw [he]
    exact (hBC (eC (1, E7DiagonalPrimeLeviR44.generator (Multiplicative.ofAdd (1 : k))))).trans huv
  · intro x
    obtain ⟨⟨t,a⟩, rfl⟩ := eM.surjective x
    have he : Subgroup.inclusion (lower_le_base f basis iota d) (eM (t,a)) =
        Subgroup.inclusion (show (coreMap f basis iota d).range ≤ base f basis iota d from le_sup_left) (eC a) *
          Subgroup.inclusion (show (torusMap f basis iota d).range ≤ base f basis iota d from le_sup_right) (eT t.val) := by
      apply Subtype.ext
      change (eM (t,a) : A) = (eC a : A) * (eT t.val : A)
      rw [heM, heC]
      exact fullMap_decompose f basis iota d t.val a
    rw [he, map_mul]
    exact (congrArg₂ (fun x y : ℂˣ => x * y) (hBC (eC a)) (hBT (eT t.val))).trans
      ((mul_one (betaC (eC a))).trans (hfactor t a).symm)

private theorem root_power (s r j : ℕ) (hs : 0 < s) :
    (complexRoot (8 * s) ^ j) ^ (s * r) = complexRoot 8 ^ (r * j) := by
  letI : NeZero s := ⟨hs.ne'⟩
  apply Units.ext
  exact congrArg (fun z : cyclotomicClosure => (z : ℂ))
    (CanonicalCyclicExtension.primitiveRoot_mul_power_relation 8 s r j)

/-- The literal B0 line extends to <B0,h> with the manuscript's chosen
root value and the SAME beta on M. The power compatibility is derived. -/
theorem original_normalized_lower (hiota : Function.Injective iota)
    (hd8 : orderOf d = 8) (p : ℕ) [CharP k p] (hp : p.Prime) (hodd : Odd p)
    (D : Subgroup A) [D.Normal] (hBD : base f basis iota d ≤ D)
    (h : A)
    (hd : Commute h (coreMap f basis iota d (E7DiagonalPrimeLeviR44.generator d, 1)))
    (hu : Commute h (coreMap f basis iota d (1,
      E7DiagonalPrimeLeviR44.generator (Multiplicative.ofAdd (1 : k)))))
    (sigma : MulAut kˣ)
    (ht : ∀ t, h * torusMap f basis iota d t = torusMap f basis iota d (sigma t) * h)
    (s r j : ℕ) (hs : 0 < s) (hperiod : CyclicNormCarrier.period D h = s * r)
    (hpower : h ^ (s * r) =
      coreMap f basis iota d (E7DiagonalPrimeLeviR44.generator d, 1) ^ (r * j)) :
    CyclicNormCarrier.carrier (base f basis iota d) h ⊓ D = base f basis iota d ∧
    ∃ betaM : (lowerMap f basis iota d).range →* ℂˣ,
      characterField (fun x => (betaM x : ℂ)) = cyclotomicField (8 * p) ∧
      ∃ Y : CyclicNormCarrier.carrier (base f basis iota d) h →* ℂˣ,
        (∀ x, Y (Subgroup.inclusion
          ((lower_le_base f basis iota d).trans (CyclicNormCarrier.le_carrier _ _)) x) = betaM x) ∧
        Y (CyclicNormCarrier.generator (base f basis iota d) h) = complexRoot (8 * s) ^ j ∧
        (∀ t, Y ⟨torusMap f basis iota d t,
          CyclicNormCarrier.le_carrier _ _ ((show (torusMap f basis iota d).range ≤ base f basis iota d from le_sup_right) ⟨t,rfl⟩)⟩ = 1) := by
  obtain ⟨hn, beta, hinv, _hBF, hBT, hdv, _huv, betaM, hBM, hMF⟩ :=
    original_base_line f basis iota d hiota hd8 p hp hodd h hd hu sigma ht
  let gB : base f basis iota d :=
    ⟨coreMap f basis iota d (E7DiagonalPrimeLeviR44.generator d, 1), (show (coreMap f basis iota d).range ≤ base f basis iota d from le_sup_left) ⟨_,rfl⟩⟩
  have hpB : h ^ CyclicNormCarrier.period D h ∈ base f basis iota d := by
    rw [hperiod, hpower]
    exact (base f basis iota d).pow_mem gB.property (r*j)
  have hval : (complexRoot (8*s)^j) ^ CyclicNormCarrier.period D h =
      beta ⟨h ^ CyclicNormCarrier.period D h, hpB⟩ := by
    have he : (⟨h ^ CyclicNormCarrier.period D h,hpB⟩ : base f basis iota d) =
        gB ^ (r*j) := by
      apply Subtype.ext
      change h ^ CyclicNormCarrier.period D h = _
      rw [hperiod, hpower]
      rfl
    rw [he, map_pow, show beta gB = complexRoot 8 from hdv, hperiod]
    exact root_power s r j hs
  obtain ⟨hinter,Y,hYB,hYh⟩ := E7DiagonalNormalizedCarrierLineR38.exists_line
    D (base f basis iota d) h hBD hn hpB beta (complexRoot (8*s)^j) hinv hval
  refine ⟨hinter,betaM,hMF,Y,?_,hYh,?_⟩
  · intro x
    exact (hYB (Subgroup.inclusion (lower_le_base f basis iota d) x)).trans (hBM x)
  · intro t
    exact (hYB ⟨torusMap f basis iota d t, (show (torusMap f basis iota d).range ≤ base f basis iota d from le_sup_right) ⟨t,rfl⟩⟩).trans (hBT t)

end Feit.HigherBSingletonNormalizedLowerR54
