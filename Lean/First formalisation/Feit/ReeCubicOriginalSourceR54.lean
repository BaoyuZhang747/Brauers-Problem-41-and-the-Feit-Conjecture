import Feit.ReeCubicRawUpperCoreR54
import Feit.ReeCubicDiagnosticModelsR54

/-! The original two cubic Ree characters, on one fixed group and one
chosen sixth-root phase. The upper is derived from the raw signed local
families. Its actual change of generator and the same Lang lower are then
fed to the retained matcher. No extension, return or matched pair is an
input. Actual family classification and geometric input population remain
separate from this same-object native caller. -/
noncomputable section
set_option Elab.async false
namespace Feit.ReeCubicOriginalSourceR54
open NumberField IsDedekindDomain
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8

attribute [local instance] G2CoxeterLocalModelR29.completionCharZero
  G2CoxeterLocalModelR29.closureCharZero

variable (F L : Type) [Field F] [Fintype F] [Field L] [Algebra F L]
  [IsAlgClosed L] [CharP L 2]
  (G : Grp (Over (Spec (CommRingCat.of L)))) (sigma : End G)
  (r : ℕ) (hr : 0 < r) (hodd : Odd r)

local notation "s0" => pointEnd L sigma
local notation "S" => fixed s0 r
local notation "gamma" => automorphism s0 r hr
local notation "phi" => gamma ^ 2

variable [Fintype (fixed (pointEnd L sigma) r)] [Nontrivial (fixed (pointEnd L sigma) r)]
  (A : G2OriginalIsolatedOddR29.FieldRecognition ((automorphism (pointEnd L sigma) r hr) ^ 2) r)
  (chi : Irr (fixed (pointEnd L sigma) r)) (hchi : chi.field = K3) (hinv : ∀ s, chi (((automorphism (pointEnd L sigma) r hr) ^ 2) s) = chi s)
  (zeta : K3ˣ) (hzeta : IsPrimitiveRoot zeta 3) (e : ℕ) (he : e = 1 ∨ e = 2)

include hodd A in
private theorem odd_order : Odd (orderOf phi) := by simpa only [A.order] using hodd

local notation "a0" => alpha r hr zeta hzeta e he
local notation "ho" => odd_order L G sigma r hr hodd A
local notation "FA" => ReeCuspidalOddGlobalR37.finiteAmbient phi K3 hK3 ho a0
local notation "E" => ReeCuspidalOddGlobalR37.coefficientField phi K3 hK3 ho a0
local notation "Base" => ReeCuspidalOddGlobalR37.baseField phi K3 hK3 ho a0
local notation "Places" => ReeCuspidalOddGlobalR37.Places phi K3 hK3 ho a0
local notation "iK" => ReeCuspidalOddGlobalR37.localBaseEmbedding phi K3 hK3 ho a0
local notation "HL" => CyclicLiftQuotientR14.carrier phi (⊤ : Subgroup S) 1
local notation "NL" => Subgroup.subgroupOf (CyclicLiftGeometryR14.lower phi (⊤ : Subgroup S)) HL

namespace Internal

set_option maxHeartbeats 200000 in
/-- Specialize the accepted abstract upper composition with its dependent
raw tail inferred directly, avoiding a duplicated expanded completed-field
telescope. This internal definition contains no desired output premise. -/
def raw_upper_returns
    (q0 : K3ˣ) (hq0 : (q0 : K3) = (2 : K3) ^ r)
    (models : ReeCuspidalOddGlobalR37.Models phi K3 hK3 ho a0) :=
  ReeCubicDiagnosticModelsR54.partial_specialization
    L G sigma r hr hodd A chi hchi hinv zeta hzeta e he q0 hq0 models

include hodd A hchi hinv in
/-- Internal opaque cut: use that very upper in the literal generator
transport and same Lang lower. Its premises are derived by the public caller. -/
theorem relation_from_same_upper
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (z : fixed s0 1) (hz : orderOf z = 3)
    (Z : Irr (Ambient phi))
    (hZ : ∀ s, Z (SemidirectProduct.inl s) = chi s)
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T)
    (hreturns0 : ∀ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure K3 tau →
      ∃ line : Ambient phi ⧸ normal phi →* ℂˣ,
        Irr.galoisConjugate (hBrauer _) tau Z =
          Z.twist (line.comp (QuotientGroup.mk' (normal phi))) ∧
        (line (generator phi) : ℂ) =
          ((tau (a0 : cyclotomicClosure) / a0 : cyclotomicClosure) : ℂ))
 :
    ∃ P : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Nat.card (P.normal ⊓ P.lower : Subgroup P.ambient) = 3 ∧
      IsCyclic (P.normal ⊓ P.lower : Subgroup P.ambient) ∧
      P.pair.alpha.degree = 1 ∧ Function.Injective P.pair.alpha.character ∧
      P.pair.alpha.field = chi.field := by
  classical
  have halpha := alpha_spec r hr zeta hzeta e he
  have hg : gamma ^ r = 1 := automorphism_power s0 r hr
  obtain ⟨v, heven, hv, hbeta, hbetaR⟩ :=
    ReeCubicPhaseR37.same_gamma_and_phase r hr hodd gamma hg a0 halpha.1
  obtain ⟨changeGenerator, hnormal, hgenerator, Zgamma, hZgamma, hZn, hreturnGamma⟩ :=
    ReeCubicGeneratorTransportR37.same_upper_returns gamma v hv K3 chi Z hZ a0
      (hBrauer _) (hBrauer _) hreturns0
  have hgorder : orderOf gamma = r := Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one hg)
    (by simpa only [A.order] using (orderOf_pow_dvd (x := gamma) 2))
  let Agamma : G2OriginalIsolatedOddR29.FieldRecognition gamma r := {
    order := hgorder
    equivalence := changeGenerator.trans A.equivalence
    normal_value := by intro s; rw [MulEquiv.trans_apply, hnormal, A.normal_value]
    generator_value := by
      change A.equivalence (changeGenerator (SemidirectProduct.inr (generatorAut gamma))) = gamma
      rw [hgenerator, map_pow]
      change A.equivalence (CyclicAutomorphismRepresentationR14.generatorElement phi) ^ v = gamma
      rw [A.generator_value]
      exact hv }
  have hinvGamma : ∀ s, chi (gamma s) = chi s := by
    intro s
    rw [← hv]
    exact character_zpowers_invariant phi chi hinv
      ⟨phi ^ v, Subgroup.npow_mem_zpowers phi v⟩ s
  let L0 : Subgroup (base L ⟶ G.X) := Subgroup.zpowers (z : base L ⟶ G.X)
  have hcard : Nat.card L0 = 3 := by
    change Nat.card (Subgroup.zpowers (z : base L ⟶ G.X)) = 3
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz]
  letI : Finite L0 := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  letI : IsCyclic L0 := inferInstanceAs (IsCyclic (Subgroup.zpowers (z : base L ⟶ G.X)))
  have hL0 : ∀ l : L0, s0 l.val = l.val := by
    intro l
    have hzfix : s0 (z : base L ⟶ G.X) = z := by
      simpa only [mem_fixed, Function.iterate_one] using z.property
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp l.property
    rw [← hk, map_zpow, hzfix]
  let n : L0 := ⟨(z : base L ⟶ G.X)⁻¹,
    (Subgroup.zpowers (z : base L ⟶ G.X)).inv_mem (Subgroup.mem_zpowers _)⟩
  have hnorder : orderOf n = 3 := by
    rw [← Subgroup.orderOf_coe]
    change orderOf ((z : base L ⟶ G.X)⁻¹) = 3
    rw [orderOf_inv, Subgroup.orderOf_coe, hz]
  have hngen : ∀ x : L0, x ∈ Subgroup.zpowers n := by
    intro x
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.property
    refine Subgroup.mem_zpowers_iff.mpr ⟨-k, ?_⟩
    apply Subtype.ext
    change ((z : base L ⟶ G.X)⁻¹) ^ (-k) = (x : base L ⟶ G.X)
    rw [inv_zpow, zpow_neg, inv_inv]
    exact hk
  let beta : cyclotomicClosureˣ := a0 ^ v
  let zetaLower : ℂˣ := Units.map cyclotomicClosure.subtype.toMonoidHom (beta ^ r)
  have hprimitive : IsPrimitiveRoot (zetaLower : ℂ) 3 :=
    (IsPrimitiveRoot.coe_units_iff.mpr hbetaR).map_of_injective
      (f := cyclotomicClosure.subtype) Subtype.val_injective
  obtain ⟨lambda, hlambda, hvalue, hfield⟩ :=
    ReeCubicPhaseR37.prescribed_three_line n hngen hnorder zetaLower hprimitive
  obtain ⟨a, ha⟩ := FiniteModelLangGeneralWitnessR11.exists_lang_witness
    F L G sigma hLang hDomain r hr n.val
  have hbetaPower : (((beta : cyclotomicClosure) : ℂ) ^ r) = (lambda n : ℂ) := by
    rw [hvalue]
    change (((beta : cyclotomicClosure) : ℂ) ^ r) = ((beta : cyclotomicClosure) ^ r : ℂ)
    exact (map_pow cyclotomicClosure.subtype (beta : cyclotomicClosure) r).symm
  obtain ⟨Y, ⟨hY, hYbeta⟩, _⟩ :=
    (LangCarrierSourceR11.source_carrier s0 r hr L0 hL0 n a ha hgorder
      lambda ((beta : cyclotomicClosure) : ℂ) hbetaPower).2
  have hfaith : Function.Injective (CyclicLiftSourceTransportR14.action gamma) := by
    rw [G2OriginalIsolatedOddR29.action_eq gamma r Agamma]
    exact Agamma.equivalence.injective
  obtain ⟨P, hPa⟩ := OrdinaryFieldMatchedPairR33.matched_of_same_upper
    s0 r hr L0 hL0 n a ha hgorder hfaith chi Zgamma hZn lambda hlambda beta
    Y hY hYbeta (by rw [hcard]; decide) (hBrauer _) (hBrauer _)
    (by intro tau htau; rw [hcard] at htau; exact hreturnGamma tau htau)
  let lowerEquiv := (FieldCyclicTwelveLowerR32.intersectionEquiv
    s0 r hr L0 hL0 n a ha hgorder).trans
      (FieldCyclicTwelveLowerR32.lowerEquiv s0 r hr L0 hL0 n a ha).symm
  have haction := (G2OriginalIsolatedOddR29.action_image gamma r Agamma).trans
    (G2OriginalIsolatedOddR29.stabilizer_eq_top gamma r Agamma chi hinvGamma).symm
  let W : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi) := {
    ambient := Ambient gamma
    normal := normal gamma
    lower := FieldCyclicTwelveLowerR32.carrier s0 r hr L0 hL0 n a ha
    normalEquiv := (normalEquiv gamma).symm
    actionGroup := conjugationImage (normal gamma)
    pair := P
    action_image := haction }
  refine ⟨W, (Nat.card_congr lowerEquiv.toEquiv).trans hcard,
    lowerEquiv.isCyclic.mpr inferInstance, ?_, ?_, ?_⟩
  · change P.alpha.degree = 1
    rw [hPa]
    rfl
  · change Function.Injective P.alpha.character
    rw [hPa]
    exact OrdinaryFieldMatchedPairR33.lowerCharacter_injective
      s0 r hr L0 hL0 n a ha hgorder lambda hlambda
  · change P.alpha.field = chi.field
    rw [hPa, FieldCyclicTwelveLowerR32.lowerCharacter_field
      s0 r hr L0 hL0 n a ha hgorder lambda hlambda, hcard, hchi]

end Internal

include hchi hinv in
/-- The raw local families and exact original geometry construct the full
relation, with the same faithful C3 lower character and its exact field.
The two dependent families are explicit parameters, not conclusion fields. -/
theorem original_cubic_relation
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomain : FiniteModelSteinbergR11.Domain F L G sigma)
    (z : fixed s0 1) (hz : orderOf z = 3)
    (q0 : K3ˣ) (hq0 : (q0 : K3) = (2 : K3) ^ r)
    (models : ReeCuspidalOddGlobalR37.Models phi K3 hK3 ho a0)
    (D : ∀ v : Places, ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      CuspidalSignedFrobeniusFamilyR29.Data (v.adicCompletion Base) S phi r
        (Units.map (iK v).toMonoidHom (omega zeta e))
        (Units.map (iK v).toMonoidHom q0)
        (CuspidalWholeCarrierLocalR33.localValues K3 (iK v) chi hchi.le))
    (hcompare : ∀ (v : Places), ¬v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) →
      ∀ (j : cyclotomicClosure →ₐ[ℚ] (models v).closure),
      (∀ x : E, j (IntermediateField.inclusion (FA).toAmbient.field_le_closure x) =
        (models v).coefficientEmbedding x) →
      CyclotomicVirtualTraceComparisonInputR29.Input HL (models v).closure j)
    (hBrauer : ∀ (T : Type) [Group T] [Finite T], BrauerRealisationInput T) :
    ∃ P : CyclotomicMatchedPairRealization S chi.realization (characterStabilizer chi),
      Nat.card (P.normal ⊓ P.lower : Subgroup P.ambient) = 3 ∧
      IsCyclic (P.normal ⊓ P.lower : Subgroup P.ambient) ∧
      P.pair.alpha.degree = 1 ∧ Function.Injective P.pair.alpha.character ∧
      P.pair.alpha.field = chi.field := by
  obtain ⟨Z, hZ, hreturns⟩ := Internal.raw_upper_returns
      (L := L) (G := G) (sigma := sigma) (r := r) (hr := hr)
      (hodd := hodd) (A := A) (chi := chi) (hchi := hchi) (hinv := hinv)
      (zeta := zeta) (hzeta := hzeta) (e := e) (he := he)
      q0 hq0 models D hcompare hBrauer
  exact Internal.relation_from_same_upper (F := F)
      (L := L) (G := G) (sigma := sigma) (r := r) (hr := hr)
      (hodd := hodd) (A := A) (chi := chi) (hchi := hchi) (hinv := hinv)
      (zeta := zeta) (hzeta := hzeta) (e := e) (he := he)
      hLang hDomain z hz Z hZ hBrauer hreturns

end Feit.ReeCubicOriginalSourceR54
