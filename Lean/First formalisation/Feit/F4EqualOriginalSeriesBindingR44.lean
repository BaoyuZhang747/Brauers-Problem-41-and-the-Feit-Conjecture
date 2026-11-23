import Feit.F4EqualOriginalConclusionR35
import Feit.F4OriginalGammaSeriesBindingR44

/-! The three original equal-label F4 conclusions from actual series data.
The unchanged original chi is selected through its full canonical Jordan
bijection, and the equality of its two original partition labels. Positive
paired-isotypy covariance and torus inversion supply the old swap/inverter
inputs through checked original deductions. The precise original normal-only
cohomology comparisons, torus and coefficient data of R35 are retained.
No extension, chosen diagonal-character identity or matched relation is a
source field; the conclusion uses the literal full automorphism group. -/
noncomputable section
open scoped Classical BigOperators
set_option Elab.async false
namespace Feit.F4EqualOriginalSeriesBindingR44
open EndomorphismFixedPeriodR11 CyclicAutomorphismAmbient
open ClassicalCompactSupportInterfaceR8 IsotypicStabilizerTraceR2
open CharacterExtensions F4EqualOriginalPeriodR34
open LangFixedTransporterR3 G2IsolatedRationalInversionR30

variable {X : Type} [Group X] (sigma : X →* X) (f : ℕ) (hf : 0 < f)
  [Fintype (fixed sigma (2 * f))]

local notation "hr" => Nat.mul_pos (by decide : 0 < (2 : ℕ)) hf
local notation "S" => fixed sigma (2 * f)
local notation "gamma" => automorphism sigma (2 * f) hr
local notation "A0" => Ambient gamma
local notation "N" => normal gamma
local notation "E0" => Subgroup.zpowers (generator gamma ^ threePart f)
local notation "E3" => Subgroup.zpowers (generator gamma ^ (2 * cofactor f))
local notation "B0" => quotientPreimage N E0
local notation "N0" => Subgroup.subgroupOf N B0
local notation "K3" => cyclotomicField 3
local notation "normalTrace" chi => CharacterExtensions.normalCharacter N
  (CyclicAutomorphismAmbient.normalCharacter gamma chi) B0 (le_quotientPreimage N E0)

local instance torusFintype {H : Type} [Group H] [Finite H] (T : Subgroup H) :
    Fintype T := Fintype.ofFinite T

open G2IsolatedFieldParameterR30

theorem original_equal_conclusions_from_series
    (A : G2OriginalPrincipalInterfacesR28.AutomorphismRecognition sigma f hr)
    {D : Type} [Group D] (q : ℕ) (hq : 2 ≤ q) (F : MulAut D)
    (s : fixedSubgroup F) (hs : orderOf s = 3)
    (degree : Fin 3 → ℕ)
    (hshape : degree = G2SplitJordanRationalityR31.splitDegree q ∨
      degree = G2IsolatedJordanAdapterR30.unitaryDegree q)
    (J : F4IsolatedJordanAdapterR34.JordanSource s (gamma ^ 2) 3
      (fun p : Fin 3 × Fin 3 => (degree p.1, degree p.2)))
    (T0 : Subgroup D) (n : D)
    (hn : ∀ z : T0, n * (z : D) * n⁻¹ = (z : D)⁻¹)
    (g : D) (hg : g * (s : D) * g⁻¹ ∈ T0)
    (hLang : Function.Surjective (lang (centralizerFrobenius F s)))
    (delta : MulAut D) (hcomm : ∀ x, F (delta x) = delta (F x))
    (geometric : D) (hgeometric : geometric * (s : D) * geometric⁻¹ = delta (s : D))
    (gammaLabel : Equiv.Perm (Fin 3 × Fin 3))
    (hdegree : ∀ z, (degree (gammaLabel z).1,degree (gammaLabel z).2) =
      (degree z.2,degree z.1))
    (hcovariance : ∀ z x, J.character s z x =
      J.character (fieldParameter F delta hcomm s) (gammaLabel z) ((gamma).symm x))
    (series : Set (Irr S)) (jordan : (Fin 3 × Fin 3) ≃ series)
    (htrace : ∀ z x, (jordan z).val x = J.character s z x)
    (chi : Irr S) (hchi : chi ∈ series)
    (hequal : (jordan.symm ⟨chi,hchi⟩).1 = (jordan.symm ⟨chi,hchi⟩).2)
    {k : Type} [Field k] [IsAlgClosed k] [CharP k 2]
    (C : PublishedCompactSupport k 2) (Y Yvarying : Geometry k)
    (ell : CoefficientPrime 2) {H : Type} [Group H] [Finite H]
    (action : H →* CategoryTheory.Aut Y.obj)
    (T : Subgroup H) (eta : Irr T)
    (hetaDegree : eta.degree = 1) (hetaField : eta.field ≤ K3)
    (j : B0 →* stabilizer T eta)
    (varyingAction : (N0 × T) →* CategoryTheory.Aut Yvarying.obj)
    (R : VirtualCharacter N0)
    (hBorel : ∀ n : N0,
      (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t *
        eulerTrace C Y ell action (inclusion T eta (j (n : B0)) * t⁻¹) =
      (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t *
        eulerTrace C Yvarying ell varyingAction (n, t⁻¹))
    (hTaylor : ∀ n : N0,
      (Nat.card T : ℂ)⁻¹ * ∑ t : T, eta t⁻¹ *
        eulerTrace C Yvarying ell varyingAction (n, t) = VirtualCharacter.character R n)
    (hInt : IntegerTraceInput C)
    {W : Type} [Group W] (e : W ≃* Equiv.Perm (Fin 3))
    (weyl : W) (hweyl : orderOf weyl = 3) (c d : Fin 3 → ℤ)
    (hc : ∑ i, (c i) ^ 2 =
      (Nat.card (Subgroup.centralizer ({weyl ^ cofactor f} : Set W)) : ℤ))
    (hd : ∑ i, (d i) ^ 2 =
      (Nat.card (Subgroup.centralizer ({(weyl⁻¹) ^ cofactor f} : Set W)) : ℤ))
    (ec ed epsilon : ℤ) (hec : ec ^ 2 = 1) (hed : ed ^ 2 = 1)
    (hepsilon : epsilon ^ 2 = 1)
    (hc0 : c 0 = 1) (hc2 : c 2 = ec) (hd0 : d 0 = 1) (hd2 : d 2 = ed)
    (hcomparison : ∀ a b : Fin 3,
      R (normalTrace (J.character s (a, b))) = epsilon * (c a * d b))
    (z12 : fixed sigma 1) (hz12 : orderOf z12 = 12)
    (hBA : BrauerRealisationInput A0)
    (hBH : ∀ U : Subgroup A0, BrauerRealisationInput U)
    (hBN0 : BrauerRealisationInput N0)
    (hBQ0 : BrauerRealisationInput (B0 ⧸ N0)) :
    Nat.card (Set.range (fun z : {v : Fin 3 × Fin 3 // v.1 = v.2} =>
      (jordan z.val).val)) = 3 ∧
    ∃ Z : Irr (MulAut S),
      (∀ x : S, Z (MulAut.conj x) = chi x) ∧ Z.field ≤ K3 ∧
      Nonempty (CyclotomicMatchedPairRealization S chi.realization ⊤) := by
  let idx := jordan.symm ⟨chi,hchi⟩
  let label := idx.1
  have hidx : idx = (label,label) := Prod.ext rfl hequal.symm
  have hchar : J.character s (label,label) = chi := by
    have hj := congrArg Subtype.val (jordan.apply_symm_apply ⟨chi,hchi⟩)
    have hi : J.character s idx = chi := by
      apply Irr.ext
      intro x
      exact (htrace idx x).symm.trans (congrArg (fun z : Irr S => z x) hj)
    simpa only [hidx] using hi
  have hswap := F4OriginalGammaSeriesBindingR44.original_gamma_swap
    q hq F delta hcomm s (gamma ^ 2) gamma degree hshape J
    geometric hgeometric hLang gammaLabel hdegree hcovariance
  have hw : (g⁻¹ * n * g) * (s : D) * (g⁻¹ * n * g)⁻¹ = (s : D)⁻¹ :=
    geometric_inverter T0 n hn (s : D) g hg
  obtain ⟨_,Z,hZ,hZfield,hmatched⟩ :=
    F4EqualOriginalConclusionR35.exists_original_equal_conclusions
      sigma f hf A q hq F s hs (gamma ^ 2) degree hshape J
      (g⁻¹ * n * g) hw hLang hswap label C Y Yvarying ell action T eta
      hetaDegree hetaField j varyingAction R hBorel hTaylor hInt e weyl hweyl
      c d hc hd ec ed epsilon hec hed hepsilon hc0 hc2 hd0 hd2 hcomparison
      z12 hz12 hBA hBH hBN0 hBQ0
  refine ⟨(F4OriginalGammaSeriesBindingR44.original_series_census series jordan).2.2,
    Z, ?_, hZfield, ?_⟩
  · simpa only [hchar] using hZ
  · simpa only [hchar] using hmatched

end Feit.F4EqualOriginalSeriesBindingR44
