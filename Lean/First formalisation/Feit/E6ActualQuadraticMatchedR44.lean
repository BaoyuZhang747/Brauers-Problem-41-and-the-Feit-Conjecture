import Feit.E6ActualInvolutionFieldsR44
import Feit.E6LiteralNormalRestrictionR44
import Feit.E6SplitCyclotomicMatchedR44

/-! The original split E6 quadratic branch, with the native Hecke upper,
literal S.map(inl), constructed cyclotomic lower and original covering-group
actor map. The raw lower data contain only structural generator equations;
there is no upper/lower extension, field bound or matched-pair input.
Original Carter/Geck, GM, cyclic subgroup and natural actor applicability
remain precise source obligations. The matched realization is built using
the same upper internally; no public equality of differing matrix carriers
is asserted. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct IsMulCommutative
namespace Feit.E6ActualQuadraticMatchedR44
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open E6SplitGraphFieldRangeR43 E6OriginalConstituentCharacterR44
open E6InvolutionCoefficientChoiceR44 E6OriginalSeriesExhaustionR44
open E6AllOriginalInvolutionFieldsR44 E6OriginalIrrSeriesExhaustionR44
open E6InvolutionGaussFieldR44 E6LiteralNormalRestrictionR44 CyclicNormCarrier
open CentralInflationGeometryR11 CentralInflationTransportR34
attribute [local instance] E6AllOriginalInvolutionFieldsR44.sourceRangeGroup
  E6AllOriginalInvolutionFieldsR44.sourceRangeModule
  E6AllOriginalInvolutionFieldsR44.sourceRangeDimension
  E6OriginalConstituentCharacterR44.ambientFinite

/-- Source-shaped subgroup data, with no extension or field conclusions. -/
structure LowerSource {A : Type} [Group A] (S D D0 : Subgroup A)
    [S.Normal] [D.Normal] [D0.Normal] (gamma phi : A) (p f : ℕ) where
  Delta : Subgroup A
  delta_commutative : IsMulCommutative Delta
  a0 : A
  lower_positive : 0 < lowerPeriod p
  generator_order : orderOf a0 = lowerPeriod p
  diagonal_cover : S ⊔ Delta = D
  graph_cover : D ⊔ Subgroup.zpowers gamma = D0
  generator_mem : a0 ∈ S
  commute : ∀ l : Subgroup.zpowers a0, ∀ d : Delta, Commute (l : A) (d : A)
  disjoint : Subgroup.zpowers a0 ⊓ Delta = ⊥
  graph_centralizes : gamma ∈ Subgroup.centralizer (Subgroup.zpowers a0 : Set A)
  graph_normalizes : gamma ∈ Subgroup.normalizer (Delta : Set A)
  field_centralizes : phi ∈ Subgroup.centralizer (Subgroup.zpowers a0 : Set A)
  field_normalizes : phi ∈ Subgroup.normalizer (Delta : Set A)
  actors_commute : Commute gamma phi
  graph_square : gamma ^ 2 = 1
  field_power : phi ^ f = 1
  graph_period : period D gamma = 2
  field_period : period D0 phi = f
  field_generates : Subgroup.zpowers (QuotientGroup.mk' D0 phi) = ⊤
  noncommutative : ¬ IsMulCommutative S

private theorem attach_native_upper {G T N : Type} [Group G] [Group T]
    [Group N] [Finite N] (a : T →* MulAut G) [Finite (G ⋊[a] T)]
    (S : Subgroup G) [(embedded a S).Normal]
    (D D0 : Subgroup (G ⋊[a] T)) [D.Normal] [D0.Normal]
    (graph field : G ⋊[a] T) (p f q : ℕ) [NeZero p] (hqp : q = p ^ f)
    (L : LowerSource (embedded a S) D D0 graph field p f)
    (heval : let b : ℂ := (2 : ℂ)⁻¹ * ((Finset.Icc 1 (p - 1)).sum
        (fun j => ((CanonicalCyclicExtension.primitiveRoot p : cyclotomicClosure) : ℂ) ^ (j ^ 2)))
      2 * b + 1 = (Real.sqrt p : ℂ) ∨ 2 * b + 1 = Complex.I * (Real.sqrt p : ℂ))
    (mu : PartitionJordanStringsR3.PartitionOf 6) (u : G → ℂ)
    (model : (G ⋊[a] T) → ℂ)
    (hupper : ∃ rho : OrdinaryIrreducibleCharacter S,
      rho.character = u ∘ S.subtype ∧
      ∃ Xi : OrdinaryIrreducibleCharacter (G ⋊[a] T),
        (∀ g, Xi.character (SemidirectProduct.inl g) = u g) ∧
        (∀ x : S, Xi.character (SemidirectProduct.inl (x : G)) = rho.character x) ∧
        Xi.field ≤ coefficientField q mu ∧ Xi.character = model)
    (C : Subgroup (MulAut N)) (hC : ∀ n : N, MulAut.conj n ∈ C)
    (e : (G ⋊[a] T) ≃* C)
    (hS : (embedded a S).map e.toMonoidHom = innerSubgroup C hC)
    (pi : N →* S)
    (hnatural : ∀ n, e.symm (innerMap C hC n) = SemidirectProduct.inl ((pi n : S) : G))
    (chiN : OrdinaryIrreducibleCharacter N) (hchiN : ∀ n, chiN.character n = u (pi n))
    (hA : BrauerRealisationInput (G ⋊[a] T)) (hCC : BrauerRealisationInput C)
    (hSub : ∀ U : Subgroup (G ⋊[a] T), BrauerRealisationInput U)
    (hCSub : ∀ U : Subgroup C, BrauerRealisationInput U) :
    ∃ P : CyclotomicMatchedPairRealization N chiN C,
      P.pair.alpha.field = lowerField p ∧ P.pair.alpha.degree = 1 := by
  obtain ⟨rho, hrho, Xi, hXi, hXrho, hXfield, hmodel⟩ := hupper
  letI := L.delta_commutative
  let X := Irr.ofOrdinary Xi
  have hfield : X.field ≤ coefficientField (p ^ f) mu := by
    change Xi.field ≤ coefficientField (p ^ f) mu
    simpa only [← hqp] using hXfield
  have hinner (n : N) : X (e.symm (innerMap C hC n)) = chiN.character n := by
    change Xi.character (e.symm (innerMap C hC n)) = chiN.character n
    rw [hnatural]
    exact (hXi (pi n)).trans (hchiN n).symm
  exact E6SplitCyclotomicMatchedR44.same_upper_matched
    (embedded a S) D D0 L.Delta L.a0 graph field p f L.lower_positive L.generator_order
    L.diagonal_cover L.graph_cover L.generator_mem L.commute L.disjoint
    L.graph_centralizes L.graph_normalizes L.field_centralizes L.field_normalizes
    L.actors_commute L.graph_square L.field_power L.graph_period L.field_period
    L.field_generates L.noncommutative heval mu X hfield (normalCharacter a S rho)
    (upper_restriction_character a S X rho hXrho) C hC e hS chiN hinner hA hCC hSub hCSub

variable (qNat : ℕ) (hqNat : 1 < qNat) {G : Type} [Group G] [Finite G]
  (B : Subgroup G) [Fintype B] (gamma eta : MulAut G) (gammaB etaB : MulAut B)
  (hGB : ∀ b : B, gamma (b : G) = (gammaB b : G))
  (hEB : ∀ b : B, eta (b : G) = (etaB b : G)) (thetaOriginal : B →* ℚˣ)
  (I J W Tab : Label → Type*) [∀ l, Fintype (I l)] [∀ l, DecidableEq (I l)]
  (n : ∀ l, I l → Type*) [∀ l i, Fintype (n l i)] [∀ l i, DecidableEq (n l i)]
  [∀ l, AddCommGroup (W l)] [∀ l, Module (coefficientField qNat l.1) (W l)]
  (D : ∀ l : Label, RawSource (coefficientField qNat l.1) l.1 (qNat : coefficientField qNat l.1)
    (J := J l) (W := W l) (Tab := Tab l) B gamma eta gammaB etaB thetaOriginal (n l))
  (f : ℕ) [NeZero f] (hgamma : gamma ^ 2 = 1) (heta : eta ^ f = 1)
  (hge : Commute gamma eta)
  (series : Finset (Irr G))
  (constituent : Label → OrdinaryIrreducibleCharacter G)
  (hin : ∀ l, Irr.ofOrdinary (constituent l) ∈ series) (hdistinct : Function.Injective (fun l => Irr.ofOrdinary (constituent l)))
  (hseries : series.card = 22)
  (hchi : ∀ l, (constituent l).character =
    (IntegralReduction.baseChange (O := coefficientField qNat l.1) (k := ℂ)
      (sourceNormal qNat l.1 B gamma eta gammaB etaB thetaOriginal (n l) (D l))).character)

variable {H : Type} [Group H] (S : Subgroup G) [S.Normal]
  [IsMulCommutative (G ⧸ S)] (s : H) (hs : orderOf s = 2)
  (rationalSeries : H → Set (Irr G))
  (hpartition : ∀ t u, ¬ IsConj t u → Disjoint (rationalSeries t) (rationalSeries u))
  (z : (G ⧸ S →* ℂˣ) → H)
  (hz : ∀ ell, ell ≠ 1 → orderOf (z ell) = 3)
  (hcentral : ∀ ell, ell ≠ 1 → z ell ∈ Subgroup.center H)
  (htwist : ∀ ell, ell ≠ 1 → ∀ chi ∈ rationalSeries s,
    chi.twist (ell.comp (QuotientGroup.mk' S)) ∈ rationalSeries (s * z ell))
  (hmember : ∀ chi ∈ series, chi ∈ rationalSeries s)


variable {N : Type} [Group N] [Finite N]

include hqNat hGB hEB hchi hmember hs hpartition hz hcentral htwist in
/-- Every selected original quadratic character has the constructed matched
lower pair. The upper is derived from the same original primitive range. -/
theorem actual_quadratic_matched (chi : {chi // chi ∈ series})
    (p : ℕ) [NeZero p] (hqp : qNat = p ^ f)
    (hodd : E6InvolutionPartitionExponentsR43.partitionExponent
      (actualLabel series constituent hin hdistinct hseries chi).1 % 2 = 1)
    [(embedded (productHom 2 f gamma eta hgamma heta hge) S).Normal]
    [((SemidirectProduct.inl : G →* Ambient gamma eta f hgamma heta hge).range).Normal]
    (D0 : Subgroup (Ambient gamma eta f hgamma heta hge)) [D0.Normal]
    (L : LowerSource (embedded (productHom 2 f gamma eta hgamma heta hge) S)
      (SemidirectProduct.inl : G →* Ambient gamma eta f hgamma heta hge).range D0
      (SemidirectProduct.inr (Multiplicative.ofAdd 1, 1))
      (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) p f)
    (heval : let b : ℂ := (2 : ℂ)⁻¹ * ((Finset.Icc 1 (p - 1)).sum
        (fun j => ((CanonicalCyclicExtension.primitiveRoot p : cyclotomicClosure) : ℂ) ^ (j ^ 2)))
      2 * b + 1 = (Real.sqrt p : ℂ) ∨ 2 * b + 1 = Complex.I * (Real.sqrt p : ℂ))
    (C : Subgroup (MulAut N)) (hC : ∀ n : N, MulAut.conj n ∈ C)
    (e : Ambient gamma eta f hgamma heta hge ≃* C)
    (hS : (embedded (productHom 2 f gamma eta hgamma heta hge) S).map e.toMonoidHom =
      innerSubgroup C hC)
    (pi : N →* S)
    (hnatural : ∀ n, e.symm (innerMap C hC n) = SemidirectProduct.inl ((pi n : S) : G))
    (chiN : OrdinaryIrreducibleCharacter N)
    (hchiN : ∀ n, chiN.character n = chi.val (pi n))
    (hA : BrauerRealisationInput (Ambient gamma eta f hgamma heta hge))
    (hCC : BrauerRealisationInput C)
    (hSub : ∀ U : Subgroup (Ambient gamma eta f hgamma heta hge), BrauerRealisationInput U)
    (hCSub : ∀ U : Subgroup C, BrauerRealisationInput U) :
    ∃ P : CyclotomicMatchedPairRealization N chiN C,
      P.pair.alpha.field = lowerField p ∧ P.pair.alpha.degree = 1 := by
  exact attach_native_upper (productHom 2 f gamma eta hgamma heta hge) S
    (SemidirectProduct.inl : G →* Ambient gamma eta f hgamma heta hge).range D0
    (SemidirectProduct.inr (Multiplicative.ofAdd 1, 1))
    (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) p f qNat hqp L heval
    (actualLabel series constituent hin hdistinct hseries chi).1 (chi.val : G → ℂ) _
    (E6ActualInvolutionFieldsR44.actual_restricted_afforded qNat hqNat B gamma eta gammaB etaB
      hGB hEB thetaOriginal I J W Tab n D f hgamma heta hge series constituent hin hdistinct
      hseries hchi S s hs rationalSeries hpartition z hz hcentral htwist hmember chi)
    C hC e hS pi hnatural chiN hchiN hA hCC hSub hCSub

end Feit.E6ActualQuadraticMatchedR44
