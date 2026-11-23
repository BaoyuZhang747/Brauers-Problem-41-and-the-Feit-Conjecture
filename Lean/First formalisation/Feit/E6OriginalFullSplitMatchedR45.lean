import Feit.E6ActualQuadraticMatchedR44
import Feit.E6SameUpperFullActorR44
import Feit.E6RationalBorelMatchedR44

/-! The original split involution conclusion at the full character stabilizer.
One native upper Xi is selected on the SAME original primitive range. Its
restriction derives the full natural actor, then the rational or cyclotomic
lower construction is attached to that same Xi. No upper extension, field
bound, desired actor equivalence or matched-pair conclusion is an input.
Precise original Hecke/GM, natural lift and cyclic structural applications
remain explicit; no twisted case or minimal-field claim is made. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct IsMulCommutative
namespace Feit.E6OriginalFullSplitMatchedR45
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open E6SplitGraphFieldRangeR43 E6OriginalConstituentCharacterR44
open E6InvolutionCoefficientChoiceR44 E6OriginalSeriesExhaustionR44
open E6AllOriginalInvolutionFieldsR44 E6OriginalIrrSeriesExhaustionR44
open E6InvolutionGaussFieldR44 E6LiteralNormalRestrictionR44 CyclicNormCarrier
open E6ActualQuadraticMatchedR44 E6OriginalBorelAmbientR44
open CentralInflationGeometryR11 CentralInflationTransportR34
attribute [local instance] E6AllOriginalInvolutionFieldsR44.sourceRangeGroup
  E6AllOriginalInvolutionFieldsR44.sourceRangeModule
  E6AllOriginalInvolutionFieldsR44.sourceRangeDimension
  E6OriginalConstituentCharacterR44.ambientFinite

private theorem attach_same_upper_full_actor {G T N : Type} [Group G] [Group T]
    [Group N] [Finite N] [Group.IsPerfect N]
    (a : T →* MulAut G) [Finite (G ⋊[a] T)]
    (S B : Subgroup G) [(embedded a S).Normal]
    (hB : ∀ t b, b ∈ B → a t b ∈ B)
    (hcover : ∀ g : G, ∃ s ∈ S, ∃ b ∈ B, s * b = g) (hproper : S ⊓ B < S)
    (D D0 : Subgroup (G ⋊[a] T)) [D.Normal] [D0.Normal]
    (graph field : G ⋊[a] T) (p f q : ℕ) [NeZero p] (hqp : q = p ^ f)
    (L : LowerSource (embedded a S) D D0 graph field p f)
    (heval : let b : ℂ := (2 : ℂ)⁻¹ * ((Finset.Icc 1 (p - 1)).sum
        (fun k => ((CanonicalCyclicExtension.primitiveRoot p : cyclotomicClosure) : ℂ) ^ (k ^ 2)))
      2 * b + 1 = (Real.sqrt p : ℂ) ∨ 2 * b + 1 = Complex.I * (Real.sqrt p : ℂ))
    (mu : PartitionJordanStringsR3.PartitionOf 6) (u : G → ℂ)
    (model : (G ⋊[a] T) → ℂ)
    (hupper : ∃ rho : OrdinaryIrreducibleCharacter S,
      rho.character = u ∘ S.subtype ∧
      ∃ Xi : OrdinaryIrreducibleCharacter (G ⋊[a] T),
        (∀ g, Xi.character (SemidirectProduct.inl g) = u g) ∧
        (∀ x : S, Xi.character (SemidirectProduct.inl (x : G)) = rho.character x) ∧
        Xi.field ≤ coefficientField q mu ∧ Xi.character = model)
    (pi : N →* S) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (j : (G ⋊[a] T) →* MulAut S) (hj : Function.Injective j)
    (hjsurj : Function.Surjective j)
    (hconj : ∀ g x, SemidirectProduct.inl ((j g x : S) : G) =
      g * SemidirectProduct.inl (x : G) * g⁻¹)
    (lift : (G ⋊[a] T) →* MulAut N)
    (hlift : ∀ g n, pi (lift g n) = j g (pi n))
    (chiN : OrdinaryIrreducibleCharacter N) (hchiN : ∀ n, chiN.character n = u (pi n))
    (hA : BrauerRealisationInput (G ⋊[a] T))
    (hCC : BrauerRealisationInput chiN.automorphismStabilizer)
    (hSub : ∀ U : Subgroup (G ⋊[a] T), BrauerRealisationInput U)
    (hCSub : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
      P.pair.alpha.field =
        (if E6InvolutionPartitionExponentsR43.partitionExponent mu % 2 = 0
          then ⊥ else lowerField p) ∧ P.pair.alpha.degree = 1 := by
  classical
  obtain ⟨rho, hrho, Xi, hXi, hXrho, hXfield, hmodel⟩ := hupper
  let X := Irr.ofOrdinary Xi
  let i : S →* (G ⋊[a] T) := SemidirectProduct.inl.comp S.subtype
  have hi : Function.Injective i := SemidirectProduct.inl_injective.comp Subtype.val_injective
  have hrange : i.range = embedded a S := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact Subgroup.mem_map.mpr ⟨s, s.property, rfl⟩
    · intro hx
      obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.mp hx
      exact ⟨⟨s, hs⟩, rfl⟩
  have hinflate (n : N) : chiN.character n = rho.character (pi n) :=
    (hchiN n).trans (congrFun hrho (pi n)).symm
  have hC (n : N) : MulAut.conj n ∈ chiN.automorphismStabilizer :=
    chiN.inner_le_automorphismStabilizer ⟨n, rfl⟩
  obtain ⟨e, he, hSi, hinner⟩ := E6SameUpperFullActorR44.exists_full_actor
    pi hpi hker chiN rho hinflate i hi j hj hjsurj hconj lift hlift X hXrho hC
  have hS : (embedded a S).map e.toMonoidHom = innerSubgroup chiN.automorphismStabilizer hC := by
    rw [← hrange]
    exact hSi
  have hinnerX (n : N) : X (e.symm (innerMap chiN.automorphismStabilizer hC n)) =
      chiN.character n := by
    rw [hinner]
    exact (hXrho (pi n)).trans (hinflate n).symm
  by_cases heven : E6InvolutionPartitionExponentsR43.partitionExponent mu % 2 = 0
  · simp only [if_pos heven]
    have hQ : X.field ≤ ⊥ := by
      change Xi.field ≤ ⊥
      simpa only [field_of_even q mu heven] using hXfield
    exact E6RationalBorelMatchedR44.same_upper_matched a S B hB hcover hproper X rho hXrho
      hQ chiN.automorphismStabilizer hC e hS chiN hinnerX hA hCC hSub hCSub
  · simp only [if_neg heven]
    letI := L.delta_commutative
    have hfield : X.field ≤ coefficientField (p ^ f) mu := by
      change Xi.field ≤ coefficientField (p ^ f) mu
      simpa only [← hqp] using hXfield
    exact E6SplitCyclotomicMatchedR44.same_upper_matched
      (embedded a S) D D0 L.Delta L.a0 graph field p f L.lower_positive L.generator_order
      L.diagonal_cover L.graph_cover L.generator_mem L.commute L.disjoint
      L.graph_centralizes L.graph_normalizes L.field_centralizes L.field_normalizes
      L.actors_commute L.graph_square L.field_power L.graph_period L.field_period
      L.field_generates L.noncommutative heval mu X hfield (normalCharacter a S rho)
      (upper_restriction_character a S X rho hXrho) chiN.automorphismStabilizer hC e hS
      chiN hinnerX hA hCC hSub hCSub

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

variable {N : Type} [Group N] [Finite N] [Group.IsPerfect N]

include hqNat hGB hEB hchi hmember hs hpartition hz hcentral htwist in
/-- Both split branches at the FULL original character stabilizer, using one
native upper on the same primitive range and the appropriate constructed lower. -/
theorem original_split_full_matched (chi : {chi // chi ∈ series})
    (p : ℕ) [NeZero p] (hqp : qNat = p ^ f)
    [(embedded (productHom 2 f gamma eta hgamma heta hge) S).Normal]
    [((SemidirectProduct.inl : G →* Ambient gamma eta f hgamma heta hge).range).Normal]
    (hcover : ∀ g : G, ∃ s ∈ S, ∃ b ∈ B, s * b = g) (hproper : S ⊓ B < S)
    (D0 : Subgroup (Ambient gamma eta f hgamma heta hge)) [D0.Normal]
    (L : LowerSource (embedded (productHom 2 f gamma eta hgamma heta hge) S)
      (SemidirectProduct.inl : G →* Ambient gamma eta f hgamma heta hge).range D0
      (SemidirectProduct.inr (Multiplicative.ofAdd 1, 1))
      (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) p f)
    (heval : let b : ℂ := (2 : ℂ)⁻¹ * ((Finset.Icc 1 (p - 1)).sum
        (fun k => ((CanonicalCyclicExtension.primitiveRoot p : cyclotomicClosure) : ℂ) ^ (k ^ 2)))
      2 * b + 1 = (Real.sqrt p : ℂ) ∨ 2 * b + 1 = Complex.I * (Real.sqrt p : ℂ))
    (pi : N →* S) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (j : Ambient gamma eta f hgamma heta hge →* MulAut S)
    (hj : Function.Injective j) (hjsurj : Function.Surjective j)
    (hconj : ∀ g x, SemidirectProduct.inl ((j g x : S) : G) =
      g * SemidirectProduct.inl (x : G) * g⁻¹)
    (lift : Ambient gamma eta f hgamma heta hge →* MulAut N)
    (hlift : ∀ g n, pi (lift g n) = j g (pi n))
    (chiN : OrdinaryIrreducibleCharacter N)
    (hchiN : ∀ n, chiN.character n = chi.val (pi n))
    (hA : BrauerRealisationInput (Ambient gamma eta f hgamma heta hge))
    (hCC : BrauerRealisationInput chiN.automorphismStabilizer)
    (hSub : ∀ U : Subgroup (Ambient gamma eta f hgamma heta hge), BrauerRealisationInput U)
    (hCSub : ∀ U : Subgroup chiN.automorphismStabilizer, BrauerRealisationInput U) :
    ∃ P : CyclotomicMatchedPairRealization N chiN chiN.automorphismStabilizer,
      P.pair.alpha.field =
        (if E6InvolutionPartitionExponentsR43.partitionExponent
          (actualLabel series constituent hin hdistinct hseries chi).1 % 2 = 0
          then ⊥ else lowerField p) ∧ P.pair.alpha.degree = 1 := by
  have hgB : ∀ b ∈ B, gamma b ∈ B := by
    intro b hb
    rw [hGB (⟨b, hb⟩ : B)]
    exact (gammaB (⟨b, hb⟩ : B)).property
  have heB : ∀ b ∈ B, eta b ∈ B := by
    intro b hb
    rw [hEB (⟨b, hb⟩ : B)]
    exact (etaB (⟨b, hb⟩ : B)).property
  exact attach_same_upper_full_actor (productHom 2 f gamma eta hgamma heta hge) S B
    (original_actor_stability B gamma eta f hgamma heta hge hgB heB) hcover hproper
    (SemidirectProduct.inl : G →* Ambient gamma eta f hgamma heta hge).range D0
    (SemidirectProduct.inr (Multiplicative.ofAdd 1, 1))
    (SemidirectProduct.inr (1, Multiplicative.ofAdd 1)) p f qNat hqp L heval
    (actualLabel series constituent hin hdistinct hseries chi).1 (chi.val : G → ℂ) _
    (E6ActualInvolutionFieldsR44.actual_restricted_afforded qNat hqNat B gamma eta gammaB etaB
      hGB hEB thetaOriginal I J W Tab n D f hgamma heta hge series constituent hin hdistinct
      hseries hchi S s hs rationalSeries hpartition z hz hcentral htwist hmember chi)
    pi hpi hker j hj hjsurj hconj lift hlift chiN hchiN hA hCC hSub hCSub

end Feit.E6OriginalFullSplitMatchedR45
