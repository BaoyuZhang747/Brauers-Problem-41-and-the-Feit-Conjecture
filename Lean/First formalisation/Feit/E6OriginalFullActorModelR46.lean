import Feit.E6ActualInvolutionFieldsR44
import Feit.E6SameUpperFullActorR44
import Feit.E6CyclicCentreCoverActorR45

/-! The actual selected-field split E6 model on the FULL covering-character
stabilizer. The existing original primitive-range representation is pulled
back along the same derived natural actor equivalence. Its complex trace is
proved equal to the transported irreducible character, and the inner
restriction is the prescribed covering character. This is an explicit
K-representation on the original range, stronger than a character-field
bound alone. All original Carter/Geck/GM and structural input qualifications
are retained; no new model or extension is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct IsMulCommutative
namespace Feit.E6OriginalFullActorModelR46
open Representation E6AmbientHeckeFieldR44 E6AmbientPermutationActionsR44
open E6SplitGraphFieldRangeR43 E6OriginalConstituentCharacterR44
open E6InvolutionCoefficientChoiceR44 E6OriginalSeriesExhaustionR44
open E6AllOriginalInvolutionFieldsR44 E6OriginalIrrSeriesExhaustionR44
open E6ActualInvolutionFieldsR44
open CentralInflationGeometryR11 CentralInflationTransportR34
attribute [local instance] E6AllOriginalInvolutionFieldsR44.sourceRangeGroup
  E6AllOriginalInvolutionFieldsR44.sourceRangeModule
  E6AllOriginalInvolutionFieldsR44.sourceRangeDimension
  E6OriginalConstituentCharacterR44.ambientFinite

/-- Literal transport of the existing coefficient-field representation. -/
def fullActorModel {K V A N : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Group A] [Group N] (chiN : OrdinaryIrreducibleCharacter N)
    (R : Representation K A V) (e : A ≃* chiN.automorphismStabilizer) :
    Representation K chiN.automorphismStabilizer V := R.comp e.symm.toMonoidHom

private theorem attach_model {G Q N V : Type} [Group G] [Group Q] [Group N]
    [Group.IsPerfect N] (K : IntermediateField ℚ ℂ)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (R : Representation K G V)
    (pi : N →* Q) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (chiN : OrdinaryIrreducibleCharacter N) (rho : OrdinaryIrreducibleCharacter Q)
    (hinflate : ∀ n, chiN.character n = rho.character (pi n))
    (i : Q →* G) (hi : Function.Injective i)
    (j : G →* MulAut Q) (hj : Function.Injective j) (hjsurj : Function.Surjective j)
    (hconj : ∀ g q, i (j g q) = g * i q * g⁻¹)
    (lift : G →* MulAut N) (hlift : ∀ g n, pi (lift g n) = j g (pi n))
    (Xi : OrdinaryIrreducibleCharacter G) (hXrho : ∀ q, Xi.character (i q) = rho.character q)
    (hfield : Xi.field ≤ K)
    (hmodel : Xi.character = (IntegralReduction.baseChange (O := K) (k := ℂ) R).character) :
    ∃ e : G ≃* chiN.automorphismStabilizer,
      (∀ a, (e a : MulAut N) = lift a) ∧
      ∃ Y : OrdinaryIrreducibleCharacter chiN.automorphismStabilizer,
        Y.field ≤ K ∧
        Y.character = (IntegralReduction.baseChange (O := K) (k := ℂ)
          (fullActorModel chiN R e)).character ∧
        ∀ n, Y.character ⟨MulAut.conj n,
          chiN.inner_le_automorphismStabilizer ⟨n,rfl⟩⟩ = chiN.character n := by
  have hC (n : N) : MulAut.conj n ∈ chiN.automorphismStabilizer :=
    chiN.inner_le_automorphismStabilizer ⟨n,rfl⟩
  obtain ⟨e,he,hSi,hinner⟩ := E6SameUpperFullActorR44.exists_full_actor
    pi hpi hker chiN rho hinflate i hi j hj hjsurj hconj lift hlift
    (Irr.ofOrdinary Xi) hXrho hC
  let Y := Xi.pullback e.symm.toMonoidHom e.symm.surjective
  refine ⟨e,he,Y,?_,?_,?_⟩
  · exact (Xi.pullback_field e.symm.toMonoidHom e.symm.surjective).le.trans hfield
  · funext a
    change Xi.character (e.symm a) =
      (IntegralReduction.baseChange (O := K) (k := ℂ) R).character (e.symm a)
    exact congrFun hmodel (e.symm a)
  · intro n
    change Xi.character (e.symm (innerMap chiN.automorphismStabilizer hC n)) =
      chiN.character n
    rw [hinner]
    exact (hXrho (pi n)).trans (hinflate n).symm

private theorem attach_original {G A N V : Type} [Group G] [Group A] [Group N]
    [Group.IsPerfect N] (K : IntermediateField ℚ ℂ)
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (R : Representation K A V) (S : Subgroup G)
    (j0 : G →* A) (hj0 : Function.Injective j0) (u : G → ℂ)
    (hupper : ∃ rho : OrdinaryIrreducibleCharacter S,
      rho.character = u ∘ S.subtype ∧ ∃ Xi : OrdinaryIrreducibleCharacter A,
        (∀ g, Xi.character (j0 g) = u g) ∧
        (∀ x : S, Xi.character (j0 (x : G)) = rho.character x) ∧
        Xi.field ≤ K ∧ Xi.character = (IntegralReduction.baseChange (O := K) (k := ℂ) R).character)
    (pi : N →* S) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (j : A →* MulAut S) (hj : Function.Injective j) (hjsurj : Function.Surjective j)
    (hconj : ∀ g x, j0 (j g x : G) = g * j0 (x : G) * g⁻¹)
    (lift : A →* MulAut N) (hlift : ∀ g n, pi (lift g n) = j g (pi n))
    (chiN : OrdinaryIrreducibleCharacter N) (hchiN : ∀ n, chiN.character n = u (pi n)) :
    ∃ e : A ≃* chiN.automorphismStabilizer,
      (∀ a, (e a : MulAut N) = lift a) ∧
      ∃ Y : OrdinaryIrreducibleCharacter chiN.automorphismStabilizer,
        Y.field ≤ K ∧
        Y.character = (IntegralReduction.baseChange (O := K) (k := ℂ)
          (fullActorModel chiN R e)).character ∧
        ∀ n, Y.character ⟨MulAut.conj n,
          chiN.inner_le_automorphismStabilizer ⟨n,rfl⟩⟩ = chiN.character n := by
  obtain ⟨rho,hrho,Xi,hXi,hXrho,hfield,hmodel⟩ := hupper
  exact attach_model K R pi hpi hker chiN rho
    (fun n => (hchiN n).trans (congrFun hrho (pi n)).symm)
    (j0.comp S.subtype) (hj0.comp Subtype.val_injective)
    j hj hjsurj hconj lift hlift Xi hXrho hfield hmodel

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
/-- Every original split constituent has an explicit selected-field model on
its FULL covering-character stabilizer, with the SAME original inner trace. -/
theorem original_full_actor_model (chi : {chi // chi ∈ series})
    (pi : N →* S) (hpi : Function.Surjective pi) (hker : pi.ker = Subgroup.center N)
    (j : Ambient gamma eta f hgamma heta hge →* MulAut S)
    (hj : Function.Injective j) (hjsurj : Function.Surjective j)
    (hconj : ∀ g x, SemidirectProduct.inl ((j g x : S) : G) =
      g * SemidirectProduct.inl (x : G) * g⁻¹)
    (lift : Ambient gamma eta f hgamma heta hge →* MulAut N)
    (hlift : ∀ g n, pi (lift g n) = j g (pi n))
    (chiN : OrdinaryIrreducibleCharacter N)
    (hchiN : ∀ n, chiN.character n = chi.val (pi n)) :
    let l := actualLabel series constituent hin hdistinct hseries chi
    ∃ e : Ambient gamma eta f hgamma heta hge ≃* chiN.automorphismStabilizer,
      (∀ a, (e a : MulAut N) = lift a) ∧
      ∃ Xi : OrdinaryIrreducibleCharacter chiN.automorphismStabilizer,
        Xi.field ≤ coefficientField qNat l.1 ∧
        Xi.character = (IntegralReduction.baseChange (O := coefficientField qNat l.1) (k := ℂ)
          (fullActorModel chiN
            (sourceModel qNat l.1 hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal
              (n l) (D l) f hgamma heta hge) e)).character ∧
        ∀ n, Xi.character ⟨MulAut.conj n,
          chiN.inner_le_automorphismStabilizer ⟨n,rfl⟩⟩ = chiN.character n := by
  let l := actualLabel series constituent hin hdistinct hseries chi
  exact attach_original (coefficientField qNat l.1)
    (sourceModel qNat l.1 hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal
      (n l) (D l) f hgamma heta hge) S SemidirectProduct.inl
    SemidirectProduct.inl_injective (chi.val : G → ℂ)
    (actual_restricted_afforded qNat hqNat B gamma eta gammaB etaB hGB hEB thetaOriginal
      I J W Tab n D f hgamma heta hge series constituent hin hdistinct hseries hchi
      S s hs rationalSeries hpartition z hz hcentral htwist hmember chi)
    pi hpi hker j hj hjsurj hconj lift hlift chiN hchiN

end Feit.E6OriginalFullActorModelR46
