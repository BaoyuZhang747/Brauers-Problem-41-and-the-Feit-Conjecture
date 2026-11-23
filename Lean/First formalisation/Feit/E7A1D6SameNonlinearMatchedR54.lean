import Feit.E7A1D6LowerRestrictionR39
import Feit.E7A1D6QuotientReturnR39
import Feit.CentralInflationMatchedPairR11

/-! Same nonlinear lower character on the actual smaller normal subgroup.
The fixed-pair character return is an intermediate input here; a separate
raw caller obtains it from the retained original R28 theorem. The two Brauer
models are fixed once, then the SAME quotient line returns both of them.
No degree-one lower character or cyclicity of the smaller quotient is used.
Actual root/HC/actor/cover population and the all84 census remain internal. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7A1D6SameNonlinearMatchedR54
open Representation
open CyclicAutomorphismAmbient (Ambient)
open CyclicLiftGeometryR14 (lower lowerEquiv)
open CyclicLiftQuotientR14 (carrier)
open CyclicLiftSourceTransportR14 (lowerHom)

variable {G : Type} [Group G] [Fintype G]

/- The actual parabolic decomposition constructs beta and its restriction;
the common matrix return and matched pair are conclusions, not inputs. -/
theorem matched_of_same_fixed_characters
    (P L U S : Subgroup G) (hLP : L ≤ P) (hUP : U ≤ P)
    (hdis : L ⊓ U = ⊥)
    (hfactor : ∀ p : P, ∃ l : L, ∃ u : U, (p : G) = l * u)
    [(U.subgroupOf P).Normal] (hUS : U ≤ S)
    (phi : MulAut G) (hP : P.map phi.toMonoidHom = P)
    [(lower phi S).Normal]
    (hSP : S ⊔ P = ⊤) (hproper : P < ⊤)
    (hcentral : Subgroup.centralizer (lower phi S : Set (Ambient phi)) = ⊥)
    {d : ℕ} (rho : Representation ℂ L (Fin d → ℂ))
    (hirr : IsIrreducible (rho.comp (Subgroup.inclusion (inf_le_left : L ⊓ S ≤ L))))
    (chi : Irr G) (thetaS : OrdinaryIrreducibleCharacter S)
    (hchiS : ∀ s : S, chi (s : G) = thetaS.character s)
    (X : Irr (Ambient phi)) (Y : Irr (carrier phi P 1))
    (hX : ∀ g : G, X (SemidirectProduct.inl g) = chi g)
    (hY : ∀ p : P, Y (lowerHom phi P 1 p) =
      rho.character (ParabolicLeviProjectionR13.projection P L U hLP hUP hdis hfactor p))
    (hA : BrauerRealisationInput (Ambient phi))
    (hH : BrauerRealisationInput (carrier phi P 1))
    (Klambda : IntermediateField ℚ ℂ)
    (hlambda : Klambda ≤
      (E7A1D6LowerRestrictionR39.lowerCharacter P L U S hLP hUP hdis hfactor hUS phi hP rho hirr).field)
    (hchiField : chi.field ≤
      (E7A1D6LowerRestrictionR39.lowerCharacter P L U S hLP hUP hdis hfactor hUS phi hP rho hirr).field)
    (hReturn : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      FixesFieldInCyclotomicClosure Klambda sigma →
      FixesFieldInCyclotomicClosure chi.field sigma →
        ∃ aE : Subgroup.zpowers phi →* ℂˣ,
          Irr.galoisConjugate hA sigma X =
            X.twist (aE.comp SemidirectProduct.rightHom) ∧
          Irr.galoisConjugate hH sigma Y =
            Y.twist (aE.comp (SemidirectProduct.rightHom.comp (carrier phi P 1).subtype))) :
    ∃ Q : CyclotomicMatchedPairData (lower phi S) (carrier phi P 1)
        (thetaS.pullbackOfEquiv (lowerEquiv phi S).symm) (conjugationImage (lower phi S)),
      Q.alpha = E7A1D6LowerRestrictionR39.lowerCharacter
        P L U S hLP hUP hdis hfactor hUS phi hP rho hirr ∧
      Q.alpha.field = characterField (Representation.character
        (rho.comp (Subgroup.inclusion (inf_le_left : L ⊓ S ≤ L)))) ∧
      Q.upperDimension = X.realization.degree ∧ Q.lowerDimension = Y.realization.degree ∧
      HEq Q.upper (hA.realise X.realization).representation ∧
      HEq Q.lower (hH.realise Y.realization).representation := by
  let N := lower phi S
  let H := carrier phi P 1
  let theta := thetaS.pullbackOfEquiv (lowerEquiv phi S).symm
  let beta := E7A1D6LowerRestrictionR39.lowerCharacter
    P L U S hLP hUP hdis hfactor hUS phi hP rho hirr
  let R := (hA.realise X.realization).representation
  let T := (hH.realise Y.realization).representation
  let geo : MatchedPairGeometry N H := {
    normal := inferInstance
    centralizer_le := by rw [hcentral]; exact bot_le
    factor := CentralInflationSourceR11.factor_of_sup_top N H
      (E7A1D6LowerRestrictionR39.ambient_supplement P S phi hSP)
    lower_proper := E7A1D6LowerRestrictionR39.smaller_intersection_proper
      P S phi hP hSP hproper
  }
  have hXtheta (n : N) : X (n : Ambient phi) = theta.character n := by
    let s : S := (lowerEquiv phi S).symm n
    have hn : (SemidirectProduct.inl (s : G) : Ambient phi) = (n : Ambient phi) :=
      congrArg (fun x : lower phi S => (x : Ambient phi))
        ((lowerEquiv phi S).apply_symm_apply n)
    change X (n : Ambient phi) = thetaS.character s
    rw [← hn]
    exact (hX (s : G)).trans (hchiS s)
  have hR : ∀ n : N, (R.character (n : Ambient phi) : ℂ) = theta.character n := by
    intro n
    exact ((hA.realise X.realization).affords _).trans
      ((congrFun X.realization_character _).trans (hXtheta n))
  have hT : ∀ x : (N ⊓ H : Subgroup (Ambient phi)),
      (T.character ⟨(x : Ambient phi), x.property.2⟩ : ℂ) = beta.character x := by
    intro x
    exact ((hH.realise Y.realization).affords _).trans
      (congrFun (E7A1D6LowerRestrictionR39.lower_character
        P L U S hLP hUP hdis hfactor hUS phi hP rho hirr Y hY) x)
  have hc (z : Subgroup.centralizer (N : Set (Ambient phi))) : (z : Ambient phi) = 1 := by
    apply Subgroup.mem_bot.mp
    rw [← hcentral]
    exact z.property
  let Q : CyclotomicMatchedPairData N H theta (conjugationImage N) :=
    cyclotomicMatchedPairOfRepresentations N H theta beta geo R T hR hT
      (1 : Subgroup.centralizer (N : Set (Ambient phi)) →* cyclotomicClosureˣ)
      (by intro z v; rw [hc z, map_one]; simp)
      (by
        intro z v
        have hz : (⟨(z : Ambient phi), geo.centralizer_le z.property⟩ : H) = 1 :=
          Subtype.ext (hc z)
        rw [hz, map_one]
        simp)
      (by
        intro sigma hfix
        obtain ⟨aE, hRX, hRY⟩ := hReturn sigma
          (fun z hz => hfix z (hlambda hz)) (fun z hz => hfix z (hchiField hz))
        obtain ⟨aS, _, hSX, hSY⟩ := E7A1D6QuotientReturnR39.same_quotient_return
          phi N H (CyclicLiftGeometryR14.lower_le_normal phi S) X Y hA hH sigma aE hRX hRY
        obtain ⟨ret, _⟩ := QuotientCharacterCommonReturnR11.exists_common_return
          N H X Y hA hH sigma aS hSX hSY
        exact ⟨ret⟩)
  exact ⟨Q, rfl,
    E7A1D6LowerRestrictionR39.lowerCharacter_field
      P L U S hLP hUP hdis hfactor hUS phi hP rho hirr,
    rfl, rfl, HEq.rfl, HEq.rfl⟩

end Feit.E7A1D6SameNonlinearMatchedR54
