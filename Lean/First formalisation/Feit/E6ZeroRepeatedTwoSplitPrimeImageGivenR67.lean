import Feit.E6ZeroRepeatedSplitGivenCharacterR59
import Feit.E6ZeroNeutralTwoMatchedR57
import Feit.E6OriginalPrimeImageDomainR67
import Feit.E6CharacteristicTwoSameLangGeometryR66
import Feit.E6PreConjugationPositiveDomainR66
import Feit.E6CharacteristicTwoTorusCardR66
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The SAME prescribed repeated nonconstant split A2-cubed character in
characteristic two. The actual prime image and same-Lang 8-by-3 construction
are reused. The conjugated torus, its 3-Sylow and Delta are constructed; torus
surjectivity onto D/S is proved from the original geometric central quotient,
fixed-point image and positive torus Lang, rather than supplied as an outcome.
The original character/real-rho/neutral-shift chain feeds the cached two-endpoint.
All original model, canonical-family, CE, actor and cover scopes remain explicit. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj IsMulCommutative
namespace Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67
private abbrev primeBaseChange (k : Type) [Field k] [Algebra (ZMod 2) k] :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) k)))).mapGrp

-- Reuse the exact stored original v2 proof; no coordinate proof is rerun here.
local macro "cachedOriginalV2Pairings" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.E6OriginalPrimeImageDomainR67
    `Feit.E6OriginalPrimeImageDomainR67.original_v2_zero_pairings)).raw⟩

private abbrev originalTorus {A D Z : Type*} [Group A] [Group D] [Group Z]
    (T : Subgroup A) (pi : A →* Z) (i : D →* Z) (g : A) : Subgroup D :=
  (T.map (pi.comp (MulAut.conj g).toMonoidHom)).comap i

/-- Positive square Frobenius on the actual one-dimensional torus gives its
Lang surjectivity. Only algebraic closedness's ordinary power-root theorem is used. -/
private theorem square_torus_lang {A : Type*} [Group A]
    (k : Type) [Field k] [IsAlgClosed k] (T : Subgroup A)
    (eT : T ≃* kˣ) (F : A →* A)
    (hF : ∀ x ∈ T, F x = x ^ 2) (f : ℕ) (hf : 0 < f) :
    ∀ a ∈ T, ∃ t ∈ T, t⁻¹ * F^[f] t = a := by
  have hiter : ∀ r x, x ∈ T → F^[r] x = x ^ (2 ^ r) := by
    intro r
    induction r with
    | zero => intro x hx; simp only [Function.iterate_zero_apply, pow_zero, pow_one]
    | succ r ih =>
      intro x hx
      rw [Function.iterate_succ_apply, hF x hx, ih (x ^ 2) (T.pow_mem hx 2)]
      simp only [← pow_mul, Nat.pow_succ, Nat.mul_comm]
  have hpow : 1 < 2 ^ f := one_lt_pow' (by decide : 1 < (2 : ℕ)) (Nat.ne_of_gt hf)
  have hn : 0 < 2 ^ f - 1 := Nat.sub_pos_of_lt hpow
  intro a ha
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (eT ⟨a, ha⟩ : k) hn
  have hx0 : x ≠ 0 := by
    intro hzero
    apply (eT ⟨a, ha⟩).ne_zero
    rw [← hx, hzero, zero_pow (Nat.ne_of_gt hn)]
  let t : T := eT.symm (Units.mk0 x hx0)
  have ht : t ^ (2 ^ f - 1) = (⟨a, ha⟩ : T) := by
    apply eT.injective
    apply Units.ext
    simpa only [t, map_pow, MulEquiv.apply_symm_apply, Units.val_pow_eq_pow_val, Units.val_mk0]
      using hx
  refine ⟨t, t.property, ?_⟩
  rw [hiter f t t.property, ← Nat.sub_add_cancel (Nat.le_of_lt hpow), pow_succ']
  simpa only [Subgroup.coe_pow, inv_mul_cancel_left] using congrArg (fun z : T => (z : A)) ht

/-- The actual central quotient and same-torus Lang equation give surjectivity
onto D/S. This is the elementary fixed-point exact-sequence argument, with its
maps written out; no per-Lang-point surjectivity premise is supplied. -/
private theorem torus_quotient_onto {A D Z : Type*} [Group A] [Group D] [Group Z]
    (S : Subgroup D) [S.Normal] (pi : A →* Z) (hpi : Function.Surjective pi)
    (F : A →* A) (Fbar : Z →* Z) (hpiF : ∀ x, pi (F x) = Fbar (pi x))
    (i : D →* Z) (f : ℕ)
    (hDfixed : ∀ d, Fbar^[f] (i d) = i d)
    (hDonto : ∀ z, Fbar^[f] z = z → ∃ d, i d = z)
    (T : Subgroup A) (hkerT : ∀ x, pi x = 1 → x ∈ T)
    (hLangT : ∀ c ∈ T, ∃ t ∈ T, t⁻¹ * F^[f] t = c)
    (hSmodel : (((E6ZeroSameBSimpleLiftR55.splitFixed F f).map pi).comap i) = S) :
    Function.Surjective ((QuotientGroup.mk' S).comp ((T.map pi).comap i).subtype) := by
  have hiter (x : A) : pi (F^[f] x) = Fbar^[f] (pi x) :=
    (show Function.Semiconj pi F Fbar from hpiF).iterate_right f x
  intro q
  obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective S q
  obtain ⟨x, hx⟩ := hpi (i d)
  let c := x⁻¹ * F^[f] x
  have hpc : pi c = 1 := by
    simp only [c, map_mul, map_inv, hiter, hx, hDfixed, inv_mul_cancel]
  obtain ⟨t, ht, hLt⟩ := hLangT c (hkerT c hpc)
  have hpt : Fbar^[f] (pi t) = pi t := by
    have hh := congrArg pi hLt
    rw [map_mul, map_inv, hiter, hpc] at hh
    have hh' := congrArg (fun z => pi t * z) hh
    simpa only [mul_inv_cancel_left, mul_one] using hh'
  obtain ⟨dt, hdt⟩ := hDonto (pi t) hpt
  have hFx : F^[f] x = x * c := by dsimp [c]; group
  have hFt : F^[f] t = t * c := by
    have hh := congrArg (fun z => t * z) hLt
    simpa only [mul_inv_cancel_left] using hh
  have hxt : F^[f] (x * t⁻¹) = x * t⁻¹ := by
    let F0 : Monoid.End A := F
    let Ff : Monoid.End A := F0 ^ f
    change Ff (x * t⁻¹) = x * t⁻¹
    rw [map_mul, map_inv]
    change F^[f] x * (F^[f] t)⁻¹ = x * t⁻¹
    rw [hFx, hFt]
    group
  have hprod : d * dt⁻¹ ∈ S := by
    rw [← hSmodel]
    exact Subgroup.mem_map.mpr ⟨x * t⁻¹, hxt,
      by simp only [map_mul, map_inv, hx, hdt]⟩
  have hq : (QuotientGroup.mk' S) d = (QuotientGroup.mk' S) dt := by
    have hh : (QuotientGroup.mk' S) (d * dt⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hprod
    rw [map_mul, map_inv] at hh
    have hh' := congrArg (fun z => z * (QuotientGroup.mk' S) dt) hh
    simpa only [inv_mul_cancel_right, one_mul] using hh'
  exact ⟨⟨dt, Subgroup.mem_map.mpr ⟨t, ht, hdt.symm⟩⟩, hq.symm⟩

/-- All uses of the conjugated torus retain the literal same pi and g. -/
private theorem conjugated_torus_bindings {A D Z : Type*}
    [Group A] [Group D] [Group Z]
    (B T : Subgroup A) [IsMulCommutative T]
    (pi : A →* Z) (i : D →* Z) (hi : Function.Injective i) (g : A)
    (hker : ∀ x, pi x = 1 → x ∈ T)
    (hcentral : ∀ b ∈ B, ∀ t ∈ T, Commute b t)
    (hinter : ∀ x, x ∈ B → x ∈ T → x = 1) :
    IsMulCommutative (originalTorus T pi i g) ∧
    (∀ b ∈ B.map (pi.comp (MulAut.conj g).toMonoidHom),
      ∀ t ∈ originalTorus T pi i g, Commute b (i t)) ∧
    B.map (pi.comp (MulAut.conj g).toMonoidHom) ⊓
      (originalTorus T pi i g).map i = ⊥ := by
  let j := pi.comp (MulAut.conj g).toMonoidHom
  have hkerj (x : A) (hx : j x = 1) : x ∈ T := by
    apply hker
    apply (MulAut.conj (pi g)).injective
    change pi (g * x * g⁻¹) = 1 at hx
    simpa only [MulAut.conj_apply, map_mul, map_inv, map_one, mul_one, mul_inv_cancel]
      using hx
  have hcommT (a b : originalTorus T pi i g) : a * b = b * a := by
    apply Subtype.ext
    apply hi
    obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.mp a.property
    obtain ⟨y, hy, hyb⟩ := Subgroup.mem_map.mp b.property
    have hc : Commute x y := by
      have hh := mul_comm (⟨x, hx⟩ : T) (⟨y, hy⟩ : T)
      exact congrArg (fun z : T => (z : A)) hh
    change j x = i (a : D) at hxa
    change j y = i (b : D) at hyb
    change i ((a : D) * (b : D)) = i ((b : D) * (a : D))
    simpa only [map_mul, hxa, hyb] using (hc.map j).eq
  refine ⟨IsMulCommutative.of_comm hcommT, ?_, ?_⟩
  · intro b hb t ht
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hb
    obtain ⟨y, hy, hyi⟩ := Subgroup.mem_map.mp ht
    rw [← hyi]
    exact (hcentral x hx y hy).map j
  · apply le_antisymm ?_ bot_le
    intro z hz
    obtain ⟨x, hx, hxz⟩ := Subgroup.mem_map.mp hz.1
    obtain ⟨d, hd, hdz⟩ := Subgroup.mem_map.mp hz.2
    obtain ⟨t, ht, htd⟩ := Subgroup.mem_map.mp hd
    change j x = z at hxz
    change j t = i d at htd
    have hxt : j (x * t⁻¹) = 1 := by
      simp only [map_mul, map_inv, hxz, htd, hdz, mul_inv_cancel]
    have hxT : x ∈ T := by
      have hh := T.mul_mem (hkerj (x * t⁻¹) hxt) ht
      simpa only [inv_mul_cancel_right] using hh
    have hx1 := hinter x hx hxT
    apply Subgroup.mem_bot.mpr
    rw [← hxz, hx1, map_one]

open scoped MatrixGroups IsMulCommutative
open E6ZeroCyclicLabelsR53 E6ZeroOrientedJordanInputsR57
open OrdinaryCharacterAction IntegralFunctionBasis ResidueBrauerCharacter
open NumberField AbelianTwoSemidirectGeometry E6LiteralNormalRestrictionR44
open E6ZeroFixedCharacterActorR55 E6ZeroFixedSameLineR55

variable {U : Type*} [Group U] [Finite U]
  (unipotent : Triple 3 → Irr U) (hinjective : Function.Injective unipotent)
  (hrational : ∀ i, (unipotent i).field ≤ ⊥)
  (hU : BrauerRealisationInput U)
  (coefficientLabel : Gamma → Triple 3 → Triple 3)
  (hlabel : ∀ sigma i, Irr.galoisConjugate hU sigma (unipotent i) =
    unipotent (coefficientLabel sigma i))


variable {Gtilde : Type} {JDual : Type*} [Group Gtilde] [Finite Gtilde] [Group JDual]
  (jParameter : JDual) (hs : orderOf jParameter = 3)
  (hcommon : Monoid.exponent JDual = Monoid.exponent Gtilde)
  (J : JDual → Triple 3 → Irr Gtilde) (hT : BrauerRealisationInput Gtilde)
  (exponent : Gamma → ℕ)
  (hcoprime : ∀ sigma, Nat.Coprime (exponent sigma) (Monoid.exponent Gtilde))
  (hroot : ∀ sigma (z : cyclotomicClosure), z ^ Monoid.exponent Gtilde = 1 →
    sigma z = z ^ exponent sigma)
  (hSV : ∀ sigma r, Nat.Coprime r (Monoid.exponent Gtilde) →
    (∀ z : cyclotomicClosure, z ^ Monoid.exponent Gtilde = 1 → sigma z = z ^ r) →
    ∀ i, Irr.galoisConjugate hT sigma (J jParameter i) = J (jParameter ^ r) (coefficientLabel sigma i))
  (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta 3)


variable (dualTorus : Subgroup JDual) (hsTorus : jParameter ∈ dualTorus)
  (conjugationLabel : JDual → JDual → Triple 3 → Triple 3)
  (hconjugation : ∀ t w, jParameter ∈ dualTorus → w ∈ Subgroup.normalizer (dualTorus : Set JDual) →
    w * jParameter * w⁻¹ = t → ∀ i,
    J t (conjugationLabel t w i) = J jParameter i)
  (v : JDual) (hvTorus : v ∈ Subgroup.normalizer (dualTorus : Set JDual))
  (hvs : v * jParameter * v⁻¹ = jParameter⁻¹)
  (hflip : ∀ i, conjugationLabel jParameter⁻¹ v i = flip i)


variable (phiT gammaT : MulAut Gtilde)
  (hfieldJ : ∀ i g, J jParameter i g = J (jParameter ^ 2) i (phiT.symm g))
  (hgraphJ : ∀ i g, J jParameter i g = J jParameter (flip i) (gammaT.symm g))


variable {D : Type} [Group D] [Fintype D]
  (piN : Gtilde →* D) (hpiN : Function.Surjective piN)
  (rhoFamily : Triple 3 → OrdinaryIrreducibleCharacter D)
  (hinflateN : ∀ i t, J jParameter i t = (rhoFamily i).character (piN t))
  (phiN gammaN : MulAut D)
  (hphiN : ∀ t, piN (phiT t) = phiN (piN t))
  (hgammaN : ∀ t, piN (gammaT t) = gammaN (piN t))


variable {Q O P : Type} [Group Q] [Group O] [Group P]
  [Finite Q] [Group.IsPerfect Q] [Finite O] [Finite P]
  [IsCyclic O] [IsMulCommutative P]
  (S : Subgroup D) [S.Normal] (action : O × P →* MulAut D)
  (pi : Q →* S) (hpi : Function.Surjective pi)
  (hkerQ : pi.ker = Subgroup.center Q)
  (chi : OrdinaryIrreducibleCharacter Q) (hcentral : chi.centralCharacter = 1)
  [hcyclicD : IsCyclic (D ⧸ S)] (hoddD : Odd (Nat.card (D ⧸ S)))
  (hD : BrauerRealisationInput D)
  (hmap : ∀ x : O × P, S.map (action x).toMonoidHom = S)
  (chiLift : O × P → MulAut Q)
  (hchiLift : ∀ x q, pi (chiLift x q) = CharacterExtensions.subgroupAut S (action x) (hmap x) (pi q))

include hinjective hrational hlabel hs hcommon hcoprime hroot hSV hzeta
  hsTorus hconjugation hvTorus hvs hflip hfieldJ hgraphJ hpiN hinflateN hphiN hgammaN
  S action pi hpi hkerQ chi hcentral hcyclicD hoddD hD hmap chiLift hchiLift in
theorem from_original_repeated_character
    (M : Subgroup Gtilde) [M.Normal] [IsMulCommutative (Gtilde ⧸ M)]
    (Eset : Set (Irr Gtilde)) (hfamily : ∀ i, J jParameter i ∈ Eset)
    (uniform : E6ZeroOrientedClassicalRestrictionR58.Source
      M Eset (J jParameter) hfamily unipotent)
    (label0 : Triple 3) (hrepeated : Repeated label0) (hmoved : ¬ Fixed label0)
    (himage : S = M.map piN) (eQM : Q ≃* M)
    (hCoverSquare : ∀ q, piN (eQM q : Gtilde) = ((pi q : S) : D))
    (hStep3 : ∃ theta : Eset, ∃ c : uniform.component,
      Irr.LiesAbove M.subtype
        (Irr.ofOrdinary (chi.pullback eQM.symm.toMonoidHom eQM.symm.surjective)) theta.val ∧
      uniform.chosen theta = uniform.componentAction c
        (uniform.chosen ⟨J jParameter label0, hfamily label0⟩))
    {At : Type} [Group At] [Finite At]
    (Nt : Subgroup At) [Nt.Normal]
    (quot : At →* Ambient action) (hquot : Function.Surjective quot)
    (quotN : Nt →* normalN action) (hquotN : Function.Surjective quotN)
    (hsquare : ∀ n : Nt, (quotN n : Ambient action) = quot (n : At))
    (hkernel : quot.ker ≤ Nt)
    (hCS : ∀ eta : Irr Nt,
      (∀ a : At, ∀ n : Nt, eta (MulAut.conjNormal a n) = eta n) →
        Nonempty (CharacterExtensions Nt eta))
    {Z : Type*} [Group Z]
    (F tau : Z →* Z)
    (i : D →* Z) (hi : Function.Injective i) (field graph : O × P)
    (hcompat : ∀ d, i (action field d) = F (i d))
    (hgraph : ∀ d, i (action graph d) = tau (i d))
    (houter : Commute field graph) (f e m : ℕ) [NeZero f]
    (hf : f = m * 2 ^ e)
    (coords : (O × P) ≃* Multiplicative (ZMod f) × Multiplicative (ZMod 2))
    (hfieldCoord : coords field = (Multiplicative.ofAdd 1, 1))
    (hO : Odd (Nat.card O)) (hL : BrauerRealisationInput (middleL action))
    (hA : BrauerRealisationInput (D ⋊[action] (O × P)))
    (hpower : (SemidirectProduct.inr field : D ⋊[action] (O × P)) ^ (2 ^ e) ∈ middleL action)
    (hDfixed : ∀ d, F^[f] (i d) = i d)
    (hDonto : ∀ z, F^[f] z = z → ∃ d, i d = z)
    (kAlg : Type) [Field kAlg] [CharP kAlg 2] [Algebra (ZMod 2) kAlg]
    (Galg Mfixed : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of kAlg))))
    (iM : Mfixed ⟶ Galg)
    (K : Type) [Field K] [Fintype K] [Algebra K kAlg] [IsAlgClosed kAlg]
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (phiAlg : CategoryTheory.End Galg) (FM : CategoryTheory.End Mfixed)
    (hDomain : FiniteModelSteinbergR11.Domain K kAlg Mfixed FM)
    (hFM : iM ≫ phiAlg = FM ≫ iM)
    (gammaAlg : CategoryTheory.Aut Galg) (hgamma : iM ≫ gammaAlg.hom = iM)
    (w : AlgebraicSchemeActionR8.base kAlg ⟶ Mfixed.X)
    (B0 Tminus Tplus : Subgroup (AlgebraicSchemeActionR8.base kAlg ⟶ Galg.X))
    [IsMulCommutative Tplus]
    (hcentralBT : ∀ x ∈ B0, ∀ y ∈ Tminus, Commute x y)
    (hgammaB0 : ∀ x ∈ B0, GroupSchemeFixedPointActionR8.pointAut kAlg gammaAlg x = x)
    (hgammaTminus : ∀ x ∈ Tminus, GroupSchemeFixedPointActionR8.pointAut kAlg gammaAlg x = x)
    (hinterPre : ∀ x, x ∈ B0 ⊔ Tminus → x ∈ Tplus → x = 1)
    (AtlasSp6 : Type*) [Group AtlasSp6] (hAtlas : ∃ a : AtlasSp6, orderOf a = 8)
    (piAlg : (AlgebraicSchemeActionR8.base kAlg ⟶ Galg.X) →* Z)
    (hpiAlgOnto : Function.Surjective piAlg)
    (hpiF : ∀ x, piAlg (GroupSchemeFixedPointActionR8.pointEnd kAlg phiAlg x) = F (piAlg x))
    (hpiGamma : ∀ x, piAlg (GroupSchemeFixedPointActionR8.pointAut kAlg gammaAlg x) = tau (piAlg x))
    (hkerAlg : ∀ x, piAlg x = 1 → x ∈ Tplus)
    (hcube : ∀ x, piAlg x = 1 → x ^ 3 = 1)
    (G2 B02 Gm2 BG2 : Grp (Over (Spec (CommRingCat.of (ZMod 2)))))
    (eG : (primeBaseChange kAlg).obj G2 ≅ Galg)
    (jB2 : B02 ⟶ G2)
    (cocharacter : E6TwistedAntiOriginalCoordinatesR52.Vec → (Gm2 ⟶ G2))
    (invGm2 : Aut Gm2)
    (hNeg : ∀ v, cocharacter (-v) = invGm2.hom ≫ cocharacter v)
    (j2 : BG2 ⟶ G2) (F_G2 : End G2) (F_BG2 : End BG2)
    (hPrimeNatural : j2 ≫ F_G2 = F_BG2 ≫ j2)
    (hphi : eG.hom ≫ phiAlg = (primeBaseChange kAlg).map F_G2 ≫ eG.hom)
    (n : AlgebraicSchemeActionR8.base kAlg ⟶ Galg.X)
    (hpoint : E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w = n)
    (hn : n ^ 2 = 1)
    (hFn : GroupSchemeFixedPointActionR8.pointEnd kAlg phiAlg n = n)
    (V : Grp (Over (Spec (CommRingCat.of kAlg))))
    (iB : (primeBaseChange kAlg).obj B02 ⟶ V) (iV : V ⟶ Galg) (gammaV : Aut V)
    (hBfactor : (primeBaseChange kAlg).map jB2 ≫ eG.hom = iB ≫ iV)
    (hFolded : iB ≫ gammaV.hom = iB)
    (hConjV : iV ≫ (GroupSchemeImageNormalizerR8.innerIso kAlg Galg n).hom = gammaV.hom ≫ iV)
    (hPinned : ∀ v,
      ((primeBaseChange kAlg).map (cocharacter v) ≫ eG.hom) ≫
        (GroupSchemeImageNormalizerR8.innerIso kAlg Galg n).hom =
      (primeBaseChange kAlg).map (cocharacter (-E6TwistedAntiOriginalCoordinatesR52.gamma v)) ≫ eG.hom)
    (multiplication : ∀ v : E6TwistedAntiOriginalCoordinatesR52.Vec,
      (∀ i : Fin 4, E6TwistedAntiOriginalCoordinatesR52.cartan.mulVec v
        ((![1,2,3,4] : Fin 4 → Fin 6) i) = 0) →
      ((primeBaseChange kAlg).obj B02 ⨯ (primeBaseChange kAlg).obj Gm2 ⟶ Galg))
    (hMultiplication : ∀ v hv, (multiplication v hv).hom.hom =
      ((prod.fst : (primeBaseChange kAlg).obj B02 ⨯ (primeBaseChange kAlg).obj Gm2 ⟶
        (primeBaseChange kAlg).obj B02).hom.hom ≫
          ((primeBaseChange kAlg).map jB2 ≫ eG.hom).hom.hom) *
      ((prod.snd : (primeBaseChange kAlg).obj B02 ⨯ (primeBaseChange kAlg).obj Gm2 ⟶
        (primeBaseChange kAlg).obj Gm2).hom.hom ≫
          ((primeBaseChange kAlg).map (cocharacter v) ≫ eG.hom).hom.hom))
    (hClosed : IsClosedImmersion (((primeBaseChange kAlg).map j2 ≫ eG.hom).hom.hom.left))
    (hImage : (multiplication E6TwistedAntiOriginalCoordinatesR52.v2 cachedOriginalV2Pairings).hom.hom.left.ker =
      ((primeBaseChange kAlg).map j2 ≫ eG.hom).hom.hom.left.ker)
    (hPointLift : ∀ z : AlgebraicSchemeActionR8.base kAlg ⟶ ((primeBaseChange kAlg).obj BG2).X,
      ∃ y : AlgebraicSchemeActionR8.base kAlg ⟶
        ((primeBaseChange kAlg).obj B02 ⨯ (primeBaseChange kAlg).obj Gm2).X,
        y ≫ (multiplication E6TwistedAntiOriginalCoordinatesR52.v2 cachedOriginalV2Pairings).hom.hom =
          z ≫ ((primeBaseChange kAlg).map j2 ≫ eG.hom).hom.hom)
    (hB0 : (E6O7GammaFixedLangRootR44.points kAlg Galg ((primeBaseChange kAlg).obj B02)
      ((primeBaseChange kAlg).map jB2 ≫ eG.hom)).range = B0)
    (hTminus : (E6O7GammaFixedLangRootR44.points kAlg Galg ((primeBaseChange kAlg).obj Gm2)
      ((primeBaseChange kAlg).map (cocharacter E6TwistedAntiOriginalCoordinatesR52.v2) ≫ eG.hom)).range = Tminus)
    (hGeomFiniteType : LocallyOfFiniteType ((primeBaseChange kAlg).obj BG2).X.hom)
    (hGeomCompact : QuasiCompact ((primeBaseChange kAlg).obj BG2).X.hom)
    (hGeomSeparated : IsClosedImmersion (pullback.diagonal ((primeBaseChange kAlg).obj BG2).X.hom))
    (hGeomReduced : AlgebraicGeometry.IsReduced ((primeBaseChange kAlg).obj BG2).X.left)
    (hGeomConnected : ConnectedSpace ((primeBaseChange kAlg).obj BG2).X.left)
    (hPrimeFiniteType : LocallyOfFiniteType BG2.X.hom)
    (hPrimeCompact : QuasiCompact BG2.X.hom)
    (hPrimeSeparated : IsClosedImmersion (pullback.diagonal BG2.X.hom))
    (hFrobenius : ∀ (A : CommAlgCat (ZMod 2))
      (x : (algSpec (CommRingCat.of (ZMod 2))).obj (op A) ⟶ BG2.X),
      x ≫ F_BG2.hom.hom = (algSpec (CommRingCat.of (ZMod 2))).map
        (CommAlgCat.ofHom (FiniteField.frobeniusAlgHom (ZMod 2) A)).op ≫ x)
    (eAtlas : ↥(B0 ⊓ (GroupSchemeFixedPointActionR8.pointEnd kAlg
      (GroupSchemeInnerEndR12.innerEnd kAlg Galg
        (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) * phiAlg)).eqLocus
          (MonoidHom.id _)) ≃* AtlasSp6)
    (eT : Tminus ≃* kAlgˣ)
    (hInverseSquare : ∀ t : Tminus,
      GroupSchemeFixedPointActionR8.pointEnd kAlg
        (GroupSchemeInnerEndR12.innerEnd kAlg Galg
          (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) * phiAlg)
        (t : AlgebraicSchemeActionR8.base kAlg ⟶ Galg.X) =
          (t : AlgebraicSchemeActionR8.base kAlg ⟶ Galg.X)⁻¹ ^ 2)
    (eTplus : Tplus ≃* kAlgˣ)
    (hcentralDiag : ∀ b ∈ B0 ⊔ Tminus, ∀ t ∈ Tplus, Commute b t)
    (hTplusSquare : ∀ t ∈ Tplus,
      GroupSchemeFixedPointActionR8.pointEnd kAlg
        (GroupSchemeInnerEndR12.innerEnd kAlg Galg
          (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) * phiAlg) t = t ^ 2)
    (hTplusGamma : ∀ t ∈ Tplus,
      GroupSchemeFixedPointActionR8.pointAut kAlg gammaAlg t = t⁻¹)
    (htF : ∀ x, tau (F x) = F (tau x))
    (hgraphCoord : coords graph = (1, Multiplicative.ofAdd 1))
    (jAut : Ambient action →* MulAut S) (hjAut : Function.Injective jAut)
    (hjAutSurj : Function.Surjective jAut)
    (hconj : ∀ z x, SemidirectProduct.inl ((jAut z x : S) : D) =
      z * SemidirectProduct.inl (x : D) * z⁻¹)
    (lift : Ambient action →* MulAut Q)
    (hlift : ∀ z q, pi (lift z q) = jAut z (pi q))
    (hSub : ∀ H : Subgroup (Ambient action), BrauerRealisationInput H)
    (hBB : BrauerRealisationInput chi.automorphismStabilizer)
    (hBU : ∀ U : Subgroup chi.automorphismStabilizer, BrauerRealisationInput U)
    (hSmodel : (((E6ZeroSameBSimpleLiftR55.splitFixed
      (GroupSchemeFixedPointActionR8.pointEnd kAlg phiAlg) f).map piAlg).comap i) = S)
    (hcardD : Nat.card (D ⧸ S) ∣ 3)
    (hnoncomm : ¬ IsMulCommutative (embedded action S))
    (hP : IsPGroup 2 P) (hcardP : Nat.card P = 2 ^ (e+1))
    (hfieldAction : action field = phiN) (hgraphAction : action graph = gammaN)
    {Label : Type} (series : Label → Set (Irr D))
    (hpartition : ∀ s t (psi : Irr D), psi ∈ series s → psi ∈ series t → s = t)
    (perm : O × P → Label → Label)
    (hperm : ∀ x t psi, psi ∈ series t →
      Irr.automorphism (action x) psi ∈ series (perm x t))
    (residue : ∀ ell : ℕ, ell.Prime → GlobalBrauerResidueConvention ell)
    (hSerre : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).SerreLatticeIndependenceInput)
    (hNavarro : ∀ (ell : ℕ) (hell : ell.Prime),
      letI : Fact ell.Prime := ⟨hell⟩
      (residue ell hell).NavarroStableTraceInput (normalN action))
    {Vdual Gdual : Type} [Group Vdual] [Group Gdual]
    (representative : Label → Gdual) (Fdual : Gdual →* Gdual)
    (semisimple : Gdual → Prop) (Good : ℕ → Prop)
    (hgoodE6 : ∀ ell : ℕ, ell.Prime → ell ≠ 2 → ell ≠ 3 → Good ell)
    (evaluate : (Fin 6 → ℤ) → Vdual →* Gdual) (zeta3 zeta6 : Vdual)
    (h3 : zeta3 ^ 3 = 1) (h6 : zeta6 ^ 6 = 1) (neutralIndex : Fin 3)
    (neutralB neutralZ neutralS : Gdual)
    (hneutralZ : neutralZ ∈ Subgroup.center Gdual) (hneutralZ3 : neutralZ ^ 3 = 1)
    (hneutral : neutralS = (MulAut.conj neutralB)
      (E6ZeroNeutralParameterOrderR56.neutralLift evaluate zeta3 zeta6 neutralIndex) * neutralZ)
    (hsemisimple : semisimple neutralS) (hdualFixed : Fdual neutralS = neutralS)

    (classOf : Gdual → Label)
    (jDualMap : Gdual →* JDual) (jDualParameter : jDualMap neutralS = jParameter)
    (jUpSeries : JDual → Set (Irr Gtilde))
    (jCanonicalSeries : ∀ t, J jParameter t ∈ jUpSeries jParameter)
    (jSeriesIsotypy : ∀ t : Gdual, semisimple t → Fdual t = t →
      ∀ theta ∈ jUpSeries (jDualMap t),
        ∃ psi ∈ series (classOf t), ∀ x, theta x = psi (piN x))
    (dualLine : (D ⧸ S →* ℂˣ) →* Gdual)
    (dualLineCentral : ∀ eta, dualLine eta ∈ Subgroup.center Gdual)
    (dualLineFixed : ∀ eta, Fdual (dualLine eta) = dualLine eta)
    (hSeriesTwist : ∀ (eta : D ⧸ S →* ℂˣ) (t : Gdual),
      semisimple t → Fdual t = t → ∀ theta : Irr D,
        theta ∈ series (classOf t) ↔
        theta.twist (eta.comp (QuotientGroup.mk' S)) ∈
          series (classOf (dualLine eta * t)))
    (hCentralSemisimple : ∀ z : Gdual, z ∈ Subgroup.center Gdual → z ^ 3 = 1 →
      ∀ t : Gdual, semisimple t → semisimple (z * t))
    (hConjugateSemisimple : ∀ g t : Gdual, semisimple t → semisimple ((MulAut.conj g) t))
    (hRepresentative : ∀ t : Gdual, semisimple t → Fdual t = t →
      ∃ g : Gdual, Fdual g = g ∧ representative (classOf t) = (MulAut.conj g) t)
    (componentOrder : ℕ) (hcomponent : componentOrder ∣ 3)
    (CEblocks : ∀ (ell : ℕ) (hell : ell.Prime),
      Label → Set (ModularBlocks.Block (residue ell hell).field D))
    (hblocks : ∀ (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis],
      (∀ psi : Irr D, ∃ d : ℕ, ∃ R : Representation Fbasis D (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n) → ∀ (ell : ℕ) (hell : ell.Prime) (t : Label),
      CEblocks ell hell t = E6ZeroRationalUpperR54.seriesBlocks (residue ell hell) Fbasis (series t))
    (hCEpublished : ∀ (Fbasis : IntermediateField ℚ ℂ) [NumberField Fbasis],
      (∀ psi : Irr D, ∃ d : ℕ, ∃ R : Representation Fbasis D (Fin d → Fbasis),
        ∀ n, (R.character n : ℂ) = psi n) →
      ∀ t : Label, semisimple (representative t) → Fdual (representative t) = representative t →
      ∀ (ell : ℕ) (hell : ell.Prime), Good ell → ell ≠ 2 →
      Nat.Coprime ell componentOrder → Nat.Coprime ell (orderOf (representative t)) →
      letI : Fact ell.Prime := ⟨hell⟩
      IsBasisOfLattice
        (fun i : Selected (series t) => fun n : PrimeRegularElement (G := D) ell =>
          selectedCharacter i n.val)
        (fun psi : ModularBlocks.brauerFunctions (K := ℂ) (Fact.out : ell.Prime)
          ((residue ell hell).primeRegularRootLift D) (CEblocks ell hell t) => psi.val.val)) :
    ∃ P : CyclotomicMatchedPairRealization Q chi chi.automorphismStabilizer,
      P.pair.alpha.field = cyclotomicField 24 ∧ P.pair.alpha.degree = 1 := by
  classical
  let BG := (primeBaseChange kAlg).obj BG2
  let iBG : BG ⟶ Galg := (primeBaseChange kAlg).map j2 ≫ eG.hom
  let FBG : End BG := (primeBaseChange kAlg).map F_BG2
  have hConstruct := E6OriginalPrimeImageDomainR67.original_prime_image_positive_domain
    kAlg G2 B02 Gm2 BG2 Galg Mfixed eG jB2 cocharacter invGm2 hNeg
    j2 F_G2 F_BG2 hPrimeNatural phiAlg hphi iM w n hpoint hn hFn B0 Tminus f (NeZero.pos f)
    V iB iV gammaV hBfactor hFolded hConjV hPinned multiplication hMultiplication
    hClosed hImage hPointLift hB0 hTminus hGeomFiniteType hGeomCompact hGeomSeparated
    hGeomReduced hGeomConnected hPrimeFiniteType hPrimeCompact hPrimeSeparated hFrobenius
  let psiBG : End BG := hConstruct.choose
  have hData := hConstruct.choose_spec
  have hPrimeBG : FiniteModelSteinbergR11.Domain (ZMod 2) kAlg BG FBG := hData.2.1
  have hBGF : iBG ≫ phiAlg = FBG ≫ iBG := hData.2.2.1
  have hBGPsi : iBG ≫ (GroupSchemeInnerEndR12.innerEnd kAlg Galg
      (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) * phiAlg) = psiBG ≫ iBG :=
    hData.2.2.2.1
  have hBimage : (E6O7GammaFixedLangRootR44.points kAlg Galg BG iBG).range = B0 ⊔ Tminus :=
    hData.2.2.2.2.1
  have hnActual : (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) ^ 2 = 1 :=
    hData.2.2.2.2.2.1
  have hFnActual : GroupSchemeFixedPointActionR8.pointEnd kAlg phiAlg
      (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) =
        E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w := hData.2.2.2.2.2.2.1
  letI : IsClosedImmersion iBG.hom.hom.left := hClosed
  letI : Mono iBG := GroupSchemeImageAutomorphismR8.inclusion_mono kAlg iBG
  have hPre := E6PreConjugationPositiveDomainR66.original_positive_domain
    kAlg Galg BG iBG phiAlg
    (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w)
    hnActual hFnActual FBG psiBG hBGF hBGPsi (ZMod 2) hPrimeBG f (NeZero.pos f)
  let psi := GroupSchemeInnerEndR12.innerEnd kAlg Galg
    (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) * phiAlg
  have hTcard := E6CharacteristicTwoTorusCardR66.original_torus_card
    kAlg Galg Tminus psi eT hInverseSquare
  have hfixed : ∀ z, F^[f] z = z → tau z = z → ∃ d, i d = z :=
    fun z hz _ => hDonto z hz
  obtain ⟨gLang, u0, t0, u, t, hgLang, hgGamma, hu0, ht0, huImage, htImage,
      hu, ht, hcomm, huB, htB, hFu, hFt, hgraphB, hLangB⟩ :=
    E6CharacteristicTwoSameLangGeometryR66.original_geometry
      kAlg Galg Mfixed iM K hLang phiAlg FM hDomain hFM gammaAlg hgamma w
      B0 Tminus Tplus hcentralBT hgammaB0 hgammaTminus hinterPre AtlasSp6 hAtlas
      D Z piAlg F tau hpiF hpiGamma hkerAlg hcube i hi f hfixed
      BG iBG (ZMod 2) (psiBG ^ f) hPre.2.2.1 hBimage hPre.2.2.2 eAtlas hTcard
  let c := MulAut.conj gLang
  let Bpre := B0 ⊔ Tminus
  let Bsc := Bpre.map c.toMonoidHom
  let Tsc := Tplus.map c.toMonoidHom
  let B := Bpre.map (piAlg.comp c.toMonoidHom)
  let Fsc := GroupSchemeFixedPointActionR8.pointEnd kAlg phiAlg
  let tauSc := (GroupSchemeFixedPointActionR8.pointAut kAlg gammaAlg).toMonoidHom
  let piG := piAlg
  have hB : Bsc.map piG = B := by
    dsimp [Bsc, B, piG]
    rw [Subgroup.map_map]
  have htransport (x : AlgebraicSchemeActionR8.base kAlg ⟶ Galg.X) :
      Fsc (c x) = c (GroupSchemeFixedPointActionR8.pointEnd kAlg psi x) := by
    have hs : phiAlg * GroupSchemeInnerEndR12.innerEnd kAlg Galg gLang =
        GroupSchemeInnerEndR12.innerEnd kAlg Galg gLang * psi :=
      GroupSchemeLangConjugateR12.lang_intertwines kAlg Galg phiAlg
        (E6O7GammaFixedLangRootR44.points kAlg Galg Mfixed iM w) gLang hgLang
    have hx := congrArg (fun q : End Galg => x ≫ q.hom.hom) hs
    change x ≫ ((GroupSchemeInnerEndR12.innerEnd kAlg Galg gLang).hom.hom ≫
      phiAlg.hom.hom) = x ≫ (psi.hom.hom ≫
      (GroupSchemeInnerEndR12.innerEnd kAlg Galg gLang).hom.hom) at hx
    have hpoints : GroupSchemeFixedPointActionR8.pointEnd kAlg phiAlg
      (GroupSchemeFixedPointActionR8.pointEnd kAlg
        (GroupSchemeInnerEndR12.innerEnd kAlg Galg gLang) x) =
      GroupSchemeFixedPointActionR8.pointEnd kAlg
        (GroupSchemeInnerEndR12.innerEnd kAlg Galg gLang)
        (GroupSchemeFixedPointActionR8.pointEnd kAlg psi x) := by
      change (x ≫ (GroupSchemeInnerEndR12.innerEnd kAlg Galg gLang).hom.hom) ≫
        phiAlg.hom.hom = (x ≫ psi.hom.hom) ≫
        (GroupSchemeInnerEndR12.innerEnd kAlg Galg gLang).hom.hom
      simpa only [Category.assoc] using hx
    change GroupSchemeFixedPointActionR8.pointEnd kAlg phiAlg (gLang * x * gLang⁻¹) =
      gLang * GroupSchemeFixedPointActionR8.pointEnd kAlg psi x * gLang⁻¹
    simpa only [GroupSchemeInnerEndR12.innerEnd_point] using hpoints
  have hpsiB (x : AlgebraicSchemeActionR8.base kAlg ⟶ Galg.X) (hx : x ∈ Bpre) :
      GroupSchemeFixedPointActionR8.pointEnd kAlg psi x ∈ Bpre := by
    have hxrange : x ∈ (E6O7GammaFixedLangRootR44.points kAlg Galg BG iBG).range := by
      rw [hBimage]; exact hx
    obtain ⟨y, rfl⟩ := hxrange
    rw [E6O7GammaFixedLangRootR44.points_frobenius kAlg Galg BG iBG psi psiBG hBGPsi]
    change E6O7GammaFixedLangRootR44.points kAlg Galg BG iBG
      (GroupSchemeFixedPointActionR8.pointEnd kAlg psiBG y) ∈ B0 ⊔ Tminus
    rw [← hBimage]
    exact ⟨GroupSchemeFixedPointActionR8.pointEnd kAlg psiBG y, rfl⟩
  have hFBsc : ∀ x ∈ Bsc, Fsc x ∈ Bsc := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hx
    change Fsc (c b) ∈ Bsc
    rw [htransport]
    exact Subgroup.mem_map.mpr ⟨_, hpsiB b hb, rfl⟩
  have hgraphPre (x : AlgebraicSchemeActionR8.base kAlg ⟶ Galg.X) (hx : x ∈ Bpre) :
      GroupSchemeFixedPointActionR8.pointAut kAlg gammaAlg x = x := by
    have hh : Bpre ≤ (GroupSchemeFixedPointActionR8.pointAut kAlg gammaAlg).toMonoidHom.eqLocus
        (MonoidHom.id _) := sup_le hgammaB0 hgammaTminus
    exact hh hx
  have htBsc : ∀ x ∈ Bsc, tauSc x = x := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hx
    change GroupSchemeFixedPointActionR8.pointAut kAlg gammaAlg (gLang * b * gLang⁻¹) =
      gLang * b * gLang⁻¹
    simp only [map_mul, map_inv, hgGamma, hgraphPre b hb]
  have hkerG : ∀ x, piG x = 1 → x ∈ Tsc := by
    intro x hx
    change piAlg x = 1 at hx
    have hh : piAlg (c.symm x) = 1 := by
      change piAlg (gLang⁻¹ * x * gLang) = 1
      simp only [map_mul, map_inv, hx, mul_one, inv_mul_cancel]
    exact Subgroup.mem_map.mpr ⟨c.symm x, hkerAlg _ hh, c.apply_symm_apply x⟩
  have h2primary : ∀ x, x ∈ Bsc → x ∈ Tsc → ∃ r : ℕ, x ^ (2 ^ r) = 1 := by
    intro x hxB hxT
    obtain ⟨b, hb, hbx⟩ := Subgroup.mem_map.mp hxB
    obtain ⟨v, hv, hvx⟩ := Subgroup.mem_map.mp hxT
    have hbv : b = v := c.injective (hbx.trans hvx.symm)
    have hb1 := hinterPre b hb (hbv.symm ▸ hv)
    refine ⟨0, ?_⟩
    simp only [pow_zero, pow_one, ← hbx, hb1, map_one]
  let Tg := originalTorus Tplus piAlg i gLang
  have hTorusBindings := conjugated_torus_bindings Bpre Tplus piAlg i hi gLang
    hkerAlg hcentralDiag hinterPre
  letI : IsMulCommutative Tg := hTorusBindings.1
  have hLangPre := square_torus_lang kAlg Tplus eTplus
    (GroupSchemeFixedPointActionR8.pointEnd kAlg psi) hTplusSquare f (NeZero.pos f)
  have hLangTsc : ∀ a ∈ Tsc, ∃ v ∈ Tsc, v⁻¹ * Fsc^[f] v = a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp ha
    obtain ⟨v, hv, hvLang⟩ := hLangPre b hb
    have hsemi : Function.Semiconj c (GroupSchemeFixedPointActionR8.pointEnd kAlg psi) Fsc :=
      fun x => (htransport x).symm
    refine ⟨c v, Subgroup.mem_map.mpr ⟨v, hv, rfl⟩, ?_⟩
    change (c v)⁻¹ * Fsc^[f] (c v) = c b
    rw [← hsemi.iterate_right f v, ← map_inv, ← map_mul, hvLang]
  let boundary := QuotientGroup.mk' S
  let torus : Tg →* D := Tg.subtype
  let connecting := boundary.comp torus
  have hkerS : boundary.ker = S := QuotientGroup.ker_mk' S
  have hnaturality : boundary.comp torus = connecting := rfl
  have honto : Function.Surjective connecting := by
    have hh := torus_quotient_onto S piAlg hpiAlgOnto Fsc F hpiF i f
      hDfixed hDonto Tsc hkerG hLangTsc hSmodel
    change Function.Surjective ((QuotientGroup.mk' S).comp
      (((Tplus.map c.toMonoidHom).map piAlg).comap i).subtype) at hh
    rw [Subgroup.map_map] at hh
    exact hh
  let threeSylow : Sylow 3 Tg := Classical.choice inferInstance
  let Delta : Subgroup D := (threeSylow : Subgroup Tg).map torus
  letI : IsMulCommutative Delta := IsMulCommutative.of_comm (by
    intro a b
    apply Subtype.ext
    obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.mp a.property
    obtain ⟨y, hy, hyb⟩ := Subgroup.mem_map.mp b.property
    have hh := congrArg torus (mul_comm x y)
    simpa only [Subgroup.coe_mul, map_mul, hxa, hyb] using hh)
  have hDelta : (threeSylow : Subgroup Tg).map torus = Delta := rfl
  have hDeltaT : Delta ≤ Tg := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hd
    exact x.property
  have hcentralB : ∀ z ∈ B, ∀ d ∈ Delta, Commute z (i d) :=
    fun z hz d hd => hTorusBindings.2.1 z hz d (hDeltaT hd)
  have hinter : B ⊓ Delta.map i = ⊥ := by
    apply le_antisymm ?_ bot_le
    have hh : B ⊓ Delta.map i ≤ B ⊓ Tg.map i :=
      inf_le_inf_left B (Subgroup.map_mono hDeltaT)
    exact hh.trans (le_of_eq hTorusBindings.2.2)
  have hfieldDelta : ∀ d ∈ Delta, action field d = d ^ 2 := by
    intro d hd
    obtain ⟨v, hv, hvd⟩ := Subgroup.mem_map.mp (hDeltaT hd)
    change piAlg (c v) = i d at hvd
    apply hi
    calc
      i (action field d) = F (i d) := hcompat d
      _ = F (piAlg (c v)) := congrArg F hvd.symm
      _ = piAlg (Fsc (c v)) := (hpiF _).symm
      _ = piAlg (c (GroupSchemeFixedPointActionR8.pointEnd kAlg psi v)) :=
        congrArg piAlg (htransport v)
      _ = piAlg (c (v ^ 2)) := congrArg (fun x => piAlg (c x)) (hTplusSquare v hv)
      _ = (piAlg (c v)) ^ 2 := by rw [map_pow, map_pow]
      _ = i (d ^ 2) := by rw [hvd, map_pow]
  have hgraphDelta : ∀ d ∈ Delta, action graph d = d⁻¹ := by
    intro d hd
    obtain ⟨v, hv, hvd⟩ := Subgroup.mem_map.mp (hDeltaT hd)
    change piAlg (c v) = i d at hvd
    have hgammaCv : tauSc (c v) = c v⁻¹ := by
      change GroupSchemeFixedPointActionR8.pointAut kAlg gammaAlg
        (gLang * v * gLang⁻¹) = gLang * v⁻¹ * gLang⁻¹
      simp only [map_mul, map_inv, hgGamma, hTplusGamma v hv]
    apply hi
    calc
      i (action graph d) = tau (i d) := hgraph d
      _ = tau (piAlg (c v)) := congrArg tau hvd.symm
      _ = piAlg (tauSc (c v)) := (hpiGamma _).symm
      _ = piAlg (c v⁻¹) := congrArg piAlg hgammaCv
      _ = (piAlg (c v))⁻¹ := by rw [map_inv, map_inv]
      _ = i d⁻¹ := by rw [hvd, map_inv]
  let C := D ⧸ S
  have hcard : Nat.card C ∣ 3 := hcardD
  have hupper := E6ZeroOrientedJordanInputsR57.cubic_field_bound
    unipotent hinjective hrational hU coefficientLabel hlabel jParameter hs hcommon
    J hT exponent hcoprime hroot hSV zeta hzeta label0
  have hconjugate := E6ZeroOrientedJordanInputsR57.conjugate_value
    unipotent hinjective hrational hU coefficientLabel hlabel jParameter hs hcommon
    J hT exponent hcoprime hroot hSV zeta hzeta dualTorus hsTorus
    conjugationLabel hconjugation v hvTorus hvs hflip label0
  have hfieldValues : (∀ t, J jParameter label0 (phiT t) = J jParameter label0 t) ∨
      (∀ t, J jParameter label0 (phiT t) = J jParameter (flip label0) t) :=
    Or.inr (fun t => (E6ZeroOrientedJordanInputsR57.field_value jParameter hs J
      dualTorus hsTorus conjugationLabel hconjugation v hvTorus hvs hflip
      phiT 2 hfieldJ label0 t).2 (by decide))
  obtain ⟨htrace,hchiRational,hphi,hgamma⟩ :=
    E6ZeroOriginalRepeatedCharacterR59.prescribed_repeated_inputs
      M Eset (J jParameter) hfamily unipotent uniform hinjective label0 hrepeated hmoved
      piN S himage pi eQM hCoverSquare (rhoFamily label0) (hinflateN label0) chi hStep3
      hupper hconjugate phiT gammaT phiN gammaN hphiN hgammaN hfieldValues
      (E6ZeroOrientedJordanInputsR57.graph_value jParameter J gammaT hgraphJ label0)
  let theta : Irr S := Irr.ofOrdinary (simpleCharacter S pi hpi hkerQ chi hcentral)
  have hrestriction (s : S) : (rhoFamily label0).character (s : D) = theta s := by
    obtain ⟨q,rfl⟩ := hpi s
    exact (htrace q).symm.trans (simpleCharacter_apply S pi hpi hkerQ chi hcentral q).symm
  let rhoCan : CharacterExtensions S theta := ⟨Irr.ofOrdinary (rhoFamily label0), hrestriction⟩
  have hdiagonal : ∀ d : D, ∀ s : S,
      (simpleCharacter S pi hpi hkerQ chi hcentral).character (conjugationAction S d s) =
        (simpleCharacter S pi hpi hkerQ chi hcentral).character s := by
    intro d s
    change theta (conjugationAction S d s) = theta s
    rw [← hrestriction, ← hrestriction]
    exact (rhoFamily label0).character_conj (s : D) d
  -- The exact outer-coordinate generation and action preservation give all actors.
  have houterFixed : ∀ x : O × P, ∀ s : S,
      (rhoFamily label0).character (action x (s : D)) = (rhoFamily label0).character s := by
    let H : Subgroup (O × P) :=
      { carrier := {x | ∀ s : S, (rhoFamily label0).character (action x (s : D)) =
            (rhoFamily label0).character s}
        one_mem' := by intro s; simp
        mul_mem' := by
          intro x y hx hy s
          let sy := CharacterExtensions.subgroupAut S (action y) (hmap y) s
          change (rhoFamily label0).character (action (x*y) (s:D)) = _
          rw [map_mul, MulAut.mul_apply]
          exact (hx sy).trans (hy s)
        inv_mem' := by
          intro x hx s
          let sx := CharacterExtensions.subgroupAut S (action x⁻¹) (hmap x⁻¹) s
          have h := hx sx
          change (rhoFamily label0).character (action x (action x⁻¹ (s:D))) =
            (rhoFamily label0).character (action x⁻¹ (s:D)) at h
          simpa only [map_inv, MulAut.apply_inv_self] using h.symm }
    have hfH : field ∈ H := by
      intro s
      rw [hfieldAction]
      exact hphi s
    have hgH : graph ∈ H := by
      intro s
      rw [hgraphAction]
      exact hgamma s
    intro x
    let k := (coords x).1.toAdd.val
    let l := (coords x).2.toAdd.val
    have hx : x = field ^ k * graph ^ l := by
      apply coords.injective
      rw [map_mul, map_pow, map_pow, hfieldCoord, hgraphCoord]
      apply Prod.ext
      · change (coords x).1 = Multiplicative.ofAdd (1 : ZMod f) ^ k * 1 ^ l
        rw [one_pow, mul_one, ← ofAdd_nsmul, Nat.smul_one_eq_cast, ZMod.natCast_zmod_val, _root_.ofAdd_toAdd]
      · change (coords x).2 = 1 ^ k * Multiplicative.ofAdd (1 : ZMod 2) ^ l
        rw [one_pow, one_mul, ← ofAdd_nsmul, Nat.smul_one_eq_cast, ZMod.natCast_zmod_val, _root_.ofAdd_toAdd]
    exact (hx.symm ▸ H.mul_mem (H.pow_mem hfH k) (H.pow_mem hgH l))
  have hchiFixed : ∀ x q, chi.character (chiLift x q) = chi.character q := by
    intro x q
    rw [htrace, htrace, hchiLift]
    exact houterFixed x (pi q)
  obtain ⟨rhoStar,hrealStar,hfieldStar,hbotStar,hfixedStar,huniqueStar⟩ :=
    E6ZeroDiagonalFixedRhoR56.exists_original_rho S pi hpi hkerQ chi hcentral
      hchiRational hoddD hD hdiagonal action hmap chiLift hchiLift hchiFixed
  obtain ⟨eta,heta,_⟩ := CharacterExtensions.existsUnique_twist S theta rhoCan rhoStar
  have hcanSeries : rhoCan.val ∈ series (classOf neutralS) := by
    have hj : J jParameter label0 ∈ jUpSeries (jDualMap neutralS) := by
      rw [jDualParameter]
      exact jCanonicalSeries label0
    obtain ⟨psi,hpsi,hpsiInflate⟩ := jSeriesIsotypy neutralS hsemisimple hdualFixed
      (J jParameter label0) hj
    have heq : psi = rhoCan.val := by
      apply Irr.ext
      intro d
      obtain ⟨t,rfl⟩ := hpiN d
      exact (hpsiInflate t).symm.trans (hinflateN label0 t)
    exact heq ▸ hpsi
  have hetacube : eta ^ 3 = 1 := by
    letI : Finite C := Finite.of_surjective connecting honto
    have hC (c : C) : c ^ 3 = 1 :=
      (orderOf_dvd_iff_pow_eq_one).mp ((orderOf_dvd_natCard c).trans hcard)
    apply MonoidHom.ext
    intro x
    obtain ⟨d,rfl⟩ := QuotientGroup.mk'_surjective S x
    have hd : d ^ 3 ∈ S := by
      rw [← hkerS, MonoidHom.mem_ker, map_pow]
      exact hC (boundary d)
    have hq : (QuotientGroup.mk' S d) ^ 3 = 1 := by
      rw [← map_pow, QuotientGroup.mk'_apply]
      exact (QuotientGroup.eq_one_iff _).mpr hd
    change eta (QuotientGroup.mk' S d) ^ 3 = 1
    rw [← map_pow, hq, map_one]
  let z := dualLine eta
  have hz : z ∈ Subgroup.center Gdual := dualLineCentral eta
  have hz3 : z ^ 3 = 1 := by rw [← map_pow, hetacube, map_one]
  let shifted := z * neutralS
  have hshiftSemi : semisimple shifted := hCentralSemisimple z hz hz3 neutralS hsemisimple
  have hshiftFixed : Fdual shifted = shifted := by
    change Fdual (dualLine eta * neutralS) = dualLine eta * neutralS
    rw [map_mul, dualLineFixed, hdualFixed]
  have htwist : rhoCan.val.twist (eta.comp (QuotientGroup.mk' S)) = rhoStar.val := by
    apply Irr.ext
    intro d
    have he := congrArg (fun X : CharacterExtensions S theta => X d) heta
    simpa only [Irr.twist_apply, MonoidHom.comp_apply, CharacterExtensions.smul_apply] using he
  have hocc : rhoStar.val ∈ series (classOf shifted) := by
    rw [← htwist]
    exact (hSeriesTwist eta neutralS hsemisimple hdualFixed rhoCan.val).mp hcanSeries
  obtain ⟨g,hgFixed,hrep⟩ := hRepresentative shifted hshiftSemi hshiftFixed
  let chosen := (MulAut.conj g) shifted
  have hchosenSemi : semisimple chosen := hConjugateSemisimple g shifted hshiftSemi
  have hchosenFixed : Fdual chosen = chosen := by
    change Fdual (g * shifted * g⁻¹) = g * shifted * g⁻¹
    rw [map_mul, map_mul, map_inv, hgFixed, hshiftFixed]
  have hzNeutral : neutralZ * z ∈ Subgroup.center Gdual :=
    (Subgroup.center Gdual).mul_mem hneutralZ hz
  have hzNeutral3 : (neutralZ * z) ^ 3 = 1 := by
    have hc : Commute neutralZ z := Subgroup.mem_center_iff.mp hz neutralZ
    rw [hc.mul_pow, hneutralZ3, hz3, one_mul]
  have hchosenNeutral : chosen = (MulAut.conj (g * neutralB))
      (E6ZeroNeutralParameterOrderR56.neutralLift evaluate zeta3 zeta6 neutralIndex) *
        (neutralZ * z) := by
    let a := E6ZeroNeutralParameterOrderR56.neutralLift evaluate zeta3 zeta6 neutralIndex
    have hzs : z * neutralS = neutralS * z :=
      (Subgroup.mem_center_iff.mp hz neutralS).symm
    have hshift : shifted = (MulAut.conj neutralB) a * (neutralZ * z) := by
      change z * neutralS = _
      rw [hzs, hneutral, mul_assoc]
    have hcentralConj : (MulAut.conj g) (neutralZ * z) = neutralZ * z := by
      change g * (neutralZ * z) * g⁻¹ = neutralZ * z
      rw [(Subgroup.mem_center_iff.mp hzNeutral g)]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
    have hcompose : (MulAut.conj g) ((MulAut.conj neutralB) a) =
        (MulAut.conj (g * neutralB)) a := by
      simp only [MulAut.conj_apply, mul_inv_rev]
      group
    change (MulAut.conj g) shifted = _
    rw [hshift, map_mul, hcentralConj, hcompose]
  obtain ⟨Fbasis,hFbasis,hmodels⟩ := E6ZeroNeutralCoefficientModelsR57.exists_field_models hD
  letI : NumberField Fbasis := hFbasis
  simpa only [Nat.mul_one] using
    (E6ZeroNeutralTwoMatchedR57.two_split_from_original_series
      S action pi hpi hkerQ chi hcentral rhoStar hrealStar hchiRational hoddD hD
      hdiagonal hmap chiLift hchiLift hchiFixed Nt quot hquot quotN hquotN hsquare hkernel hCS
      F tau i hi field graph hcompat hgraph houter f e m hf coords
      hfieldCoord hO hL hA hpower hfixed B hgraphB hLangB htF u t hu ht hcomm huB htB hFu hFt hgraphCoord
      jAut hjAut hjAutSurj hconj lift hlift hSub hBB hBU Fsc tauSc
      piG hpiF Bsc Tsc hB hFBsc htBsc hkerG hcube h2primary hSmodel Delta hcentralB hinter
      boundary torus connecting hkerS hnaturality honto hcard threeSylow hDelta hnoncomm
      hfieldDelta hgraphDelta hP hcardP
      series (classOf shifted) hocc hpartition perm hperm Fbasis residue hSerre hNavarro
      representative Fdual semisimple Good hgoodE6 evaluate zeta3 zeta6 h3 h6 neutralIndex
      (g * neutralB) (neutralZ * z) chosen hzNeutral hzNeutral3 hchosenNeutral hrep
      hchosenSemi hchosenFixed componentOrder hcomponent hmodels CEblocks
      (hblocks Fbasis hmodels) (hCEpublished Fbasis))

end Feit.E6ZeroRepeatedTwoSplitPrimeImageGivenR67
