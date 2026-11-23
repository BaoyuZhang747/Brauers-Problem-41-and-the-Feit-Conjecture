import Feit.TrialityOriginalPrimarySchemeSourceR50

/-! The actual T3 primary source normal action is the literal two-sided
translation action on the same quotient fibre. The lower point map is
computed from the original subgroupOf/intersection coordinates. Auxiliary
normalizing automorphisms do not change the scheme map: quotient descent
depends only on its point translations. No trace or action equality is input.
Actual rotated-product identification and normal-only DL application remain
separate. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalNormalTranslationR50
open AlgebraicSchemeActionR8 HomogeneousQuotientTranslationsR8
open ClassicalCompactSupportInterfaceR8 TrialityOriginalPrimarySchemeSourceR50
local instance overFiniteLimits (k : Type) [Field k] : HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] : HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

section SymbolicReindex
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousLangFiberR8
variable (k : Type) [Field k]
  {G U V : Grp (Over (Spec (CommRingCat.of k)))} (i : U ⟶ G) (j : V ⟶ G)
  (Q : QuotientData k G U i) (R : QuotientData k G V j)
  (W : QuotientData k G (GroupSchemeIntersectionR8.group k i j)
    (GroupSchemeIntersectionR8.inclusion k i j))
  (orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient)
  (ho : W.quotientMap ≫ orbit = prod.lift Q.quotientMap R.quotientMap)
  (F : G ⟶ G) (step : U ⟶ V) (hstep : i ≫ F = step ≫ j)

private theorem translate_same (a b : base k ⟶ G.X)
    (s t : U ⟶ U) (hs : Normalizes k (i:=i) b s) (ht : Normalizes k (i:=i) b t) :
    translate k Q a b s hs = translate k Q a b t ht := by
  apply HomogeneousQuotientDescentR8.hom_ext k Q Q.quotient
  exact (translate_fac k Q a b s hs).trans (translate_fac k Q a b t ht).symm

variable {N M L : Type} [Group N] [Group M] [Group L]
  (a : N →* (base k ⟶ G.X)) (b : M →* (base k ⟶ G.X)) (e : L →* M)
  (s : M → Aut U) (t : M → Aut V)
  (hs : ∀ m, Normalizes k (i:=i) (b m) (s m).hom)
  (ht : ∀ m, Normalizes k (i:=j) (b m) (t m).hom)
  (s' : L → Aut U) (t' : L → Aut V)
  (hs' : ∀ l, Normalizes k (i:=i) ((b.comp e) l) (s' l).hom)
  (ht' : ∀ l, Normalizes k (i:=j) ((b.comp e) l) (t' l).hom)
  (haF : ∀ n, a n ≫ F.hom.hom = a n)
  (hbF : ∀ m, b m ≫ F.hom.hom = b m)

private theorem quotient_reindex (x : N × L) :
    (HomogeneousLangTranslationActionR8.quotientAction k i Q a b s hs (x.1,e x.2)).hom =
      (HomogeneousLangTranslationActionR8.quotientAction k i Q a (b.comp e) s' hs' x).hom :=
  translate_same k i Q (a x.1) (b (e x.2)) (s (e x.2)).hom (s' x.2).hom
    (hs (e x.2)) (hs' x.2)

private theorem orbit_reindex (x : N × L) :
    (HomogeneousLangTranslationActionR8.intersectionAction k i j W a b s t hs ht
      (x.1,e x.2)).hom =
      (HomogeneousLangTranslationActionR8.intersectionAction k i j W a (b.comp e)
        s' t' hs' ht' x).hom :=
  translate_same k (GroupSchemeIntersectionR8.inclusion k i j) W (a x.1) (b (e x.2))
    (GroupSchemeIntersectionNormalizerR8.automorphism k i j (b (e x.2))
      (s (e x.2)) (t (e x.2)) (hs (e x.2)) (ht (e x.2))).hom
    (GroupSchemeIntersectionNormalizerR8.automorphism k i j ((b.comp e) x.2)
      (s' x.2) (t' x.2) (hs' x.2) (ht' x.2)).hom
    (GroupSchemeIntersectionNormalizerR8.automorphism_normalizes k i j (b (e x.2))
      (s (e x.2)) (t (e x.2)) (hs (e x.2)) (ht (e x.2)))
    (GroupSchemeIntersectionNormalizerR8.automorphism_normalizes k i j ((b.comp e) x.2)
      (s' x.2) (t' x.2) (hs' x.2) (ht' x.2))

private theorem action_reindex (x : N × L) :
    HomogeneousLangTranslationActionR8.action k i j Q R W orbit ho F step hstep
      a b s t hs ht haF hbF (x.1,e x.2) =
    HomogeneousLangTranslationActionR8.action k i j Q R W orbit ho F step hstep
      a (b.comp e) s' t' hs' ht' haF (fun l => hbF (e l)) x := by
  let a₀ := HomogeneousLangTranslationActionR8.quotientAction k i Q a b s hs
  let a₁ := HomogeneousLangTranslationActionR8.quotientAction k i Q a (b.comp e) s' hs'
  let o₀ := HomogeneousLangTranslationActionR8.intersectionAction k i j W a b s t hs ht
  let o₁ := HomogeneousLangTranslationActionR8.intersectionAction k i j W a (b.comp e)
    s' t' hs' ht'
  let p₀ := HomogeneousLangTranslationActionR8.productAction k i j Q R a b s t hs ht
  let p₁ := HomogeneousLangTranslationActionR8.productAction k i j Q R a (b.comp e)
    s' t' hs' ht'
  let g₀ := HomogeneousLangTranslationActionR8.graph_square k i j Q R F step hstep
    a b s t hs ht haF hbF
  let g₁ := HomogeneousLangTranslationActionR8.graph_square k i j Q R F step hstep
    a (b.comp e) s' t' hs' ht' haF (fun l => hbF (e l))
  let r₀ := HomogeneousLangTranslationActionR8.orbit_square k i j Q R W orbit ho
    a b s t hs ht
  let r₁ := HomogeneousLangTranslationActionR8.orbit_square k i j Q R W orbit ho
    a (b.comp e) s' t' hs' ht'
  apply Aut.ext
  apply HomogeneousLangDiagramActionR8.hom_ext k Q R F step hstep orbit
  · have h₀ := HomogeneousLangDiagramActionR8.action_toOrbit k Q R F step hstep orbit
      a₀ o₀ p₀ g₀ r₀ (x.1,e x.2)
    have h₁ := HomogeneousLangDiagramActionR8.action_toOrbit k Q R F step hstep orbit
      a₁ o₁ p₁ g₁ r₁ x
    exact h₀.trans ((congrArg (fun f => toOrbit k Q R F step hstep orbit ≫ f)
      (orbit_reindex k i j W a b e s t hs ht s' t' hs' ht' x)).trans h₁.symm)
  · have h₀ := HomogeneousLangDiagramActionR8.action_toQuotient k Q R F step hstep orbit
      a₀ o₀ p₀ g₀ r₀ (x.1,e x.2)
    have h₁ := HomogeneousLangDiagramActionR8.action_toQuotient k Q R F step hstep orbit
      a₁ o₁ p₁ g₁ r₁ x
    exact h₀.trans ((congrArg (fun f => toQuotient k Q R F step hstep orbit ≫ f)
      (quotient_reindex k i Q a b e s hs s' hs' x)).trans h₁.symm)
end SymbolicReindex

variable {k : Type} [Field k] {A : Type} [Group A]
  (N B : Subgroup A) [N.Normal] (D : SchemeData k N B)

def lowerPoint : N.subgroupOf B →* (base k ⟶ D.G.X) :=
  D.point.comp ((HomogeneousLangFiberProductActionR8.normalToN N B).comp
    (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N B).toMonoidHom)

theorem lowerPoint_fixed (m : N.subgroupOf B) :
    lowerPoint N B D m ≫ D.F.hom.hom = lowerPoint N B D m :=
  D.fixed_point _

variable
  (cU : N.subgroupOf B → Aut D.U) (cV : N.subgroupOf B → Aut D.V)
  (hU : ∀ m, Normalizes k (i:=D.i) (lowerPoint N B D m) (cU m).hom)
  (hV : ∀ m, Normalizes k (i:=D.j) (lowerPoint N B D m) (cV m).hom)

def translationAction : (N × N.subgroupOf B) →* Aut (geometry N B D).obj :=
  HomogeneousLangTranslationActionR8.action k D.i D.j D.Q D.R D.W
    D.orbit D.orbit_square D.F D.step D.step_square D.point (lowerPoint N B D)
    cU cV hU hV D.fixed_point (lowerPoint_fixed N B D)

set_option backward.isDefEq.respectTransparency false in
/-- Same source maps and same quotient descent, with no independently
chosen identification of the cohomology actions. -/
theorem original_normal_translation (x : N × N.subgroupOf B) :
    normalAction N B D x = translationAction N B D cU cV hU hV x := by
  exact action_reindex k D.i D.j D.Q D.R D.W D.orbit D.orbit_square
    D.F D.step D.step_square D.point
    (D.point.comp (HomogeneousLangFiberProductActionR8.normalToN N B))
    (CoprimeMultiplicitySourceGeometryR2.intersectionEquiv N B).toMonoidHom
    (fun m => D.radical (HomogeneousLangFiberProductActionR8.normalToB N B m))
    (fun m => D.image (HomogeneousLangFiberProductActionR8.normalToB N B m))
    (fun m => HomogeneousLangFiberProductActionR8.normalizes_of_inner k D.point D.ambient
      D.radical D.radical_square (HomogeneousLangFiberProductActionR8.normalToN N B m)
      (HomogeneousLangFiberProductActionR8.normalToB N B m) (D.inner m))
    (fun m => HomogeneousLangFiberProductActionR8.normalizes_of_inner k D.point D.ambient
      D.image D.image_square (HomogeneousLangFiberProductActionR8.normalToN N B m)
      (HomogeneousLangFiberProductActionR8.normalToB N B m) (D.inner m))
    cU cV hU hV D.fixed_point
    (fun m => D.fixed_point (HomogeneousLangFiberProductActionR8.normalToN N B m)) x

variable {p : ℕ} (C : PublishedCompactSupport k p) (ell : CoefficientPrime p)

/-- This is normal-product trace equality only. -/
theorem original_normal_translation_trace (x : N × N.subgroupOf B) :
    eulerTrace C (geometry N B D) ell (normalAction N B D) x =
      eulerTrace C (geometry N B D) ell (translationAction N B D cU cV hU hV) x := by
  have h : normalAction N B D = translationAction N B D cU cV hU hV := by
    apply MonoidHom.ext
    exact original_normal_translation N B D cU cV hU hV
  rw [h]

set_option pp.maxSteps 20000 in
#check lowerPoint
set_option pp.maxSteps 20000 in
#check original_normal_translation
set_option pp.maxSteps 20000 in
#check original_normal_translation_trace
end Feit.TrialityOriginalNormalTranslationR50
