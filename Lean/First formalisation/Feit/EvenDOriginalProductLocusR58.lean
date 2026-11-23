import Feit.EvenDOriginalProductQuotientsR58
import Feit.HomogeneousLangTranslationActionR8

/-! The actual product parabolic factorization reindexes the SAME selected
radical and full-intersection quotients. Equality induction transports their
Lang pullback, both projections and the original translation action together.
The original R, positive endomorphism, subgroup step and point maps are retained.
No quotient is selected again and no trace equality is an input or conclusion.
The original six regularity proofs and common dual/series attachment remain
subsequent applications of this exact scheme isomorphism. -/
noncomputable section
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.EvenDOriginalProductLocusR58
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open EvenDTrialityVaryingImagesR55 EvenDOriginalProductModelsR58
open EvenDOriginalProductQuotientsR58 HomogeneousQuotientFiniteProductR8
open HomogeneousQuotientIntersectionMapR8 HomogeneousLangFiberR8
open HomogeneousQuotientTranslationsR8

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

variable {k : Type} [Field k]

/- These local casts are the literal h.symm transports in the public parent.
Their bodies are written here rather than referring to generated private names. -/
private def reindexQ {G U : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (Q : QuotientData k G U i0) :
    QuotientData k G U i1 := h.symm ▸ Q

private def reindexP {G U V : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (j : V ⟶ G)
    (P : QuotientData k G (pullback i0 j) (pullback.fst i0 j ≫ i0)) :
    QuotientData k G (pullback i1 j) (pullback.fst i1 j ≫ i1) := h.symm ▸ P

private def reindexQIso {G U : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (Q : QuotientData k G U i0) :
    (reindexQ h Q).quotient ≅ Q.quotient :=
  eqToIso (by cases h; rfl)

private def reindexPIso {G U V : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (j : V ⟶ G)
    (P : QuotientData k G (pullback i0 j) (pullback.fst i0 j ≫ i0)) :
    (reindexP h j P).quotient ≅ P.quotient :=
  eqToIso (by cases h; rfl)

private theorem reindexSquare {G U V : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (j : V ⟶ G)
    (F : End G) (u : U ⟶ V) (hu : i0 ≫ F = u ≫ j) :
    i1 ≫ F = u ≫ j :=
  (congrArg (fun i => i ≫ F) h).trans hu

private def reindexLocusIso {G U V : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (j : V ⟶ G)
    (Q : QuotientData k G U i0) (R : QuotientData k G V j)
    (P : QuotientData k G (pullback i0 j) (pullback.fst i0 j ≫ i0))
    (F : End G) (u : U ⟶ V) (hu : i0 ≫ F = u ≫ j) :
    locus k (reindexQ h Q) R F u (reindexSquare h j F u hu)
      (orbit k i1 j (reindexQ h Q) R (reindexP h j P)) ≅
    locus k Q R F u hu (orbit k i0 j Q R P) := by
  cases h
  exact Iso.refl _

private theorem reindex_toQuotient {G U V : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (j : V ⟶ G)
    (Q : QuotientData k G U i0) (R : QuotientData k G V j)
    (P : QuotientData k G (pullback i0 j) (pullback.fst i0 j ≫ i0))
    (F : End G) (u : U ⟶ V) (hu : i0 ≫ F = u ≫ j) :
    (reindexLocusIso h j Q R P F u hu).hom ≫
        toQuotient k Q R F u hu (orbit k i0 j Q R P) =
      toQuotient k (reindexQ h Q) R F u (reindexSquare h j F u hu)
        (orbit k i1 j (reindexQ h Q) R (reindexP h j P)) ≫ (reindexQIso h Q).hom := by
  cases h
  change 𝟙 _ ≫ toQuotient k Q R F u hu (orbit k i0 j Q R P) =
    toQuotient k Q R F u hu (orbit k i0 j Q R P) ≫ 𝟙 _
  simp only [Category.comp_id, Category.id_comp]

private theorem reindex_toOrbit {G U V : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (j : V ⟶ G)
    (Q : QuotientData k G U i0) (R : QuotientData k G V j)
    (P : QuotientData k G (pullback i0 j) (pullback.fst i0 j ≫ i0))
    (F : End G) (u : U ⟶ V) (hu : i0 ≫ F = u ≫ j) :
    (reindexLocusIso h j Q R P F u hu).hom ≫
        toOrbit k Q R F u hu (orbit k i0 j Q R P) =
      toOrbit k (reindexQ h Q) R F u (reindexSquare h j F u hu)
        (orbit k i1 j (reindexQ h Q) R (reindexP h j P)) ≫ (reindexPIso h j P).hom := by
  cases h
  change 𝟙 _ ≫ toOrbit k Q R F u hu (orbit k i0 j Q R P) =
    toOrbit k Q R F u hu (orbit k i0 j Q R P) ≫ 𝟙 _
  simp only [Category.comp_id, Category.id_comp]

private theorem reindexNormalizes {G U : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) {L : Type} [Group L]
    (b : L →* (base k ⟶ G.X)) (s : L → Aut U)
    (hs : ∀ m, Normalizes k (i := i0) (b m) (s m).hom) :
    ∀ m, Normalizes k (i := i1) (b m) (s m).hom := by
  cases h
  exact hs

private theorem reindex_action {G U V : Grp (Over (Spec (CommRingCat.of k)))}
    {i0 i1 : U ⟶ G} (h : i1 = i0) (j : V ⟶ G)
    (Q : QuotientData k G U i0) (R : QuotientData k G V j)
    (P : QuotientData k G (pullback i0 j) (pullback.fst i0 j ≫ i0))
    (F : End G) (u : U ⟶ V) (hu : i0 ≫ F = u ≫ j)
    {N L : Type} [Group N] [Group L]
    (a : N →* (base k ⟶ G.X)) (b : L →* (base k ⟶ G.X))
    (s : L → Aut U) (t : L → Aut V)
    (hs : ∀ m, Normalizes k (i := i0) (b m) (s m).hom)
    (ht : ∀ m, Normalizes k (i := j) (b m) (t m).hom)
    (haF : ∀ n, a n ≫ F.hom.hom = a n) (hbF : ∀ m, b m ≫ F.hom.hom = b m)
    (x : N × L) :
    (HomogeneousLangTranslationActionR8.action k i1 j (reindexQ h Q) R (reindexP h j P)
      (orbit k i1 j (reindexQ h Q) R (reindexP h j P))
      (HomogeneousQuotientIntersectionMapR8.orbit_square k i1 j (reindexQ h Q) R (reindexP h j P))
      F u (reindexSquare h j F u hu) a b s t (reindexNormalizes h b s hs) ht haF hbF x).hom ≫
        (reindexLocusIso h j Q R P F u hu).hom =
      (reindexLocusIso h j Q R P F u hu).hom ≫
        (HomogeneousLangTranslationActionR8.action k i0 j Q R P (orbit k i0 j Q R P)
          (HomogeneousQuotientIntersectionMapR8.orbit_square k i0 j Q R P)
          F u hu a b s t hs ht haF hbF x).hom := by
  cases h
  change (HomogeneousLangTranslationActionR8.action k i0 j Q R P
      (orbit k i0 j Q R P)
      (HomogeneousQuotientIntersectionMapR8.orbit_square k i0 j Q R P)
      F u hu a b s t hs ht haF hbF x).hom ≫ 𝟙 _ =
    𝟙 _ ≫ (HomogeneousLangTranslationActionR8.action k i0 j Q R P
      (orbit k i0 j Q R P)
      (HomogeneousQuotientIntersectionMapR8.orbit_square k i0 j Q R P)
      F u hu a b s t hs ht haF hbF x).hom
  simp only [Category.comp_id, Category.id_comp]

variable {D : Data k} {J : Type} [Fintype J] {n : J → ℕ}
  {M : Grp (Over (Spec (CommRingCat.of k)))} {ell : M ⟶ D.G}
  (A : ImageParabolics D J n M ell)

local notation "Gprod" => (∏ᶜ fun _ : J => D.G)
local notation "Uprod" => (∏ᶜ fun a : J => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
local notation "iOriginal" =>
  (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a))))
local notation "iModel" =>
  (inclusion k J A.P (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a))) A.iU ≫
    inclusion k J (fun _ => D.G) A.P A.iP)

variable {V : Grp (Over (Spec (CommRingCat.of k)))} (j : V ⟶ (∏ᶜ fun _ : J => D.G))
  (Q : QuotientData k (∏ᶜ fun _ : J => D.G) (∏ᶜ fun a : J => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a))) (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a))))) (R : QuotientData k (∏ᶜ fun _ : J => D.G) V j)
  (P : QuotientData k (∏ᶜ fun _ : J => D.G) (pullback (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a)))) j) (pullback.fst (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a)))) j ≫ (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a))))))
  (F : End (∏ᶜ fun _ : J => D.G)) (u : (∏ᶜ fun a : J => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a))) ⟶ V) (hu : (inclusion k J (fun _ => D.G) (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.J (image D (n a)))
    (fun a => EvenDTrialityA1CubedImageSourceR55.ImageFactor.j (image D (n a)))) ≫ F = u ≫ j)

/-- Same chosen quotients and same step, from the model's radical inclusion to
the original positive-image product inclusion. -/
def locusIso :
    locus k (radicalQuotient A Q) R F u (reindexSquare (product_radical_factor A) j F u hu)
      (orbit k iModel j (radicalQuotient A Q) R (intersectionQuotient A j P)) ≅
    locus k Q R F u hu (orbit k iOriginal j Q R P) :=
  reindexLocusIso (product_radical_factor A) j Q R P F u hu

theorem locusIso_toQuotient :
    (locusIso A j Q R P F u hu).hom ≫
        toQuotient k Q R F u hu (orbit k iOriginal j Q R P) =
      toQuotient k (radicalQuotient A Q) R F u
        (reindexSquare (product_radical_factor A) j F u hu)
        (orbit k iModel j (radicalQuotient A Q) R (intersectionQuotient A j P)) ≫
          (radicalQuotientIso A Q).hom :=
  reindex_toQuotient (product_radical_factor A) j Q R P F u hu

theorem locusIso_toOrbit :
    (locusIso A j Q R P F u hu).hom ≫
        toOrbit k Q R F u hu (orbit k iOriginal j Q R P) =
      toOrbit k (radicalQuotient A Q) R F u
        (reindexSquare (product_radical_factor A) j F u hu)
        (orbit k iModel j (radicalQuotient A Q) R (intersectionQuotient A j P)) ≫
          (intersectionQuotientIso A j P).hom :=
  reindex_toOrbit (product_radical_factor A) j Q R P F u hu

/-- The two actions use identical point maps and subgroup automorphisms.
Their normalization and Lang squares are transported along the derived factor. -/
theorem locusIso_action {N L : Type} [Group N] [Group L]
    (a : N →* (base k ⟶ (Gprod).X)) (b : L →* (base k ⟶ (Gprod).X))
    (s : L → Aut Uprod) (t : L → Aut V)
    (hs : ∀ m, Normalizes k (i := iOriginal) (b m) (s m).hom)
    (ht : ∀ m, Normalizes k (i := j) (b m) (t m).hom)
    (haF : ∀ n, a n ≫ F.hom.hom = a n) (hbF : ∀ m, b m ≫ F.hom.hom = b m)
    (x : N × L) :
    (HomogeneousLangTranslationActionR8.action k iModel j (radicalQuotient A Q) R
      (intersectionQuotient A j P)
      (orbit k iModel j (radicalQuotient A Q) R (intersectionQuotient A j P))
      (HomogeneousQuotientIntersectionMapR8.orbit_square k iModel j
        (radicalQuotient A Q) R (intersectionQuotient A j P))
      F u (reindexSquare (product_radical_factor A) j F u hu) a b s t
      (reindexNormalizes (product_radical_factor A) b s hs) ht haF hbF x).hom ≫
        (locusIso A j Q R P F u hu).hom =
      (locusIso A j Q R P F u hu).hom ≫
        (HomogeneousLangTranslationActionR8.action k iOriginal j Q R P
          (orbit k iOriginal j Q R P)
          (HomogeneousQuotientIntersectionMapR8.orbit_square k iOriginal j Q R P)
          F u hu a b s t hs ht haF hbF x).hom :=
  reindex_action (product_radical_factor A) j Q R P F u hu a b s t hs ht haF hbF x

end Feit.EvenDOriginalProductLocusR58
