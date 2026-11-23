import Feit.E6O7GammaFixedLangRootR44

/-! The four literal pinned representatives in the positive-fixed-torus
branch of e6_proper_levi.tex: n2,n4,n1*n6,n3*n5. Bourbaki nodes 1--6
are represented below by Fin6 indices 0--5. The cited pinned root data
give the six graph images, prime-field fixedness and the two orthogonal
commutations. Fixedness of each folded letter and of the actual chosen
word, its lift to the actual gamma-fixed group, and the Lang correction
are derived. No homomorphism from the Weyl group, or square-one relation
on the pinned representatives, is assumed in odd characteristic.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E6O7PinnedF4WordR44
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8 E6O7GammaFixedLangRootR44

inductive Letter where
  | node2 | node4 | pair16 | pair35

variable (k : Type) [Field k] (G : Grp (Over (Spec (CommRingCat.of k))))

/-- Exact pinned source identities, before choosing a Weyl word. -/
structure Pinned (phi : End G) (gamma : Aut G) where
  n : Fin 6 → (base k ⟶ G.X)
  frobenius : ∀ i, pointEnd k phi (n i) = n i
  graph1 : pointAut k gamma (n 0) = n 5
  graph2 : pointAut k gamma (n 1) = n 1
  graph3 : pointAut k gamma (n 2) = n 4
  graph4 : pointAut k gamma (n 3) = n 3
  graph5 : pointAut k gamma (n 4) = n 2
  graph6 : pointAut k gamma (n 5) = n 0
  orthogonal16 : Commute (n 0) (n 5)
  orthogonal35 : Commute (n 2) (n 4)

variable {k G} {phi : End G} {gamma : Aut G} (P : Pinned k G phi gamma)

namespace Pinned

def letter : Letter → (base k ⟶ G.X)
  | .node2 => P.n 1
  | .node4 => P.n 3
  | .pair16 => P.n 0 * P.n 5
  | .pair35 => P.n 2 * P.n 4

def word (w : List Letter) : base k ⟶ G.X := (w.map P.letter).prod

theorem letter_frobenius (a : Letter) : pointEnd k phi (P.letter a) = P.letter a := by
  cases a <;> simp only [letter, map_mul, P.frobenius]

theorem letter_graph (a : Letter) : pointAut k gamma (P.letter a) = P.letter a := by
  cases a with
  | node2 => exact P.graph2
  | node4 => exact P.graph4
  | pair16 =>
      simpa only [letter, map_mul, P.graph1, P.graph6] using P.orthogonal16.eq.symm
  | pair35 =>
      simpa only [letter, map_mul, P.graph3, P.graph5] using P.orthogonal35.eq.symm

theorem word_frobenius (w : List Letter) : pointEnd k phi (P.word w) = P.word w := by
  induction w with
  | nil => simp only [word, List.map_nil, List.prod_nil, map_one]
  | cons a w ih =>
      change pointEnd k phi (P.letter a * P.word w) = P.letter a * P.word w
      rw [map_mul, letter_frobenius, ih]

theorem word_graph (w : List Letter) : pointAut k gamma (P.word w) = P.word w := by
  induction w with
  | nil => simp only [word, List.map_nil, List.prod_nil, map_one]
  | cons a w ih =>
      change pointAut k gamma (P.letter a * P.word w) = P.letter a * P.word w
      rw [map_mul, letter_graph, ih]

/-- Use the actual fixed group and the actual selected pinned word in
the retained Lang construction. All four outputs use its ONE witness. -/
theorem exists_original_word_root
    (M : Grp (Over (Spec (CommRingCat.of k)))) (iM : M ⟶ G)
    (hM : (points k G M iM).range = fixedPoints k ((Aut.toEnd G) gamma))
    (hgamma : iM ≫ gamma.hom = iM)
    (K : Type) [Field K] [Fintype K] [Algebra K k] [IsAlgClosed k]
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (m : ℕ) (FM : End M) (hDomain : FiniteModelSteinbergR11.Domain K k M FM)
    (hFM : iM ≫ phi^m = FM ≫ iM)
    (hcomm : Commute ((Aut.toEnd G) gamma) phi) (w : List Letter) :
    ∃ h : base k ⟶ G.X,
      h⁻¹ * pointEnd k (phi^m) h = (P.word w)⁻¹^m ∧
      pointAut k gamma h = h ∧
      ((innerHom k G h).conj (innerEnd k G (P.word w)⁻¹ * phi))^m = phi^m ∧
      Commute ((innerHom k G h).conj (innerEnd k G (P.word w)⁻¹ * phi))
        ((Aut.toEnd G) gamma) := by
  have hw : P.word w ∈ (points k G M iM).range := by
    rw [hM]
    change pointAut k gamma (P.word w) = P.word w
    exact P.word_graph w
  obtain ⟨v, hv⟩ := hw
  have hf : pointEnd k phi (points k G M iM v) = points k G M iM v := by
    rw [hv]
    exact P.word_frobenius w
  obtain ⟨h, hh, hg, hr, hc⟩ := exists_corrected_root_of_domain
    k G M iM K hLang phi m FM hDomain hFM gamma hgamma hcomm v hf
  exact ⟨h, by simpa only [hv] using hh, hg,
    by simpa only [hv] using hr, by simpa only [hv] using hc⟩

end Pinned
end Feit.E6O7PinnedF4WordR44
