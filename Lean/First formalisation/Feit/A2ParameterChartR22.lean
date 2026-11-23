import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Defs

/-! Centrality and coordinates derived from one A2 parameter relation.
No centrality or injectivity hypothesis is imposed on the three homomorphisms. -/
namespace Feit.A2ParameterChartR22

variable {k G : Type*} [CommRing k] [Group G]

def value (X : Multiplicative k →* G) (s : k) : G := X (Multiplicative.ofAdd s)

theorem value_add (X : Multiplicative k →* G) (s t : k) :
    value X (s + t) = value X s * value X t := by
  simp only [value, ofAdd_add, map_mul]

theorem value_add_comm (X : Multiplicative k →* G) (s t : k) :
    value X s * value X t = value X t * value X s := by
  rw [← value_add, ← value_add, add_comm s t]

variable (X Y Z : Multiplicative k →* G)
  (hXY : ∀ s t, value X s * value Y t =
    value Z (s * t) * value Y t * value X s)

include hXY in
theorem x_z (s u : k) : value X s * value Z u = value Z u * value X s := by
  have h (a : k) : value X a * value Y 1 = value Z a * value Y 1 * value X a := by
    simpa only [mul_one] using hXY a 1
  apply mul_right_cancel (b := value Y 1 * value X u)
  calc
    (value X s * value Z u) * (value Y 1 * value X u) =
        value X s * (value Z u * value Y 1 * value X u) := by
      simp only [mul_assoc]
    _ = value X s * (value X u * value Y 1) := by rw [← h u]
    _ = value X (s + u) * value Y 1 := by rw [value_add]; simp only [mul_assoc]
    _ = value Z (s + u) * value Y 1 * value X (s + u) := h (s + u)
    _ = (value Z u * value Z s) * value Y 1 * (value X s * value X u) := by
      rw [value_add Z, value_add X, value_add_comm Z s u]
    _ = value Z u * (value Z s * value Y 1 * value X s) * value X u := by
      simp only [mul_assoc]
    _ = value Z u * (value X s * value Y 1) * value X u := by rw [← h s]
    _ = (value Z u * value X s) * (value Y 1 * value X u) := by
      simp only [mul_assoc]

include hXY in
theorem y_z (t u : k) : value Y t * value Z u = value Z u * value Y t := by
  have h (a : k) : value X 1 * value Y a = value Z a * value Y a * value X 1 := by
    simpa only [one_mul] using hXY 1 a
  apply mul_left_cancel (a := value Z t)
  apply mul_right_cancel (b := value Y u * value X 1)
  calc
    (value Z t * (value Y t * value Z u)) * (value Y u * value X 1) =
        value Z t * value Y t * (value Z u * value Y u * value X 1) := by
      simp only [mul_assoc]
    _ = value Z t * value Y t * (value X 1 * value Y u) := by rw [← h u]
    _ = (value Z t * value Y t * value X 1) * value Y u := by
      simp only [mul_assoc]
    _ = (value X 1 * value Y t) * value Y u := by rw [← h t]
    _ = value X 1 * value Y (t + u) := by rw [value_add]; simp only [mul_assoc]
    _ = value Z (t + u) * value Y (t + u) * value X 1 := h (t + u)
    _ = (value Z t * value Z u) * (value Y t * value Y u) * value X 1 := by
      rw [value_add Z, value_add Y]
    _ = (value Z t * (value Z u * value Y t)) * (value Y u * value X 1) := by
      simp only [mul_assoc]

def chart (s u t : k) : G := value Y t * value Z u * value X s

include hXY in
theorem chart_mul (s u t s' u' t' : k) :
    chart X Y Z s u t * chart X Y Z s' u' t' =
      chart X Y Z (s + s') (u + u' + s * t') (t + t') := by
  calc
    chart X Y Z s u t * chart X Y Z s' u' t' =
        value Y t * (value Z u * ((value X s * value Y t') * value Z u')) *
          value X s' := by simp only [chart, mul_assoc]
    _ = value Y t *
        (value Z u * ((value Z (s * t') * value Y t' * value X s) * value Z u')) *
          value X s' := by rw [hXY s t']
    _ = value Y t *
        (value Z u * (value Z (s * t') * value Y t' * (value Z u' * value X s))) *
          value X s' := by
      rw [mul_assoc (value Z (s * t') * value Y t') (value X s) (value Z u'),
        x_z X Y Z hXY s u']
    _ = value Y t * (value Z u * (value Z (s * t') * (value Y t' * value Z u'))) *
          (value X s * value X s') := by simp only [mul_assoc]
    _ = value Y t * (value Z u * (value Z (s * t') * (value Z u' * value Y t'))) *
          (value X s * value X s') := by rw [y_z X Y Z hXY t' u']
    _ = value Y t * ((value Z u * value Z (s * t') * value Z u') * value Y t') *
          (value X s * value X s') := by simp only [mul_assoc]
    _ = value Y t * (value Z (u + u' + s * t') * value Y t') *
          value X (s + s') := by
      rw [← value_add X, ← value_add Z, ← value_add Z, add_right_comm u (s * t') u']
    _ = value Y t * (value Y t' * value Z (u + u' + s * t')) *
          value X (s + s') := by rw [← y_z X Y Z hXY t' (u + u' + s * t')]
    _ = chart X Y Z (s + s') (u + u' + s * t') (t + t') := by
      simp only [chart, value_add, mul_assoc]

end Feit.A2ParameterChartR22
