import Init
import Init.Data.AC

/-!
Scalar core of the central-plane construction. All geometric quantities in
the first section are integers with a common scale D, so the homogeneous
inequalities also give the corresponding rational inequalities by clearing
denominators. The analytic passage to Euclidean sections, and the measure
and probability estimates, are not asserted in this file.
-/

namespace CentralPlane

private def sq (x : Int) : Int := x * x

private theorem sqNonneg (x : Int) : 0 ≤ sq x := by
  unfold sq
  by_cases hx : 0 ≤ x
  · exact Int.mul_nonneg hx hx
  · have hn : 0 ≤ -x := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_nonneg hn hn

private theorem sqNeg (x : Int) : sq (-x) = sq x := by
  simp only [sq, Int.neg_mul_neg]

private theorem sqMul (a b : Int) : sq (a * b) = sq a * sq b := by
  unfold sq
  ac_rfl

private theorem sqSub (a b : Int) : sq (a - b) = sq a + sq b - 2 * (a * b) := by
  simp only [sq, Int.sub_mul, Int.mul_sub, Int.mul_comm b a]
  omega

private theorem sqAdd (a b : Int) : sq (a + b) = sq a + sq b + 2 * (a * b) := by
  simp only [sq, Int.add_mul, Int.mul_add, Int.mul_comm b a]
  omega

private theorem sqMono {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) : sq x ≤ sq y := by
  have hy : 0 ≤ y := by omega
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right hxy hx)
    (Int.mul_le_mul_of_nonneg_left hxy hy)

private theorem pairSquare (u v : Int) : sq (u + v) ≤ 2 * (sq u + sq v) := by
  have hh := sqNonneg (u - v)
  rw [sqSub] at hh
  rw [sqAdd]
  omega

private theorem signCases (x : Int) :
    ∃ A : Int, 0 ≤ A ∧ (x = A ∨ x = -A) := by
  by_cases hx : 0 ≤ x
  · exact ⟨x, hx, Or.inl rfl⟩
  · refine ⟨-x, ?_, Or.inr ?_⟩ <;> omega

private theorem signedSquare {x A z : Int} (hx : x = A ∨ x = -A) :
    sq (x * z) = sq (A * z) := by
  rcases hx with h | h
  · rw [h]
  · rw [h, Int.neg_mul, sqNeg]

private theorem normSquare {A z D : Int}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hz : 3 * D ≤ 4 * z) :
    9 * sq (A * D) ≤ 16 * sq (A * z) := by
  have h := Int.mul_le_mul_of_nonneg_left hz hA
  have h0 := Int.mul_nonneg hA (Int.mul_nonneg (by decide : (0 : Int) ≤ 3) hD)
  have hc := sqMono h0 h
  have e3 : A * (3 * D) = 3 * (A * D) := by ac_rfl
  have e4 : A * (4 * z) = 4 * (A * z) := by ac_rfl
  rw [e3, e4, sqMul 3 (A * D), sqMul 4 (A * z)] at hc
  change 9 * sq (A * D) ≤ 16 * sq (A * z) at hc
  exact hc

private theorem verticalSquare {a t D : Int}
    (htL : -D ≤ t) (htU : t ≤ D) :
    sq (a * t) ≤ sq (a * D) := by
  have htD : sq t ≤ sq D := by
    by_cases h : 0 ≤ t
    · exact sqMono h htU
    · have hU : -t ≤ D := by omega
      have hN : 0 ≤ -t := by omega
      simpa only [sqNeg] using sqMono hN hU
  rw [sqMul, sqMul]
  exact Int.mul_le_mul_of_nonneg_left htD (sqNonneg a)

private theorem crossTerm {a b A B z w c : Int}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a = A ∨ a = -A) (hb : b = B ∨ b = -B)
    (hL : -(z * w) ≤ 2 * c) (hU : 2 * c ≤ z * w) :
    -((A * z) * (B * w)) ≤ 2 * (a * b * c) := by
  have hAB := Int.mul_nonneg hA hB
  have f1 : (A * B) * (z * w) = (A * z) * (B * w) := by ac_rfl
  have f2 : (A * B) * (2 * c) = 2 * (A * B * c) := by ac_rfl
  have lo := Int.mul_le_mul_of_nonneg_left hL hAB
  have hi := Int.mul_le_mul_of_nonneg_left hU hAB
  rw [Int.mul_neg, f1, f2] at lo
  rw [f1, f2] at hi
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp only [ha, hb, Int.neg_mul, Int.mul_neg, Int.neg_neg] <;> omega

/-- Cleared Gram inequality: normalized radii at least 3/4, correlation
of absolute value at most 1/2, and vertical coordinates at most one give
the quadratic margin 1/32 after subtracting the vertical square over 8. -/
theorem centralGramMargin (a b z w c t s D : Int)
    (hD : 0 ≤ D) (hz : 3 * D ≤ 4 * z) (hw : 3 * D ≤ 4 * w)
    (hcL : -(z * w) ≤ 2 * c) (hcU : 2 * c ≤ z * w)
    (htL : -D ≤ t) (htU : t ≤ D) (hsL : -D ≤ s) (hsU : s ≤ D) :
    (a * D) * (a * D) + (b * D) * (b * D) + 4 * ((a * t + b * s) * (a * t + b * s))
    ≤ 32 * ((a * z) * (a * z) + (b * w) * (b * w) + 2 * (a * b * c)) := by
  obtain ⟨A, hA, ha⟩ := signCases a
  obtain ⟨B, hB, hb⟩ := signCases b
  have hc := crossTerm hA hB ha hb hcL hcU
  have hsub := sqNonneg (A * z - B * w)
  rw [sqSub] at hsub
  have hna := normSquare hA hD hz
  have hnb := normSquare hB hD hw
  rw [← signedSquare (z := D) ha, ← signedSquare (z := z) ha] at hna
  rw [← signedSquare (z := D) hb, ← signedSquare (z := w) hb] at hnb
  rw [← signedSquare (z := z) ha, ← signedSquare (z := w) hb] at hsub
  have hta := verticalSquare (a := a) htL htU
  have hsb := verticalSquare (a := b) hsL hsU
  have hv := pairSquare (a * t) (b * s)
  change sq (a * D) + sq (b * D) + 4 * sq (a * t + b * s)
    ≤ 32 * (sq (a * z) + sq (b * w) + 2 * (a * b * c))
  omega

def InClosed (l r x : Int) : Prop := l ≤ x ∧ x ≤ r

def SplitFiber (a R x : Int) : Prop :=
  InClosed (-R) (-a) x ∨ InClosed a R x

/-- A discrepancy interval in one scalar fiber. Its length is at least
one component length R-a. This is a containment theorem, not a measure theorem. -/
theorem intervalHalfLoss (a R l r : Int) (ha : 0 ≤ a) (haR : a ≤ R)
    (hthird : R ≤ 3 * a) :
    ∃ L U : Int, L ≤ U ∧ R - a ≤ U - L ∧
      ∀ x : Int, L < x → x < U →
        (SplitFiber a R x ∧ ¬ InClosed l r x) ∨
        (InClosed l r x ∧ ¬ SplitFiber a R x) := by
  by_cases hL : -a ≤ l
  · refine ⟨-R, -a, ?_, ?_, ?_⟩
    · omega
    · omega
    · intro x hl hu
      left
      exact ⟨Or.inl ⟨by omega, by omega⟩, fun h => by have := h.1; omega⟩
  · by_cases hU : r ≤ a
    · refine ⟨a, R, ?_, ?_, ?_⟩
      · omega
      · omega
      · intro x hl hu
        left
        exact ⟨Or.inr ⟨by omega, by omega⟩, fun h => by have := h.2; omega⟩
    · refine ⟨-a, a, ?_, ?_, ?_⟩
      · omega
      · omega
      · intro x hl hu
        right
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        intro h
        rcases h with q | q
        · have := q.2
          omega
        · have := q.1
          omega

/-- A nonnegative radius whose square is at least 1/9 in units D
has radius at least one third in those same units. -/
theorem fiberThirdFromSquare (A D : Int) (hA : 0 ≤ A)
    (hs : sq D ≤ 9 * sq A) : D ≤ 3 * A := by
  by_cases hh : D ≤ 3 * A
  · exact hh
  · have hle : 3 * A + 1 ≤ D := by omega
    have h01 : 0 ≤ 3 * A + 1 := by omega
    have hsub := sqMono h01 hle
    have hss : sq (3 * A) = 9 * sq A := by rw [sqMul]; rfl
    rw [sqAdd, hss] at hsub
    have hm : 2 * ((3 * A) * 1) = 6 * A := by
      rw [Int.mul_one, ← Int.mul_assoc]
      rfl
    rw [hm] at hsub
    have h1 : sq 1 = 1 := rfl
    rw [h1] at hsub
    omega

/-- Cleared form of A²=8(r²-1) and r²≥73/72 implying A≥1/3;
both radius squares are measured in units D². -/
theorem radiusGivesFiberThird (A D rad2 : Int) (hA : 0 ≤ A)
    (hr : 73 * (D * D) ≤ 72 * rad2)
    (hAeq : A * A = 8 * (rad2 - D * D)) : D ≤ 3 * A := by
  apply fiberThirdFromSquare A D hA
  unfold sq
  omega

set_option maxRecDepth 4096
set_option exponentiation.threshold 1000
set_option maxHeartbeats 0

def badNumerator : Nat := 2 * 3^500 * 35^249 + 6 * 32^249 * 4^500
def badDenominator : Nat := 4^500 * 35^249

/-- 2(3/4)^500 + 6(32/35)^249 < 2/10^9, clearing denominators. -/
theorem badPlaneBound : 1000000000 * badNumerator < 2 * badDenominator := by decide

/-- Clearing denominators for 2(3/4)^500 + 2(4/5)^249 < 2/10^24. -/
theorem sharperBadPlaneBound :
    (10^24 : Nat) * (3^500 * 5^249 + 4^749) < 4^500 * 5^249 := by decide

/-- 2(1168/1233)^250 < 3/10^6, so half minus that loss exceeds .499997. -/
theorem fiberDistanceBound : 1000000 * (2 * 1168^250) < 3 * 1233^250 := by decide

theorem volumeRatioReduction : 73 * 128 * 1233 = 1168 * 72 * 137 := by decide

theorem dimension500 : (500 + 1 = 501) ∧ ((500 - 1) / 2 = 249) ∧ (500 / 2 = 250) := by
  decide

#print axioms centralGramMargin
#print axioms intervalHalfLoss
#print axioms fiberThirdFromSquare
#print axioms radiusGivesFiberThird
#print axioms badPlaneBound
#print axioms sharperBadPlaneBound
#print axioms fiberDistanceBound
#print axioms volumeRatioReduction
#print axioms dimension500

end CentralPlane
