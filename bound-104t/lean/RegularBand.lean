import RegularFive

namespace PairwiseSquares.RegularFive

/-- Every fourth-bounded quotient in the narrower range was checked in the
larger all-height archive. -/
theorem restrict_quotient {lo hi q : ℤ} (le : lo≤hi) (clear : QuotientTwenty.Clear hi q) :
    QuotientTwenty.Clear lo q := by
  intro u y pos mono sq bound sum yp pairs
  exact clear u y pos mono sq (bound.trans le) sum yp pairs

def BandClear (low cap : ℤ) := ∀ (u : Fin 5 → ℤ) (R y : ℤ),
  (∀ i, 0<u i) → StrictMono u → (∀ i j, i<j → IsSquare (u i+u j)) →
  (R=2 ∨ R=18) → (∀ i, u i%32=R ∧ u i%3≠0) →
  low<u 3 → u 3≤cap → 20000000000000≤u 0+u 1+u 2+u 3 →
  0<y → (∀ i, y≠u i ∧ IsSquare (y+u i)) → False

/-- Finished fourth-member bands can be reused at all fifth and sixth heights. -/
theorem join {low cap : ℤ} (prior : Clear low) (band : BandClear low cap) : Clear cap := by
  intro u R y pos mono sq choice units bound sum yp pairs
  by_cases small : u 3≤low
  · exact prior u R y pos mono sq choice units small sum yp pairs
  · exact band u R y pos mono sq choice units (lt_of_not_ge small) bound sum yp pairs

theorem empty : Clear 0 := by
  intro u _ _ pos _ _ _ _ cap; have h:=pos 3; omega

theorem second_gt_of_twenty {cap : ℤ} (le : cap≤20000000000000) (v : Fin 6 → ℤ)
    (six : PositiveSix v) (ordinary : 20000000000000≤v 0+v 1+v 2+v 3)
    (quarter : QuotientTwenty.Clear 20000000000000 2) (ninth : QuotientTwenty.Clear 20000000000000 3)
    (clear : Clear cap) : cap<v 4 :=
  second_gt v six ordinary (restrict_quotient le quarter) (restrict_quotient le ninth) clear

end PairwiseSquares.RegularFive
