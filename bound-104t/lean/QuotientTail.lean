import RegularBand

namespace PairwiseSquares.QuotientTwenty

/-- In the ninth quotient of a runner-up bounded by four times the new
fourth-member census, all four-smallest sums remain in the ordinary archive.
In the quarter quotient, out-of-archive fives fall in the new census. -/
theorem archive_or_tail {q D : ℤ} (u : Fin 5 → ℤ) (mono : StrictMono u)
    (choice : q=2 ∨ q=3) (ceiling : D≤6000000000000) (cap : q*q*u 3≤4*D) :
    u 0+u 1+u 2+u 3<20000000000000 ∨
      (q=2 ∧ u 3≤D ∧ 20000000000000≤u 0+u 1+u 2+u 3) := by
  have a:=mono (by decide : (0:Fin 5)<3)
  have b:=mono (by decide : (1:Fin 5)<3)
  have c:=mono (by decide : (2:Fin 5)<3)
  rcases choice with h|h <;> subst q <;> omega

def NewClear (q D : ℤ) (ordinary : Bool) := ∀ (u : Fin 5 → ℤ) (y : ℤ),
  (∀ i, 0<u i) → StrictMono u → (∀ i j, i<j → IsSquare (u i+u j)) →
  20000000000000<q*q*u 3 → q*q*u 3≤4*D →
  20000000000000≤q*q*(u 0+u 1+u 2+u 3) →
  (if ordinary then u 0+u 1+u 2+u 3<20000000000000
   else q=2 ∧ u 3≤D ∧ 20000000000000≤u 0+u 1+u 2+u 3) →
  0<y → (∀ i, y≠q*q*u i ∧ IsSquare (y+q*q*u i)) → False

theorem clear_of_tail {q D : ℤ} (choice : q=2 ∨ q=3) (ceiling : D≤6000000000000)
    (old : Clear 20000000000000 q) (ordinary : NewClear q D true)
    (tail : NewClear q D false) : Clear (4*D) q := by
  intro u y pos mono sq cap sum yp ext
  by_cases prior : q*q*u 3≤20000000000000
  · exact old u y pos mono sq prior sum yp ext
  · rcases archive_or_tail u mono choice ceiling cap with inside|outside
    · exact ordinary u y pos mono sq (lt_of_not_ge prior) cap sum inside yp ext
    · exact tail u y pos mono sq (lt_of_not_ge prior) cap sum outside yp ext

end PairwiseSquares.QuotientTwenty
