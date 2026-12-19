import QuotientTail
import StepParity
import ThirdBand

namespace PairwiseSquares.QuotientTwenty

/-- The ordinary archive ends at a four-member sum of 20T. Above that sum,
only quarter quotients require the unrestricted fourth-member census. -/
theorem archive_or_quarter {q D : ℤ} (u : Fin 5 → ℤ) (mono : StrictMono u)
    (choice : q=2 ∨ q=3) (ceiling : D≤6500000000000) (cap : q*q*u 3≤4*D) :
    u 0+u 1+u 2+u 3<20000000000000 ∨
      (q=2 ∧ u 3≤D ∧ 20000000000000≤u 0+u 1+u 2+u 3) := by
  have a:=mono (by decide : (0:Fin 5)<3)
  have b:=mono (by decide : (1:Fin 5)<3)
  have c:=mono (by decide : (2:Fin 5)<3)
  rcases choice with h|h <;> subst q <;> omega

def SlabClear (lo q D : ℤ) (ordinary : Bool) := ∀ (u : Fin 5 → ℤ) (y : ℤ),
  (∀ i, 0<u i) → StrictMono u → (∀ i j, i<j → IsSquare (u i+u j)) →
  lo<q*q*u 3 → q*q*u 3≤4*D → 20000000000000≤q*q*(u 0+u 1+u 2+u 3) →
  (if ordinary then u 0+u 1+u 2+u 3<20000000000000
   else q=2 ∧ u 3≤D ∧ 20000000000000≤u 0+u 1+u 2+u 3) →
  0<y → (∀ i, y≠q*q*u i ∧ IsSquare (y+q*q*u i)) → False

theorem next_quotient {lo q D : ℤ} (choice : q=2 ∨ q=3) (ceiling : D≤6500000000000)
    (old : Clear lo q) (ordinary : SlabClear lo q D true)
    (tail : SlabClear lo q D false) : Clear (4*D) q := by
  intro u y pos mono sq cap sum yp ext
  by_cases prior : q*q*u 3≤lo
  · exact old u y pos mono sq prior sum yp ext
  · rcases archive_or_quarter u mono choice ceiling cap with inside|outside
    · exact ordinary u y pos mono sq (lt_of_not_ge prior) cap sum inside yp ext
    · exact tail u y pos mono sq (lt_of_not_ge prior) cap sum outside yp ext

end PairwiseSquares.QuotientTwenty

namespace PairwiseSquares.RegularFive
open RootPatterns MinorParity QuotientTwenty

/-- Round each of the two lower bounds for square roots before bounding the largest member. -/
theorem after_runner_floor {cap R H F : ℤ} (v : Fin 6 → ℤ) (six : PositiveSix v)
    (runner : cap<v 4) (rp : 1≤R) (hp : 1≤H) (rr : (R-1)*(R-1)≤cap+1)
    (hh : (H-1)*(H-1)<2*(cap+1)+15*(2*R+15)) (ff : 2*F<H*H+15*(2*R+15)) :
    F<v 5 := by
  let g := RootGrid.ofPositive v six
  have root := g.square 0 1
  change g.r 0 1 * g.r 0 1 = v 0+v 4 at root
  have r : R≤g.r 0 1 := by
    by_contra! small
    have sq := (sq_le_sq₀ (g.nonneg 0 1) (show (0:ℤ)≤R-1 by omega)).mpr
      (show g.r 0 1≤R-1 by omega)
    nlinarith only [sq, root, rr, runner, six.1 0]
  have step := (StepParity.first_steps v six g).2
  have sum : 2*R+15 ≤ g.r 0 2+g.r 0 1 := by unfold rightStep at step; omega
  have gap : 15*(2*R+15) ≤ v 5-v 4 := by
    rw [←(factors g 0).2]
    exact mul_le_mul step sum (by omega) (by omega)
  obtain ⟨h, pos, square⟩ := six.2.2 4 5 (by decide)
  have floor : H≤h := by
    by_contra! small
    have sq := (sq_le_sq₀ pos (show (0:ℤ)≤H-1 by omega)).mpr (show h≤H-1 by omega)
    nlinarith only [sq, square, runner, gap, hh]
  have sq := (sq_le_sq₀ (show (0:ℤ)≤H by omega) pos).mpr floor
  nlinarith only [sq, square, gap, ff]

theorem bounds_of_slabs {lo D R H F : ℤ} (v : Fin 6 → ℤ) (six : PositiveSix v)
    (ordinary : 20000000000000≤v 0+v 1+v 2+v 3) (ceiling : D≤6500000000000)
    (quarter : QuotientTwenty.Clear lo 2) (ninth : QuotientTwenty.Clear lo 3)
    (a : SlabClear lo 2 D true) (b : SlabClear lo 2 D false) (c : SlabClear lo 3 D true)
    (prior : RegularFive.Clear lo) (band : BandClear lo (4*D))
    (rp : 1≤R) (hp : 1≤H) (rr : (R-1)*(R-1)≤4*D+1)
    (hh : (H-1)*(H-1)<2*(4*D+1)+15*(2*R+15)) (ff : 2*F<H*H+15*(2*R+15)) :
    4*D<v 4 ∧ F<v 5 := by
  have noNinthTail : SlabClear lo 3 D false := by
    intro u y pos mono sq lower cap sum outside
    have h : (3:ℤ)=2 := outside.1
    omega
  have runner := second_gt v six ordinary (next_quotient (Or.inl rfl) ceiling quarter a b)
    (next_quotient (Or.inr rfl) ceiling ninth c noNinthTail) (join prior band)
  exact ⟨runner, after_runner_floor v six runner rp hp rr hh ff⟩

theorem after_runner_25t (v : Fin 6 → ℤ) (six : PositiveSix v)
    (ordinary : 20000000000000≤v 0+v 1+v 2+v 3)
    (quarter : QuotientTwenty.Clear 24000000000000 2) (ninth : QuotientTwenty.Clear 24000000000000 3)
    (a : SlabClear 24000000000000 2 6250000000000 true)
    (b : SlabClear 24000000000000 2 6250000000000 false)
    (c : SlabClear 24000000000000 3 6250000000000 true)
    (prior : RegularFive.Clear 24000000000000) (band : BandClear 24000000000000 25000000000000) :
    25000000000000<v 4 ∧ 25000154112247<v 5 :=
  bounds_of_slabs (D:=6250000000000) (R:=5000001) (H:=7071079) v six ordinary (by decide)
    quarter ninth a b c prior band (by decide) (by decide) (by decide) (by decide) (by decide)

theorem after_runner_26t (v : Fin 6 → ℤ) (six : PositiveSix v)
    (ordinary : 20000000000000≤v 0+v 1+v 2+v 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2) (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : SlabClear 25000000000000 2 6500000000000 true)
    (b : SlabClear 25000000000000 2 6500000000000 false)
    (c : SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000) (band : BandClear 25000000000000 26000000000000) :
    26000000000000<v 4 ∧ 26000159045910<v 5 :=
  bounds_of_slabs (D:=6500000000000) (R:=5099020) (H:=7211114) v six ordinary (by decide)
    quarter ninth a b c prior band (by decide) (by decide) (by decide) (by decide) (by decide)

end PairwiseSquares.RegularFive
