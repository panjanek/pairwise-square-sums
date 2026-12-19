import Std

/-! Lower bounds from the three complementary pairings of four ordered members.
    All square roots below are nonnegative integers. -/
namespace PairwiseSquares

def IsSquare (n : Int) : Prop := ∃ r : Int, 0 ≤ r ∧ r*r = n

def SquareFour (a b c d : Int) : Prop :=
  IsSquare (a+b) ∧ IsSquare (a+c) ∧ IsSquare (a+d) ∧
  IsSquare (b+c) ∧ IsSquare (b+d) ∧ IsSquare (c+d)

def PositiveSix (v : Fin 6 → Int) : Prop :=
  (∀ i, 0 < v i) ∧ (∀ i j, i < j → v i < v j) ∧
  (∀ i j, i < j → IsSquare (v i + v j))

private theorem square_mono {x y : Int} (hx : 0 ≤ x) (h : x ≤ y) : x*x ≤ y*y := by
  have hprod := Int.mul_nonneg (show 0 ≤ y-x by omega) (show 0 ≤ y+x by omega)
  grind

private theorem root_lt {x y : Int} (hy : 0 ≤ y) (h : x*x < y*y) : x < y := by
  by_cases hxy : x < y
  · exact hxy
  · have := square_mono hy (show y ≤ x by omega)
    omega

private theorem square_mod_two (x : Int) : (x*x) % 2 = x % 2 := by
  rw [Int.mul_emod]
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h | h <;> simp [h]

/-- Moving both roots strictly inside another representation of the same
    sum of two squares increases their sum by at least two. -/
theorem nested_root_sums {x y u v : Int} (hx : 0 ≤ x)
    (hxu : x < u) (hxv : x < v) (huy : u < y) (hvy : v < y)
    (same : x*x + y*y = u*u + v*v) : x+y+2 ≤ u+v := by
  have growth : x+y < u+v := by
    by_cases h : x+y < u+v
    · exact h
    · have p := Int.mul_nonneg (show 0 ≤ (y-v)-(u-x) by omega) (show 0 ≤ u+x by omega)
      have q := Int.mul_pos (show 0 < y-v by omega) (show 0 < (y+v)-(u+x) by omega)
      grind
  have parity (s t : Int) : (s*s+t*t) % 2 = (s+t) % 2 := by
    calc
      _ = ((s*s)%2 + (t*t)%2)%2 := Int.add_emod _ _ _
      _ = (s%2 + t%2)%2 := by rw [square_mod_two, square_mod_two]
      _ = _ := (Int.add_emod _ _ _).symm
  have eqmod : (x+y)%2 = (u+v)%2 := (parity x y).symm.trans ((congrArg (· % 2) same).trans (parity u v))
  omega

/-- The distance between the square roots of the extreme pair sums. -/
theorem four_root_gap {a b c d : Int} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h : SquareFour a b c d) :
    ∃ x y : Int, 0 ≤ x ∧ x < y ∧ x*x = a+b ∧ y*y = c+d ∧
      8*(x+y)+16 ≤ (y-x)*(y-x) := by
  obtain ⟨⟨x,hx,ex⟩, ⟨u,hu,eu⟩, ⟨r,hr,er⟩, ⟨s,hs,es⟩, ⟨v,hv,ev⟩, ⟨y,hy,ey⟩⟩ := h
  have outer := nested_root_sums (x:=x) (y:=y) (u:=u) (v:=v) hx
    (root_lt hu (by omega)) (root_lt hv (by omega))
    (root_lt hy (by omega)) (root_lt hy (by omega)) (by omega)
  have inner := nested_root_sums (x:=u) (y:=v) (u:=r) (v:=s) hu
    (root_lt hr (by omega)) (root_lt hs (by omega))
    (root_lt hv (by omega)) (root_lt hv (by omega)) (by omega)
  have sums := square_mono (show 0 ≤ x+y+4 by omega) (show x+y+4 ≤ r+s by omega)
  have remainder : 0 ≤ (r-s)*(r-s) := by
    by_cases hsign : 0 ≤ r-s
    · exact Int.mul_nonneg hsign hsign
    · have hpos : 0 ≤ s-r := by omega
      have := Int.mul_nonneg hpos hpos
      grind
  refine ⟨x,y,hx,root_lt hy (by omega),ex,ey,?_⟩
  grind

/-- A numerical consequence of the gap for a four whose total is at the census frontier or above. -/
theorem fourth_gt_of_frontier {a b c d : Int} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h : SquareFour a b c d) (frontier : 20_000_000_000_000 ≤ a+b+c+d) :
    5_011_200_000_000 < d := by
  obtain ⟨x,y,hx,hxy,ex,ey,gap⟩ := four_root_gap hab hbc hcd h
  by_cases large : 5_011_200_000_000 < d
  · exact large
  · have xlo : 3_158_000 < x :=
      root_lt hx (show (3_158_000 : Int)*3_158_000 < x*x by omega)
    have width : 7_100 < y-x :=
      root_lt (by omega) (show (7_100 : Int)*7_100 < (y-x)*(y-x) by omega)
    have h₁ := Int.mul_nonneg (show 0 ≤ y-x-7100 by omega) (show 0 ≤ y+x by omega)
    grind

/-- The census premise is explicit. The Lean kernel checks its consequence for all positive sextuples. -/
theorem six_gt_of_frontier (v : Fin 6 → Int) (h : PositiveSix v)
    (frontier : 20_000_000_000_000 ≤ v 0 + v 1 + v 2 + v 3) :
    5_011_200_000_000 < v 3 ∧ 5_011_200_000_000 < v 5 := by
  obtain ⟨_,ord,pair⟩ := h
  have four : SquareFour (v 0) (v 1) (v 2) (v 3) :=
    ⟨pair 0 1 (by decide), pair 0 2 (by decide), pair 0 3 (by decide),
     pair 1 2 (by decide), pair 1 3 (by decide), pair 2 3 (by decide)⟩
  have bound := fourth_gt_of_frontier (ord 0 1 (by decide)) (ord 1 2 (by decide))
    (ord 2 3 (by decide)) four frontier
  exact ⟨bound, Int.lt_trans bound (ord 3 5 (by decide))⟩

end PairwiseSquares
