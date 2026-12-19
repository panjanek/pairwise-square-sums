import SquareGaps

/-! Separation of two disjoint member gaps, from the four cross-pair square roots. -/
namespace PairwiseSquares

private theorem monoSq {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a*a ≤ b*b := by
  have := Int.mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ b+a by omega)
  grind

private theorem rootLt {a b : Int} (hb : 0 ≤ b) (h : a*a < b*b) : a < b := by
  apply Classical.byContradiction
  intro hn
  have := monoSq hb (show b ≤ a by omega)
  omega

private theorem mulBounds {a b c d : Int} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a*c ≤ b*d := by
  have := Int.mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ d by omega)
  have := Int.mul_nonneg ha (show 0 ≤ d-c by omega)
  grind

/-- Two disjoint gaps of a pairwise-square tuple cannot both be small.
    L is any nonnegative lower bound on the root of the smallest cross sum. -/
theorem rectangle_gap_product {a b c d L : Int} (hab : a < b) (hcd : c < d)
    (ac : IsSquare (a+c)) (ad : IsSquare (a+d))
    (bc : IsSquare (b+c)) (bd : IsSquare (b+d))
    (hL : 0 ≤ L) (lower : L*L ≤ a+c) : 8*L*L*L ≤ (b-a)*(d-c) := by
  obtain ⟨x,hx,ex⟩ := ac
  obtain ⟨u,hu,eu⟩ := ad
  obtain ⟨v,hv,ev⟩ := bc
  obtain ⟨y,hy,ey⟩ := bd
  have xu : x < u := rootLt hu (by omega)
  have xv : x < v := rootLt hv (by omega)
  have uy : u < y := rootLt hy (by omega)
  have vy : v < y := rootLt hy (by omega)
  have h := nested_root_sums hx xu xv uy vy (by omega)
  have lx : L ≤ x := by
    apply Classical.byContradiction
    intro hn
    have := monoSq hx (show x ≤ L-1 by omega)
    grind
  have step := mulBounds (a:=2) (c:=2*L) (by decide) (by omega)
    (show 2 ≤ u+v-x-y by omega) (show 2*L ≤ u+x+y-v by omega)
  have identity : (u+v-x-y)*(u+x+y-v) = 2*(y-v)*(v-x) := by grind
  have dg : 2*L ≤ (y-v)*(v-x) := by grind
  have evenRoots := mulBounds (a:=2*L) (c:=2*L) (by omega) (by omega)
    (show 2*L ≤ v+x by omega) (show 2*L ≤ y+v by omega)
  have combined := mulBounds (a:=2*L) (c:=(2*L)*(2*L)) (by omega)
    (Int.mul_nonneg (by omega) (by omega)) dg evenRoots
  have s : b-a = (v-x)*(v+x) := by grind
  have t : d-c = (y-v)*(y+v) := by grind
  rw [s,t]
  grind

private theorem twice_threshold {u v n k : Int} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (prod : n ≤ u*v) (threshold : k*k < n) : 2*k < u+v := by
  have sq : 0 ≤ (u-v)*(u-v) := by
    by_cases h : 0 ≤ u-v
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (show 0 ≤ v-u by omega) (show 0 ≤ v-u by omega)
      grind
  apply Classical.byContradiction
  intro hn
  have := monoSq (show 0 ≤ u+v by omega) (show u+v ≤ 2*k by omega)
  grind

/-- Exclude a largest-member cap using three disjoint gap-product inequalities. -/
theorem largest_gt_from_sum (v : Fin 6 → Int) (h : PositiveSix v) {S B L K : Int}
    (frontier : S ≤ v 0 + v 1 + v 2 + v 3)
    (hL : 0 ≤ L) (lower : L*L ≤ S-2*B)
    (ksq : K*K < 12*(8*L*L*L)) (target : 4*B-S ≤ 4*K) : B < v 5 := by
  obtain ⟨_,ord,pair⟩ := h
  apply Classical.byContradiction
  intro hn
  have h01 := ord 0 1 (by decide)
  have h12 := ord 1 2 (by decide)
  have h23 := ord 2 3 (by decide)
  have h34 := ord 3 4 (by decide)
  have h45 := ord 4 5 (by decide)
  let M := 8*L*L*L
  have lb : L*L ≤ v 0 + v 1 := by omega
  have g14 : M ≤ (v 1-v 0)*(v 4-v 3) :=
    rectangle_gap_product h01 h34 (pair 0 3 (by decide)) (pair 0 4 (by decide))
      (pair 1 3 (by decide)) (pair 1 4 (by decide)) hL (by omega)
  have g24 : M ≤ (v 2-v 1)*(v 4-v 3) :=
    rectangle_gap_product h12 h34 (pair 1 3 (by decide)) (pair 1 4 (by decide))
      (pair 2 3 (by decide)) (pair 2 4 (by decide)) hL (by omega)
  have g35 : M ≤ (v 3-v 2)*(v 5-v 4) :=
    rectangle_gap_product h23 h45 (pair 2 4 (by decide)) (pair 2 5 (by decide))
      (pair 3 4 (by decide)) (pair 3 5 (by decide)) hL (by omega)
  have first := twice_threshold (u:=(v 1-v 0)+2*(v 2-v 1)) (v:=4*(v 4-v 3))
    (by omega) (by omega) (show 12*M ≤ _ by grind) ksq
  have second := twice_threshold (u:=3*(v 3-v 2)) (v:=4*(v 5-v 4))
    (by omega) (by omega) (show 12*M ≤ _ by grind) ksq
  omega

theorem largest_gt_of_rectangles (v : Fin 6 → Int) (h : PositiveSix v)
    (frontier : 20_000_000_000_000 ≤ v 0 + v 1 + v 2 + v 3) :
    5_054_645_704_231 < v 5 :=
  largest_gt_from_sum v h (L:=3_144_949) (K:=54_645_704_231) frontier
    (by decide) (by decide) (by decide) (by decide)

/-- Every sextuple with largest member at most ten trillion has its four-smallest
    sum below this exclusive endpoint. It applies before any further census. -/
theorem ten_trillion_sum_cap (v : Fin 6 → Int) (h : PositiveSix v)
    (cap : v 5 ≤ 10_000_000_000_000) : v 0 + v 1 + v 2 + v 3 < 39_634_439_379_140 := by
  apply Classical.byContradiction
  intro hn
  have := largest_gt_from_sum v h (S:=39_634_439_379_140) (B:=10_000_000_000_000)
    (L:=4_431_076) (K:=91_390_155_215) (by omega) (by decide) (by decide) (by decide) (by decide)
  omega

/-- Every pair sum among the smallest four of a capped sextuple fits this bound. -/
theorem bounded_four_pair {a b c d e f B : Int} (ab : a < b) (bc : b < c)
    (cd : c < d) (de : d < e) (ef : e < f) (cap : f ≤ B) :
    d ≤ B-2 ∧ a+b ≤ 2*B-5 ∧ a+c ≤ 2*B-5 ∧ a+d ≤ 2*B-5 ∧
      b+c ≤ 2*B-5 ∧ b+d ≤ 2*B-5 ∧ c+d ≤ 2*B-5 := by omega

/-- A gap in a sorted base gives a minimum amount of room for two more members. -/
theorem bounded_extension_room {a b d e f B L : Int} (ab : a < b) (de : d < e)
    (ef : e < f) (cap : f ≤ B)
    (ae : IsSquare (a+e)) (af : IsSquare (a+f))
    (be : IsSquare (b+e)) (bf : IsSquare (b+f))
    (hl : 0 ≤ L) (lower : L*L ≤ a+d+1) : 8*L*L*L ≤ (b-a)*(B-d-1) := by
  have h := rectangle_gap_product ab ef ae af be bf hl (by omega)
  have := mulBounds (a:=b-a) (b:=b-a) (c:=f-e) (d:=B-d-1)
    (by omega) (by omega) (by omega) (by omega)
  omega

end PairwiseSquares
