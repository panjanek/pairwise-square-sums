import RootMinor
import MinorParity
import MinorBounds

/-! Join the rational inequality and integral divisibility on the same nine roots. -/
namespace PairwiseSquares.SixMinor

open MinorParity

private theorem sqle {x y : Int} (hx : 0≤x) (h : x≤y) : x*x≤y*y := by
  have := Int.mul_nonneg (show 0≤y-x by omega) (show 0≤y+x by omega)
  grind

private theorem rootLt {x y : Int} (hy : 0≤y) (lt : x*x<y*y) : x<y := by
  by_cases h : x<y
  · exact h
  · have := sqle hy (show y≤x by omega); omega

private theorem rootLower {x L : Int} (hl : 0<L) (hx : 0≤x) (h : L*L≤x*x) : L≤x := by
  by_cases p : L≤x
  · exact p
  · have := Int.mul_pos (show 0<L-x by omega) (show 0<L+x by omega); grind

private def colOf {v : Fin 6 → Int} (g : RootGrid v)
    (ord : ∀ i j : Fin 3, i<j → v (row i)<v (row j) ∧ v (col i)<v (col j))
    {L : Int} (hl : 0<L) (lower : L*L≤v 0+v 3) (j : Fin 3) :
    RootMinor.Col ((v 1-v 0 : Int):Rat) ((v 2-v 1 : Int):Rat) (L:Rat) := by
  let t := col j
  have e₀ : g.r 0 j*g.r 0 j=v 0+v t := g.square 0 j
  have e₁ : g.r 1 j*g.r 1 j=v 1+v t := g.square 1 j
  have e₂ : g.r 2 j*g.r 2 j=v 2+v t := g.square 2 j
  have tlo : v 3≤v t := by
    by_cases eq : j=0
    · subst j; exact Int.le_refl _
    · exact Int.le_of_lt (ord 0 j (by omega)).2
  refine ⟨(g.r 0 j:Int),(g.r 1 j:Int),(g.r 2 j:Int),?_,?_,?_,?_,?_⟩
  · exact Rat.intCast_le_intCast.mpr (rootLower hl (g.nonneg 0 j)
      (Int.le_trans lower (by rw [e₀]; exact Int.add_le_add_left tlo _)))
  · have o : v 0<v 1 := (ord 0 1 (by decide)).1
    exact Rat.intCast_lt_intCast.mpr (rootLt (g.nonneg 1 j) (by omega))
  · have o : v 1<v 2 := (ord 1 2 (by decide)).1
    exact Rat.intCast_lt_intCast.mpr (rootLt (g.nonneg 2 j) (by omega))
  · exact_mod_cast (show g.r 1 j*g.r 1 j-g.r 0 j*g.r 0 j=v 1-v 0 by omega)
  · exact_mod_cast (show g.r 2 j*g.r 2 j-g.r 1 j*g.r 1 j=v 2-v 1 by omega)

private theorem grid_facts (v : Fin 6 → Int) (g : RootGrid v)
    (ord : ∀ i j : Fin 3, i<j → v (row i)<v (row j) ∧ v (col i)<v (col j))
    {L : Int} (hl : 0<L) (lower : L*L≤v 0+v 3) :
    0<g.det ∧ ((v 2-v 0)*(v 5-v 3)≤2*L^4 →
    32*L^10*g.det ≤ 3*(v 1-v 0)*(v 2-v 1)*((v 1-v 0)+(v 2-v 1))*
      (v 4-v 3)*(v 5-v 4)*((v 4-v 3)+(v 5-v 4))) := by
  let u := colOf g ord hl lower
  have step (i j : Fin 3) : RootMinor.Step (u i) (u j) ((v (col j)-v (col i):Int):Rat) := by
    constructor
    change (g.r 0 j:Rat)*(g.r 0 j:Rat)-(g.r 0 i:Rat)*(g.r 0 i:Rat)=_
    exact_mod_cast (show g.r 0 j*g.r 0 j-g.r 0 i*g.r 0 i=v (col j)-v (col i) by
      rw [g.square, g.square]; omega)
  have lp : (0:Rat)<(L:Rat) := Rat.intCast_lt_intCast.mpr hl
  have gap {s t : Int} (lt : s<t) : (0:Rat)<((t-s:Int):Rat) :=
    Rat.intCast_lt_intCast.mpr (show (0:Int)<t-s by omega)
  have idet : (g.det : Rat) = RootMinor.minor (u 0) (u 1) (u 2) := by
    unfold RootGrid.det RootGrid.mixed
    simp only [Rat.intCast_mul, Rat.intCast_sub]
    rfl
  have strict := RootMinor.minor_pos (step 0 1) (step 1 2) lp
    (gap (ord 0 1 (by decide)).1) (gap (ord 1 2 (by decide)).1)
    (gap (ord 0 1 (by decide)).2) (gap (ord 1 2 (by decide)).2)
  rw [← idet] at strict
  refine ⟨Rat.intCast_lt_intCast.mp strict,?_⟩
  intro hn
  have narrow : ((v 1-v 0 : Int)+(v 2-v 1))*((v 4-v 3)+(v 5-v 4)) ≤ 2*L^4 := by
    have a : (v 1-v 0)+(v 2-v 1)=v 2-v 0 := by omega
    have b : (v 4-v 3)+(v 5-v 4)=v 5-v 3 := by omega
    rw [a,b]; omega
  have bound := RootMinor.minor_bound (step 0 1) (step 1 2) lp
    (gap (ord 0 1 (by decide)).1) (gap (ord 1 2 (by decide)).1)
    (gap (ord 0 1 (by decide)).2) (gap (ord 1 2 (by decide)).2)
    (by exact_mod_cast narrow)
  rw [← idet] at bound
  exact_mod_cast bound

theorem grid_det_positive (v : Fin 6 → Int) (g : RootGrid v)
    (ord : ∀ i j : Fin 3, i<j → v (row i)<v (row j) ∧ v (col i)<v (col j))
    {L : Int} (hl : 0<L) (lower : L*L≤v 0+v 3) : 0<g.det :=
  (grid_facts v g ord hl lower).1

/-- The two triples may interleave in the original sextuple. -/
theorem condition_of_grid (v : Fin 6 → Int) (g : RootGrid v)
    (ord : ∀ i j : Fin 3, i<j → v (row i)<v (row j) ∧ v (col i)<v (col j))
    (dvd : 8 ∣ g.det) : MinorBounds.MinorCondition v 256 := by
  intro L hl lower
  obtain ⟨pos,estimate⟩ := grid_facts v g ord hl lower
  obtain ⟨k,divides⟩ := dvd
  by_cases wide : 2*L^4 < (v 2-v 0)*(v 5-v 3)
  · exact Or.inl wide
  right
  have raw := estimate (by omega)
  have mul := Int.mul_nonneg (show 0≤g.det-8 by omega)
    (show 0≤L^10 from Int.pow_nonneg (show 0≤L by omega))
  grind

/-- Every positive integral sextuple satisfies the determinant gap condition. -/
theorem six_minor_condition (v : Fin 6 → Int) (h : PositiveSix v) :
    MinorBounds.MinorCondition v 256 := by
  let g := RootGrid.ofPositive v h
  apply condition_of_grid v g _ (g.det_dvd_eight h)
  intro i j ij
  exact ⟨h.2.1 _ _ (by change i.val<j.val; omega),
    h.2.1 _ _ (by change i.val+3<j.val+3; omega)⟩

theorem largest_gt_of_minor (v : Fin 6 → Int) (h : PositiveSix v)
    (frontier : 20_000_000_000_000 ≤ v 0+v 1+v 2+v 3) : 5_261_000_000_000 < v 5 :=
  MinorBounds.largest_gt_256 v h (six_minor_condition v h) frontier

theorem ten_trillion_sum_cap (v : Fin 6 → Int) (h : PositiveSix v)
    (cap : v 5≤10_000_000_000_000) : v 0+v 1+v 2+v 3 < 38_203_000_000_000 :=
  MinorBounds.ten_trillion_cap_256 v h (six_minor_condition v h) cap

end PairwiseSquares.SixMinor
