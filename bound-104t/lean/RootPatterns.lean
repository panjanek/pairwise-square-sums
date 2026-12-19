import SecondBand

/-! Integral coordinates for a sextuple with three clustered upper members. -/
namespace PairwiseSquares.RootPatterns
open MinorParity

def leftStep {v} (g : RootGrid v) (i : Fin 3) := g.r i 1-g.r i 0
def rightStep {v} (g : RootGrid v) (i : Fin 3) := g.r i 2-g.r i 1
def cubic (p q : ℤ) := p*q*(p+q)

private theorem mono_row (v : Fin 6 → ℤ) (h : PositiveSix v) {i j : Fin 3} (ij : i<j) :
    v (row i)<v (row j) := h.2.1 _ _ (by change i.val<j.val; exact ij)
private theorem mono_col (v : Fin 6 → ℤ) (h : PositiveSix v) {i j : Fin 3} (ij : i<j) :
    v (col i)<v (col j) := h.2.1 _ _ (by change i.val+3<j.val+3; omega)

private theorem roots {v} (g : RootGrid v) {i j k l : Fin 3}
    (lt : v (row i)+v (col j)<v (row k)+v (col l)) : g.r i j<g.r k l := by
  apply (sq_lt_sq₀ (g.nonneg _ _) (g.nonneg _ _)).mp
  simpa only [sq,g.square] using (show g.r i j*g.r i j<g.r k l*g.r k l by rwa [g.square,g.square])

theorem mixed_two (v : Fin 6 → ℤ) (h : PositiveSix v) (g : RootGrid v)
    {i k j l : Fin 3} (ik : i<k) (jl : j<l) : 2≤g.mixed i k j l := by
  have a := mono_row v h ik
  have b := mono_col v h jl
  have t := nested_root_sums (g.nonneg i j)
    (roots g (i:=i) (j:=j) (k:=k) (l:=j) (by omega))
    (roots g (i:=i) (j:=j) (k:=i) (l:=l) (by omega))
    (roots g (i:=k) (j:=j) (k:=k) (l:=l) (by omega))
    (roots g (i:=i) (j:=l) (k:=k) (l:=l) (by omega))
    (by rw [g.square,g.square,g.square,g.square]; omega)
  unfold RootGrid.mixed
  omega

theorem factors {v} (g : RootGrid v) (i : Fin 3) :
    leftStep g i*(g.r i 1+g.r i 0)=v 4-v 3 ∧
    rightStep g i*(g.r i 2+g.r i 1)=v 5-v 4 := by
  have a := g.square i 0; have b := g.square i 1; have c := g.square i 2
  dsimp [col] at a b c
  unfold leftStep rightStep
  constructor <;> nlinarith only [a,b,c]

/-- Every row lies on the same integral cubic. Subtracting these equations
twice recovers both upper gaps from the four mixed differences. -/
theorem row_equation {v} (g : RootGrid v) (i : Fin 3) :
    (v 4-v 3)*rightStep g i-(v 5-v 4)*leftStep g i = -cubic (leftStep g i) (rightStep g i) := by
  rw [←(factors g i).1,←(factors g i).2]
  unfold cubic leftStep rightStep
  ring

private theorem ratio_roots (v : Fin 6 → ℤ) (h : PositiveSix v) (g : RootGrid v) (j : Fin 3) :
    12*g.r 2 j ≤ 17*g.r 0 j := by
  have x := g.square 0 j; have z := g.square 2 j
  have o : v 2 < v (col j) := h.2.1 _ _ (by change 2<j.val+3; omega)
  have xpos := h.1 0; have y := h.1 (col j)
  change g.r 0 j*g.r 0 j=v 0+v (col j) at x
  change g.r 2 j*g.r 2 j=v 2+v (col j) at z
  apply (sq_le_sq₀ (by have := g.nonneg 2 j; omega) (by have := g.nonneg 0 j; omega)).mp
  nlinarith only [x,z,o,xpos,y]

/-- Both reconstructed steps are positive, and each first-row step is at
most 17/12 times the corresponding third-row step. -/
theorem step_ranges (v : Fin 6 → ℤ) (h : PositiveSix v) (g : RootGrid v) :
    (∀ i, 0<leftStep g i ∧ 0<rightStep g i) ∧
    12*leftStep g 0≤17*leftStep g 2 ∧ 12*rightStep g 0≤17*rightStep g 2 := by
  have pos (i : Fin 3) : 0<leftStep g i ∧ 0<rightStep g i := by
    have a := mono_col v h (i:=0) (j:=1) (by decide)
    have b := mono_col v h (i:=1) (j:=2) (by decide)
    exact ⟨sub_pos.mpr (roots g (by omega)),sub_pos.mpr (roots g (by omega))⟩
  refine ⟨pos,?_,?_⟩
  · have eq := (factors g 0).1.trans (factors g 2).1.symm
    have lim := add_le_add (ratio_roots v h g 1) (ratio_roots v h g 0)
    have w := mul_le_mul_of_nonneg_right lim (pos 2).1.le
    have nz : 0<g.r 0 1+g.r 0 0 := by
      have p := (pos 0).1; unfold leftStep at p; have := g.nonneg 0 0; omega
    exact le_of_mul_le_mul_right (a:=g.r 0 1+g.r 0 0) (by nlinarith only [w,eq]) nz
  · have eq := (factors g 0).2.trans (factors g 2).2.symm
    have lim := add_le_add (ratio_roots v h g 2) (ratio_roots v h g 1)
    have w := mul_le_mul_of_nonneg_right lim (pos 2).2.le
    have nz : 0<g.r 0 2+g.r 0 1 := by
      have p := (pos 0).2; unfold rightStep at p; have := g.nonneg 0 1; omega
    exact le_of_mul_le_mul_right (a:=g.r 0 2+g.r 0 1) (by nlinarith only [w,eq]) nz

theorem span (v : Fin 6 → ℤ) (h : PositiveSix v) (g : RootGrid v)
    {L : ℤ} (pos : 0≤L) (floor : L^2≤v 3) :
    2*L*(leftStep g 0+rightStep g 0)≤v 5-v 3 := by
  have a := g.square 0 0; have c := g.square 0 2
  change g.r 0 0*g.r 0 0=v 0+v 3 at a
  change g.r 0 2*g.r 0 2=v 0+v 5 at c
  have o := h.2.1 3 5 (by decide)
  have v0 := h.1 0
  have low : L≤g.r 0 0 := (sq_le_sq₀ pos (g.nonneg _ _)).mp (by nlinarith only [a,floor,v0])
  have high : g.r 0 0<g.r 0 2 := roots g (by change v 0+v 3<v 0+v 5; omega)
  have step := mul_le_mul_of_nonneg_right (show 2*L≤g.r 0 0+g.r 0 2 by omega) (sub_nonneg.mpr high.le)
  unfold leftStep rightStep
  nlinarith only [a,c,step]

/-- Integral eliminant used by the finite checker. Arguments are the actual
mixed differences, before division by two. -/
def eliminant (A B C D x y : ℤ) :=
  let t := cubic x y
  let mid := cubic (x+C) (y+D)
  let s := cubic (x+C+A) (y+D+B)-mid
  let z := mid-t
  (C*s-A*z)*y-(D*s-B*z)*x+(A*D-B*C)*t

theorem eliminate {A B C D x y l r : ℤ}
    (u : l*y-r*x = -cubic x y)
    (v : l*(y+D)-r*(x+C) = -cubic (x+C) (y+D))
    (w : l*(y+D+B)-r*(x+C+A) = -cubic (x+C+A) (y+D+B)) :
    eliminant A B C D x y=0 := by
  unfold eliminant
  rw [←neg_eq_iff_eq_neg.mpr u,←neg_eq_iff_eq_neg.mpr v,←neg_eq_iff_eq_neg.mpr w]
  ring

/-- Interpolation at 0, 1, and -1 is exact in either coordinate. -/
theorem quadratic_y (A B C D x y : ℤ) :
    2*eliminant A B C D x y =
    (eliminant A B C D x 1+eliminant A B C D x (-1)-2*eliminant A B C D x 0)*y^2+
    (eliminant A B C D x 1-eliminant A B C D x (-1))*y+2*eliminant A B C D x 0 := by
  unfold eliminant cubic; ring

theorem quadratic_x (A B C D x y : ℤ) :
    2*eliminant A B C D x y =
    (eliminant A B C D 1 y+eliminant A B C D (-1) y-2*eliminant A B C D 0 y)*x^2+
    (eliminant A B C D 1 y-eliminant A B C D (-1) y)*x+2*eliminant A B C D 0 y := by
  unfold eliminant cubic; ring

theorem det_positive (v : Fin 6 → ℤ) (h : PositiveSix v) (g : RootGrid v) : 0<g.det := by
  exact SixMinor.grid_det_positive v g
    (fun _ _ lt => ⟨mono_row v h lt,mono_col v h lt⟩) (L:=1) (by decide)
    (by have := h.1 0; have := h.1 3; omega)

def area (p q : Fin 3 → ℤ) := (p 0-p 1)*(q 1-q 2)-(q 0-q 1)*(p 1-p 2)

/-- The finite predicate checked by the independent enumerators. Its numerical
variables are two vectors of three small positive root steps and the fourth
member. All constraints are integral. -/
structure FloorPattern (base L cap : ℤ) where
  p : Fin 3 → ℤ
  q : Fin 3 → ℤ
  u : Fin 3 → ℤ
  d : ℤ
  l : ℤ
  r : ℤ
  floor : base≤d
  ceiling : d+l+r≤cap
  gaps : 0<l ∧ 0<r
  steps : ∀ i, 0<p i ∧ 0<q i
  decrements : ∀ i j, i<j → 2≤p i-p j ∧ 2 ∣ p i-p j ∧ 2≤q i-q j ∧ 2 ∣ q i-q j
  ratios : 12*p 0≤17*p 2 ∧ 12*q 0≤17*q 2
  width : 2*L*(p 0+q 0)≤cap-base
  determinant : 0<area p q ∧ 8 ∣ area p q ∧
    area p q*31805*base^2≤8*(cap-base)^3
  equations : ∀ i, l*q i-r*p i = -cubic (p i) (q i)
  roots : ∀ i, 0<u i ∧ p i*(2*u i+p i)=l ∧ q i*(2*(u i+p i)+q i)=r ∧
    d<u i^2 ∧ u i^2<2*d
  lower_pairs : ∀ i j, i<j → IsSquare ((u i^2-d)+(u j^2-d))
  upper_pairs : IsSquare (2*d+l) ∧ IsSquare (2*d+l+r) ∧ IsSquare (2*d+2*l+r)

abbrev BandPattern (cap : ℤ) := FloorPattern 10249999999999 3201562 cap

theorem necessary_of_floor (v : Fin 6 → ℤ) (h : PositiveSix v) {base L cap : ℤ}
    (lp : 0≤L) (root : L^2≤base) (low : base≤v 3) (top : v 5≤cap) :
    Nonempty (FloorPattern base L cap) := by
  let g := RootGrid.ofPositive v h
  let p := leftStep g
  let q := rightStep g
  have left (i j : Fin 3) : p i-p j=g.mixed i j 0 1 := by unfold p leftStep RootGrid.mixed; ring
  have right (i j : Fin 3) : q i-q j=g.mixed i j 1 2 := by unfold q rightStep RootGrid.mixed; ring
  have det : area p q=g.det := by unfold area RootGrid.det; rw [left,left,right,right]
  have pos := det_positive v h g
  have lr := step_ranges v h g
  have de := h.2.1 3 4 (by decide)
  have ef := h.2.1 4 5 (by decide)
  have wt := span v h g lp (root.trans low)
  refine ⟨{ p:=p, q:=q, u:=fun i => g.r i 0, d:=v 3, l:=v 4-v 3,r:=v 5-v 4,
            floor:=low, ceiling:=by omega, gaps:=⟨by omega,by omega⟩,
            steps:=lr.1, decrements:=?_, ratios:=lr.2, width:=le_trans wt (by omega),
            determinant:=?_, equations:=row_equation g, roots:=?_, lower_pairs:=?_, upper_pairs:=?_ }⟩
  · intro i j ij
    rw [left,right]
    exact ⟨mixed_two v h g ij (by decide),g.mixed_even _ _ _ _,
      mixed_two v h g ij (by decide),g.mixed_even _ _ _ _⟩
  · rw [det]
    refine ⟨pos,g.det_dvd_eight h,?_⟩
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((sq_nonneg L).trans root) low 2)
      (show 0≤g.det*31805 by positivity)
    have b := pow_le_pow_left₀ (show 0≤v 5-v 3 by omega) (show v 5-v 3≤cap-base by omega) 3
    linarith only [a,b,ClusteredTop.det_gap v h]
  · intro i
    have eq := g.square i 0
    change g.r i 0*g.r i 0=v (row i)+v 3 at eq
    have ip := h.1 (row i)
    have lt := h.2.1 (row i) 3 (by change i.val<3; omega)
    have up := g.nonneg i 0
    have pair := factors g i
    unfold p q leftStep rightStep at *
    refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith only [eq,up,ip,lt,h.1 3,pair.1,pair.2]
  · intro i j ij
    have a := g.square i 0; have b := g.square j 0
    change g.r i 0*g.r i 0=v (row i)+v 3 at a
    change g.r j 0*g.r j 0=v (row j)+v 3 at b
    simpa only [sq,a,b,add_sub_cancel_right] using (h.2.2 (row i) (row j) (by exact ij))
  · have a : 2*v 3+(v 4-v 3)=v 3+v 4 := by ring
    have b : 2*v 3+(v 4-v 3)+(v 5-v 4)=v 3+v 5 := by ring
    have c : 2*v 3+2*(v 4-v 3)+(v 5-v 4)=v 4+v 5 := by ring
    exact ⟨a.symm ▸ h.2.2 3 4 (by decide),b.symm ▸ h.2.2 3 5 (by decide),
      c.symm ▸ h.2.2 4 5 (by decide)⟩

theorem necessary (v : Fin 6 → ℤ) (h : PositiveSix v) {cap : ℤ}
    (low : 10249999999999≤v 3) (top : v 5≤cap) : Nonempty (BandPattern cap) :=
  necessary_of_floor v h (by decide) (by decide) low top

theorem largest_gt_of_patterns (v : Fin 6 → ℤ) (h : PositiveSix v) {cap : ℤ}
    (upto : cap≤12000000000000) (band : v 5≤12000000000000 → 10249999999999≤v 3)
    (finite : IsEmpty (BandPattern cap)) : cap<v 5 := by
  by_contra! hcap
  exact (necessary v h (band (hcap.trans upto)) hcap).elim finite.false

/-- The two positive even differences force the first step to be at least
14. This raises the second-largest-member bound without an upper bound on f. -/
theorem second_gt_of_band (v : Fin 6 → ℤ) (h : PositiveSix v)
    (band : v 4≤12000000000000 → 10249999999999≤v 3) :
    10250089639999<v 4 := by
  by_contra! cap
  have hD := band (by omega)
  let g := RootGrid.ofPositive v h
  have m := mixed_two v h g (i:=0) (k:=1) (j:=0) (l:=1) (by decide) (by decide)
  have n := mixed_two v h g (i:=1) (k:=2) (j:=0) (l:=1) (by decide) (by decide)
  have ratio := (step_ranges v h g).2.1
  have fourteen : 14≤leftStep g 0 := by unfold RootGrid.mixed at m n; unfold leftStep at *; omega
  have a := g.square 0 0
  change g.r 0 0*g.r 0 0=v 0+v 3 at a
  have low : 3201562≤g.r 0 0 := (sq_le_sq₀ (by decide) (g.nonneg _ _)).mp (by nlinarith only [a,hD,h.1 0])
  have up : g.r 0 0<g.r 0 1 := roots g (by change v 0+v 3<v 0+v 4; have := h.2.1 3 4 (by decide); omega)
  have gain := mul_le_mul fourteen (show 6403124≤g.r 0 1+g.r 0 0 by omega)
    (by decide : (0:ℤ)≤6403124) (by omega)
  rw [(factors g 0).1] at gain
  omega

end PairwiseSquares.RootPatterns
