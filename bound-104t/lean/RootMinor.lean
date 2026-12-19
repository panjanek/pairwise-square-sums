import SquareGaps

/-! A determinant of mixed differences in a 3 × 3 array of square roots.
    All estimates use exact arithmetic on the entries of the array. -/
namespace PairwiseSquares.RootMinor

private theorem possum {x y : Rat} (hx : 0 < x) (hy : 0 < y) : 0 < x+y := by grind
private theorem nonneg {x : Rat} (hx : 0 < x) : 0 ≤ x := by grind
private theorem pmul {x y z w : Rat} (hx : 0 ≤ x) (hw : 0 ≤ w)
    (h : x ≤ y) (k : z ≤ w) : x*z ≤ y*w := by
  have := Rat.mul_le_mul_of_nonneg_left k hx
  have := Rat.mul_le_mul_of_nonneg_right h hw
  grind
private theorem smul {x y z w : Rat} (hx : 0 < x) (hw : 0 < w)
    (h : x < y) (k : z < w) : x*z < y*w := by
  have := Rat.mul_lt_mul_of_pos_left k hx
  have := Rat.mul_lt_mul_of_pos_right h hw
  grind

private theorem qpos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a/b := by
  apply (Rat.lt_div_iff hb).2
  grind
private theorem qeq {a b : Rat} (hb : 0 < b) : a/b*b = a :=
  Rat.div_mul_cancel (by grind)
private theorem crossLt {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) :
    a/b < c/d ↔ a*d < c*b := by
  have ha := qeq (a:=a) hb
  have hc := qeq (a:=c) hd
  have hbd := Rat.mul_pos hb hd
  constructor
  · intro h
    have := Rat.mul_lt_mul_of_pos_right h hbd
    grind
  · intro h
    apply (Rat.mul_lt_mul_right hbd).mp
    grind
private theorem crossLe {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) :
    a/b ≤ c/d ↔ a*d ≤ c*b := by
  have := crossLt (a:=c) (c:=a) hd hb
  grind

private theorem mediant {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) (h : a/b < c/d) :
    a/b < (a+c)/(b+d) ∧ (a+c)/(b+d) < c/d := by
  have h' := (crossLt hb hd).mp h
  constructor
  · apply (crossLt hb (possum hb hd)).mpr
    grind
  · apply (crossLt (possum hb hd) hd).mpr
    grind

/-- A column, in increasing order of the three row members. -/
structure Col (A B L : Rat) where
  x : Rat
  y : Rat
  z : Rat
  lx : L ≤ x
  xy : x < y
  yz : y < z
  gap₁ : y*y-x*x = A
  gap₂ : z*z-y*y = B

private def slope {A B L : Rat} (c : Col A B L) :=
  (c.z/c.x)*((c.y+c.z)/(c.x+c.y))

private def lo {A B L : Rat} (c d : Col A B L) := (c.y-c.x)-(d.y-d.x)
private def hi {A B L : Rat} (c d : Col A B L) := (c.z-c.y)-(d.z-d.y)

structure Step {A B L : Rat} (c d : Col A B L) (T : Rat) : Prop where
  shift : d.x*d.x-c.x*c.x = T

private theorem shiftRoots {A B L T : Rat} {c d : Col A B L} (h : Step c d T) :
    d.y*d.y-c.y*c.y = T ∧ d.z*d.z-c.z*c.z = T := by
  have := h.shift
  have := c.gap₁
  have := c.gap₂
  have := d.gap₁
  have := d.gap₂
  grind

/-- Moving right decreases the ratio between the higher and lower roots in a column. -/
private theorem tilt {x y u v s t : Rat} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (hs : 0 < s) (ht : 0 < t)
    (a : y*y-x*x=s) (b : u*u-x*x=t) (c : v*v-y*y=t) : v/u < y/x := by
  have identity : (y*u-v*x)*(y*u+v*x)=s*t := by grind
  have hp := Rat.mul_pos hs ht
  have hsum := possum (Rat.mul_pos hy hu) (Rat.mul_pos hv hx)
  have := (Rat.mul_pos_iff_of_pos_right hsum).mp (show 0 < (y*u-v*x)*(y*u+v*x) by grind)
  apply (crossLt hu hx).2
  grind

/-- Exact upper bound for the relative change of a pair of root ratios. -/
private theorem tiltCap {x y u v s t L e : Rat}
    (hL : 0 < L) (hx : L ≤ x) (hy : L ≤ y) (hu : L ≤ u) (hv : L ≤ v)
    (he : 0 ≤ e) (hcap : s*t ≤ 2*e*(L*L)*(L*L))
    (a : y*y-x*x=s) (b : u*u-x*x=t) (c : v*v-y*y=t) :
    y*u ≤ (1+e)*(v*x) := by
  have l2 := Rat.mul_pos hL hL
  have lo₁ := pmul (nonneg hL) (show 0 ≤ u by grind) hy hu
  have lo₂ := pmul (nonneg hL) (show 0 ≤ x by grind) hv hx
  have p := pmul (nonneg l2) (show 0 ≤ y*u+v*x by grind) lo₂
    (show 2*(L*L) ≤ y*u+v*x by grind)
  have pe := Rat.mul_le_mul_of_nonneg_left p he
  have identity : (y*u-v*x)*(y*u+v*x)=s*t := by grind
  apply Classical.byContradiction
  intro hn
  have := Rat.mul_lt_mul_of_pos_right (show e*(v*x) < y*u-v*x by grind)
    (show 0 < y*u+v*x by grind)
  grind

private def meanInv (a b : Rat) := 1/a+1/b

private theorem mixed {x y u v s t : Rat} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (a : y*y-x*x=s) (a' : v*v-u*u=s)
    (b : u*u-x*x=t) (_b' : v*v-y*y=t) :
    ((y-x)-(v-u))*((x+u)*(y+v)) = (s*t)*meanInv (x+y) (u+v) := by
  have f (m n k : Rat) (hm : 0<m) (hn : 0<n) (h : n*n-m*m=k) :
      (n-m) = k*(1/(m+n)) := by
    have := qeq (a:=1) (possum hm hn)
    grind
  have p := f x y s hx hy a
  have q := f u v s hu hv a'
  have p' : (u-x)*(x+u)=t := by grind
  have q' : (v-y)*(y+v)=t := by grind
  unfold meanInv
  calc
    _ = ((u-x)*(x+u))*(y+v)-((v-y)*(y+v))*(x+u) := by grind
    _ = t*((y-x)+(v-u)) := by rw [p',q']; grind
    _ = _ := by rw [p,q]; grind

private theorem invpos {x : Rat} (h : 0<x) : 0<1/x := qpos (by decide) h
private theorem posMean {x y : Rat} (hx : 0<x) (hy : 0<y) : 0<meanInv x y :=
  possum (invpos hx) (invpos hy)

private theorem cancel {x y k : Rat} (hk : 0<k) (eq : x*k=y*k) : x=y := by
  have lt := Rat.mul_lt_mul_right (a:=x) (b:=y) hk
  have gt := Rat.mul_lt_mul_right (a:=y) (b:=x) hk
  grind

private theorem flipRatio {a b : Rat} (ha : 0<a) (hb : 0<b) : (1/a)/(1/b) = b/a := by
  apply cancel (Rat.mul_pos (invpos hb) ha)
  have h := qeq (a:=1) ha
  have k := qeq (a:=1) hb
  have p := qeq (a:=1/a) (invpos hb)
  have q := qeq (a:=b) ha
  grind

private theorem ratioId {a b c d s t A B U V : Rat}
    (hb : 0<b) (hV : 0<V)
    (hs : 0<s) (ht : 0<t) (hA : 0<A) (hB : 0<B)
    (p : a*(A*B)=s*t*U) (q : b*(B*c)=d*t*V) :
    (a*d)/(b*s) = (c/A)*(U/V) := by
  have hbs := Rat.mul_pos hb hs
  have p₁ := qeq (a:=a*d) hbs
  have p₂ := qeq (a:=c) hA
  have p₃ := qeq (a:=U) hV
  have pos := Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (Rat.mul_pos hbs hA) hV) ht) hB
  apply cancel pos
  grind

private theorem Col.pos {A B L : Rat} (c : Col A B L) (hl : 0<L) :
    0<c.x ∧ 0<c.y ∧ 0<c.z := by
  have := c.lx; have := c.xy; have := c.yz
  grind

private theorem factors {A B L T : Rat} {c d : Col A B L} (h : Step c d T)
    (hl : 0<L) (ha : 0<A) (hb : 0<B) (ht : 0<T) :
    d.z/d.x < c.z/c.x ∧ (d.y+d.z)/(d.x+d.y) < (c.y+c.z)/(c.x+c.y) := by
  obtain ⟨px,py,pz⟩ := c.pos hl; obtain ⟨qx,qy,qz⟩ := d.pos hl
  obtain ⟨ty,tz⟩ := shiftRoots h
  have xy := tilt px py qx qy ha ht c.gap₁ h.shift ty
  have yz := tilt py pz qy qz hb ht c.gap₂ ty tz
  have xz := tilt px pz qx qz (possum ha hb) ht
    (show c.z*c.z-c.x*c.x=A+B by have := c.gap₁; have := c.gap₂; grind) h.shift tz
  refine ⟨xz, (crossLt (possum qx qy) (possum px py)).mpr ?_⟩
  have := (crossLt qx px).mp xy
  have := (crossLt qy py).mp yz
  have := (crossLt qx px).mp xz
  grind

private theorem mixedPos {D U X Y s t : Rat} (hs : 0<s) (ht : 0<t) (hu : 0<U)
    (hx : 0<X) (hy : 0<Y) (eq : D*(X*Y)=s*t*U) : 0<D := by
  have := Rat.mul_pos (Rat.mul_pos hs ht) hu
  exact (Rat.mul_pos_iff_of_pos_right (Rat.mul_pos hx hy)).mp (by grind)

private def ratio {A B L : Rat} (c d : Col A B L) := (lo c d*B)/(hi c d*A)

private theorem stepSandwich {A B L T : Rat} {c d : Col A B L} (h : Step c d T)
    (hl : 0<L) (ha : 0<A) (hb : 0<B) (ht : 0<T) :
    0<lo c d ∧ 0<hi c d ∧ slope d < ratio c d ∧ ratio c d < slope c := by
  obtain ⟨px,py,pz⟩ := c.pos hl; obtain ⟨qx,qy,qz⟩ := d.pos hl
  have p := possum px py; have q := possum qx qy
  have r := possum py pz; have s := possum qy qz
  have x := possum px qx; have y := possum py qy; have z := possum pz qz
  obtain ⟨ty,tz⟩ := shiftRoots h
  have eq₁ := mixed px py qx qy c.gap₁ d.gap₁ h.shift ty
  have eq₂ := mixed py pz qy qz c.gap₂ d.gap₂ ty tz
  have pl : 0<lo c d := mixedPos ha ht (posMean p q) x y eq₁
  have ph : 0<hi c d := mixedPos hb ht (posMean r s) y z eq₂
  have ri : ratio c d = ((c.z+d.z)/(c.x+d.x))*
      (meanInv (c.x+c.y) (d.x+d.y)/meanInv (c.y+c.z) (d.y+d.z)) :=
    ratioId ph (posMean r s) ha ht x y eq₁ eq₂
  obtain ⟨fz,fs⟩ := factors h hl ha hb ht
  have M := mediant qx px fz
  have mz : d.z/d.x < (c.z+d.z)/(c.x+d.x) ∧ (c.z+d.z)/(c.x+d.x) < c.z/c.x := by
    simpa [Rat.add_comm] using M
  have fii : (1/(d.x+d.y))/(1/(d.y+d.z)) < (1/(c.x+c.y))/(1/(c.y+c.z)) := by
    rw [flipRatio q s,flipRatio p r]; exact fs
  have N := mediant (invpos s) (invpos r) fii
  rw [flipRatio q s,flipRatio p r] at N
  have mi : (d.y+d.z)/(d.x+d.y) < meanInv (c.x+c.y) (d.x+d.y)/meanInv (c.y+c.z) (d.y+d.z) ∧
      meanInv (c.x+c.y) (d.x+d.y)/meanInv (c.y+c.z) (d.y+d.z) < (c.y+c.z)/(c.x+c.y) := by
    simpa [meanInv,Rat.add_comm] using N
  refine ⟨pl,ph,?_,?_⟩ <;> rw [ri] <;> unfold slope
  · exact smul (qpos qz qx) (qpos (posMean p q) (posMean r s)) mz.1 mi.1
  · exact smul (qpos z x) (qpos r p) mz.2 mi.2

private theorem scalarDiv {a b k : Rat} (hb : 0<b) : k*(a/b)=(k*a)/b := by
  apply cancel hb
  rw [Rat.mul_assoc, qeq hb, qeq hb]

private theorem ratioCap {y x v u k : Rat} (hx : 0<x) (hu : 0<u)
    (h : y*u ≤ k*(v*x)) : y/x ≤ k*(v/u) := by
  rw [scalarDiv hu]
  exact (crossLe hx hu).mpr (by rwa [Rat.mul_assoc])

private theorem slopeCap {A B L T E : Rat} {c d : Col A B L} (h : Step c d T)
    (hl : 0<L) (ha : 0<A) (hb : 0<B) (ht : 0<T) (he : 0≤E)
    (hcap : (A+B)*T ≤ 2*E*(L*L)*(L*L)) :
    slope c ≤ (1+E)*(1+E)*slope d := by
  obtain ⟨px,py,pz⟩ := c.pos hl; obtain ⟨qx,qy,qz⟩ := d.pos hl
  have lx := c.lx; have ly : L ≤ c.y := by have := c.xy; grind
  have lz : L ≤ c.z := by have := c.yz; grind
  have lu := d.lx; have lv : L ≤ d.y := by have := d.xy; grind
  have lw : L ≤ d.z := by have := d.yz; grind
  obtain ⟨ty,tz⟩ := shiftRoots h
  have xy := tiltCap hl lx ly lu lv he (s:=A) (t:=T)
    (by have := Rat.mul_pos hb ht; grind) c.gap₁ h.shift ty
  have yz := tiltCap hl ly lz lv lw he (s:=B) (t:=T)
    (by have := Rat.mul_pos ha ht; grind) c.gap₂ ty tz
  have xz := tiltCap hl lx lz lu lw he hcap
    (show c.z*c.z-c.x*c.x=A+B by have := c.gap₁; have := c.gap₂; grind) h.shift tz
  have same := Rat.mul_nonneg he (nonneg (Rat.mul_pos py qy))
  have f := ratioCap px qx xz
  have g := ratioCap (possum px py) (possum qx qy)
    (y:=c.y+c.z) (v:=d.y+d.z) (k:=1+E) (by grind)
  have bound := pmul (nonneg (qpos pz px))
    (nonneg (Rat.mul_pos (show 0<1+E by grind) (qpos (possum qy qz) (possum qx qy)))) f g
  unfold slope
  grind

private theorem smallInv {A L : Rat} (hl : 0<L) (ha : 2*L≤A) : (1/A)*(2*L)≤1 := by
  have pos : 0<A := by grind
  have := Rat.mul_le_mul_of_nonneg_left ha (nonneg (invpos pos))
  have := qeq (a:=1) pos
  grind

private theorem mixedCap {x y u v s t L : Rat} (hL : 0<L)
    (hx : L≤x) (hy : L≤y) (hu : L≤u) (hv : L≤v)
    (hs : 0<s) (ht : 0<t)
    (a : y*y-x*x=s) (a' : v*v-u*u=s) (b : u*u-x*x=t) (b' : v*v-y*y=t) :
    4*(L*L*L)*((y-x)-(v-u)) ≤ s*t := by
  have px : 0<x := by grind
  have py : 0<y := by grind
  have pu : 0<u := by grind
  have pv : 0<v := by grind
  have eq := mixed px py pu pv a a' b b'
  have pd := mixedPos hs ht (posMean (possum px py) (possum pu pv)) (possum px pu) (possum py pv) eq
  have p := pmul (show 0≤2*L by grind) (nonneg (possum py pv))
    (show 2*L≤x+u by grind) (show 2*L≤y+v by grind)
  have q := Rat.mul_le_mul_of_nonneg_left p (nonneg pd)
  have r := Rat.mul_le_mul_of_nonneg_right q (nonneg hL)
  have u₁ := smallInv hL (A:=x+y) (by grind)
  have u₂ := smallInv hL (A:=u+v) (by grind)
  have cap : meanInv (x+y) (u+v)*L ≤ 1 := by unfold meanInv; grind
  have fin := Rat.mul_le_mul_of_nonneg_left cap (nonneg (Rat.mul_pos hs ht))
  rw [eq] at r
  calc
    _ = ((y-x)-(v-u))*(2*L*(2*L))*L := by grind
    _ ≤ _ := r
    _ = (s*t)*(meanInv (x+y) (u+v)*L) := Rat.mul_assoc _ _ _
    _ ≤ _ := by simpa using fin

private theorem crossBounds {A B L T : Rat} {c d : Col A B L} (h : Step c d T)
    (hl : 0<L) (ha : 0<A) (hb : 0<B) (ht : 0<T) :
    4*(L*L*L)*lo c d ≤ A*T ∧ 4*(L*L*L)*hi c d ≤ B*T := by
  have lx := c.lx; have ly : L ≤ c.y := by have := c.xy; grind
  have lz : L ≤ c.z := by have := c.yz; grind
  have lu := d.lx; have lv : L ≤ d.y := by have := d.xy; grind
  have lw : L ≤ d.z := by have := d.yz; grind
  obtain ⟨ty,tz⟩ := shiftRoots h
  exact ⟨mixedCap hl lx ly lu lv ha ht c.gap₁ d.gap₁ h.shift ty,
    mixedCap hl ly lz lv lw hb ht c.gap₂ d.gap₂ ty tz⟩

private theorem productRatio {a b d f A B k : Rat} (hb : 0<b) (hf : 0<f)
    (hA : 0<A) (hB : 0<B) (h : (a*B)/(b*A) ≤ k*((d*B)/(f*A))) : a*f ≤ k*d*b := by
  rw [scalarDiv (Rat.mul_pos hf hA)] at h
  have r := (crossLe (Rat.mul_pos hb hA) (Rat.mul_pos hf hA)).mp h
  apply Classical.byContradiction
  intro hn
  have := Rat.mul_lt_mul_of_pos_right (show k*d*b < a*f by grind) (Rat.mul_pos hB hA)
  grind

private theorem productStrict {a b d f A B : Rat} (hb : 0<b) (hf : 0<f)
    (hA : 0<A) (hB : 0<B) (h : (d*B)/(f*A) < (a*B)/(b*A)) : d*b < a*f := by
  have p := (crossLt (Rat.mul_pos hf hA) (Rat.mul_pos hb hA)).mp h
  apply (Rat.mul_lt_mul_right (Rat.mul_pos hB hA)).mp
  grind

/-- The determinant of the adjacent mixed differences in three ordered columns. -/
def minor {A B L : Rat} (c d f : Col A B L) := lo c d*hi d f-lo d f*hi c d

theorem minor_pos {A B C D L : Rat} {x y z : Col A B L} (p : Step x y C)
    (q : Step y z D) (hl : 0<L) (ha : 0<A) (hb : 0<B) (hc : 0<C) (hd : 0<D) :
    0 < minor x y z := by
  obtain ⟨_,i,lo₁,_⟩ := stepSandwich p hl ha hb hc
  obtain ⟨_,j,_,hi₂⟩ := stepSandwich q hl ha hb hd
  have h : ratio y z < ratio x y := by grind
  have := productStrict i j ha hb h
  unfold minor
  grind

private theorem smallGrowth {a b u v E : Rat} (hu : 0<u) (hv : 0<v)
    (he : 0≤E) (he₁ : E≤1) (p : a*b ≤ (1+E)*(1+E)*u*v) :
    a*b-u*v ≤ 3*E*(u*v) := by
  have q := Rat.mul_le_mul_of_nonneg_left he₁ he
  have := Rat.mul_le_mul_of_nonneg_right q (nonneg (Rat.mul_pos hu hv))
  grind

theorem minor_bound {A B C D L : Rat} {x y z : Col A B L} (p : Step x y C)
    (q : Step y z D) (hl : 0<L) (ha : 0<A) (hb : 0<B) (hc : 0<C) (hd : 0<D)
    (narrow : (A+B)*(C+D) ≤ 2*L^4) :
    32*L^10*minor x y z ≤ 3*A*B*(A+B)*C*D*(C+D) := by
  let e := (A+B)*(C+D)/(2*L^4)
  have ll := Rat.mul_pos hl hl
  have l4 := Rat.mul_pos ll ll
  have denom : 0<2*L^4 := by grind
  have pe : 0<e := qpos (Rat.mul_pos (possum ha hb) (possum hc hd)) denom
  have e_eq : e*(2*L^4)=(A+B)*(C+D) := qeq denom
  have e_le : e≤1 := by
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_lt_mul_of_pos_right (show 1<e by grind) denom
    grind
  obtain ⟨_,i,_,upper⟩ := stepSandwich p hl ha hb hc
  obtain ⟨j,k,lower,_⟩ := stepSandwich q hl ha hb hd
  have full : Step x z (C+D) := ⟨by have := p.shift; have := q.shift; grind⟩
  have hcap := slopeCap full hl ha hb (possum hc hd) (nonneg pe)
    (show (A+B)*(C+D) ≤ 2*e*(L*L)*(L*L) by grind)
  have kp := Rat.mul_pos (possum (by decide : (0:Rat)<1) pe) (possum (by decide : (0:Rat)<1) pe)
  have chained := Rat.mul_lt_mul_of_pos_left lower kp
  have bound : ratio x y ≤ ((1+e)*(1+e))*ratio y z := by grind
  have prod := productRatio i k ha hb bound
  have growth := smallGrowth j i (nonneg pe) e_le prod
  have s := (crossBounds p hl ha hb hc).2
  have t := (crossBounds q hl ha hb hd).1
  have ll3 := Rat.mul_pos ll hl
  have lpos : 0<4*(L*L*L) := by grind
  have st := pmul (nonneg (Rat.mul_pos lpos j)) (nonneg (Rat.mul_pos hb hc)) t s
  have weighted := Rat.mul_le_mul_of_nonneg_left st (show 0≤3*e by grind)
  have cap := Rat.mul_le_mul_of_nonneg_left growth (nonneg (Rat.mul_pos lpos lpos))
  have short : 16*L^6*minor x y z ≤ 3*e*(A*D)*(B*C) := by
    unfold minor
    grind
  have final := Rat.mul_le_mul_of_nonneg_right short (nonneg denom)
  calc
    _ = (16*L^6*minor x y z)*(2*L^4) := by grind
    _ ≤ _ := final
    _ = (3*(A*D)*(B*C))*(e*(2*L^4)) := by grind only
    _ = _ := by rw [e_eq]; grind only

end PairwiseSquares.RootMinor
