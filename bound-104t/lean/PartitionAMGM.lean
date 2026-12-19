import Std

/-! Weighted arithmetic-geometric mean certificates for six gap factors. -/
namespace PairwiseSquares.PartitionAMGM

@[ext] structure Six where
  x : Int
  y : Int
  z : Int
  u : Int
  v : Int
  w : Int

def Six.prod (f : Six) := f.x*f.y*f.z*f.u*f.v*f.w
def Six.nonneg (f : Six) := 0≤f.x ∧ 0≤f.y ∧ 0≤f.z ∧ 0≤f.u ∧ 0≤f.v ∧ 0≤f.w
instance (f : Six) : Decidable f.nonneg := by unfold Six.nonneg; infer_instance
def Six.dot (k f : Six) := k.x*f.x+k.y*f.y+k.z*f.z+k.u*f.u+k.v*f.v+k.w*f.w

private theorem monoMul {a b c d : Int} (ha : 0≤a) (hc : 0≤c)
    (hab : a≤b) (hcd : c≤d) : a*c≤b*d := by
  have := Int.mul_nonneg (show 0≤b-a by omega) (show 0≤d by omega)
  have := Int.mul_nonneg ha (show 0≤d-c by omega)
  grind

private theorem sqnn (x : Int) : 0≤x*x := by
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0≤ -x by omega) (show 0≤ -x by omega)
    grind

private theorem am2 (x y : Int) : 4*(x*y)≤(x+y)^2 := by
  have := sqnn (x-y)
  grind

private theorem am3 {x y z : Int} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    27*(x*y*z)≤(x+y+z)^3 := by
  have p := Int.mul_nonneg (sqnn (x-y)) hz
  have q := Int.mul_nonneg (sqnn (x+y-2*z)) (show 0≤4*(x+y)+z by omega)
  grind

private theorem glue {a b c X Y Z T : Int} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hx : 0≤X) (hy : 0≤Y) (hz : 0≤Z)
    (ax : 4*a≤X^2) (by' : 4*b≤Y^2) (cz : 4*c≤Z^2)
    (ts : 27*(X*Y*Z)≤T^3) : 46656*(a*b*c)≤T^6 := by
  have ab := monoMul (show 0≤4*a by omega) (show 0≤4*b by omega) ax by'
  have abc := monoMul (Int.mul_nonneg (show 0≤4*a by omega) (show 0≤4*b by omega))
    (show 0≤4*c by omega) ab cz
  have n := Int.mul_nonneg (Int.mul_nonneg hx hy) hz
  have sq := monoMul (show 0≤27*(X*Y*Z) by omega) (show 0≤27*(X*Y*Z) by omega) ts ts
  grind

private theorem am6 {x y z u v w : Int} (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) :
    46656*(x*y*z*u*v*w)≤(x+y+z+u+v+w)^6 := by
  have g := glue (Int.mul_nonneg hx hy) (Int.mul_nonneg hz hu) (Int.mul_nonneg hv hw)
    (show 0≤x+y by omega) (show 0≤z+u by omega) (show 0≤v+w by omega)
    (am2 x y) (am2 z u) (am2 v w) (am3 (show 0≤x+y by omega) (show 0≤z+u by omega)
      (show 0≤v+w by omega))
  simpa only [Int.add_assoc,Int.mul_assoc] using g

theorem weighted (k f : Six) (hk : k.nonneg) (hf : f.nonneg) :
    46656*(k.prod*f.prod)≤(k.dot f)^6 := by
  rcases hk with ⟨kx,ky,kz,ku,kv,kw⟩
  rcases hf with ⟨fx,fy,fz,fu,fv,fw⟩
  have g := am6 (Int.mul_nonneg kx fx) (Int.mul_nonneg ky fy) (Int.mul_nonneg kz fz)
    (Int.mul_nonneg ku fu) (Int.mul_nonneg kv fv) (Int.mul_nonneg kw fw)
  have eq : k.prod*f.prod = (k.x*f.x)*(k.y*f.y)*(k.z*f.z)*(k.u*f.u)*(k.v*f.v)*(k.w*f.w) := by
    unfold Six.prod
    ac_rfl
  rw [eq]
  exact g

structure Plane where
  k : Six
  intercept : Int
  slope : Int

private def rootGuess (x : Int) : Int :=
  let step (u : Int) := (u+x/u)/2
  let u := step (step (step (step (step (step 8000000)))))
  if u*u≤x then u else u-1

private def width (W : Int) := W/128+1

private def cell (C base W : Int) (p : Plane) (j : Nat) : Bool :=
  let lo := (j:Int)*width W
  let hi := ((j:Int)+1)*width W
  let L := rootGuess (base+lo)
  decide (0<L ∧ L*L≤base+lo ∧ W*W≤2*L^4 ∧
    3*(p.intercept+p.slope*hi)^6 < 46656*p.k.prod*C*L^10)

def certified (C base W : Int) (p : Plane) : Bool :=
  decide (p.k.nonneg ∧ 0≤p.slope ∧ 0≤p.intercept) && (List.range 128).all (cell C base W p)

private theorem covering {n : Nat} {s d : Int} (lo : 0≤s) (high : s<(n:Int)*d) :
    ∃ j : Nat, j<n ∧ (j:Int)*d≤s ∧ s<((j:Int)+1)*d := by
  induction n with
  | zero => simp at high; omega
  | succ n ih =>
    by_cases h : s<(n:Int)*d
    · obtain ⟨j,hj,hlo,hhi⟩ := ih h
      exact ⟨j,by omega,hlo,hhi⟩
    · exact ⟨n,by omega,by omega,by simpa only [Int.natCast_succ] using high⟩

def condition (C min : Int) (f : Six) : Prop :=
  ∀ L : Int, 0<L → L*L≤min → 2*L^4 < f.z*f.w ∨ C*L^10 ≤ 3*f.prod

theorem cost_bound (C base W : Int) (p : Plane) (f : Six) (N h : Int)
    (ok : certified C base W p = true) (hp : condition C N f) (hn : f.nonneg)
    (h₁ : 0≤h) (h₂ : h≤W) (low : base+h≤N) (rz : f.z≤W) (rw' : f.w≤W) :
    p.intercept+p.slope*h < p.k.dot f := by
  rcases Bool.and_eq_true_iff.mp ok with ⟨valid,cells⟩
  rcases of_decide_eq_true valid with ⟨ks,sl,intc⟩
  have widthbound : h < (128:Int)*width W := by unfold width; omega
  obtain ⟨j,hj,jlo,jhi⟩ := covering (n:=128) h₁ widthbound
  have one := List.all_eq_true.mp cells j (List.mem_range.mpr hj)
  rcases of_decide_eq_true one with ⟨lp,lsq,wide,num⟩
  let L := rootGuess (base+(j:Int)*width W)
  let H := ((j:Int)+1)*width W
  change L*L≤base+(j:Int)*width W at lsq
  change W*W≤2*L^4 at wide
  change 3*(p.intercept+p.slope*H)^6 < 46656*p.k.prod*C*L^10 at num
  rcases hp L lp (by omega) with bad|det
  · rcases hn with ⟨_,_,fz,_,_,fw⟩
    have := monoMul fz fw rz rw'
    omega
  · have am := weighted p.k f ks hn
    rcases ks with ⟨kx,ky,kz,ku,kv,kw⟩
    rcases hn with ⟨fx,fy,fz,fu,fv,fw⟩
    have kp : 0≤p.k.prod := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
      (Int.mul_nonneg (Int.mul_nonneg kx ky) kz) ku) kv) kw
    have cost0 : 0≤p.k.dot f := by
      have a := Int.mul_nonneg kx fx; have b := Int.mul_nonneg ky fy; have c := Int.mul_nonneg kz fz
      have d := Int.mul_nonneg ku fu; have e := Int.mul_nonneg kv fv; have u := Int.mul_nonneg kw fw
      unfold Six.dot; omega
    have scaled := Int.mul_nonneg kp (show 0≤3*f.prod-C*L^10 by omega)
    apply Classical.byContradiction
    intro hh
    have le := Int.mul_nonneg sl (show 0≤H-h by omega)
    have t : p.k.dot f ≤ p.intercept+p.slope*H := by grind
    have a := monoMul cost0 cost0 t t
    have sq := Int.mul_nonneg cost0 cost0
    have b := monoMul sq cost0 a t
    have c := Int.mul_nonneg sq cost0
    have d := monoMul c c b b
    grind

end PairwiseSquares.PartitionAMGM
