import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Sharp upper bound for the determinant of two mixed differences of the square-root kernel. -/
namespace PairwiseSquares.SharpKernel
noncomputable section
open Set

structure Window where
  l : ℝ
  r : ℝ
  le : l≤r

def Window.cut (I : Window) (f : ℝ → ℝ) := f I.r-f I.l
def Window.domain (I : Window) := Icc I.l I.r

private theorem Window.inc (I : Window) {f d : ℝ → ℝ}
    (hd : ∀ x∈I.domain, HasDerivAt f (d x) x)
    (pos : ∀ x∈I.domain, 0≤d x) : 0≤I.cut f := by
  have mono := monotoneOn_of_deriv_nonneg (D:=I.domain) (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x (interior_subset hx)).deriv ▸ pos x (interior_subset hx))
  exact sub_nonneg.mpr (mono (left_mem_Icc.mpr I.le) (right_mem_Icc.mpr I.le) I.le)

private theorem Window.dcut (I : Window) {x : ℝ} {F : ℝ → ℝ → ℝ} {D : ℝ → ℝ}
    (hd : ∀ u∈I.domain, HasDerivAt (fun t => F t u) (D u) x) :
    HasDerivAt (fun t => I.cut (F t)) (I.cut D) x :=
  (hd _ (right_mem_Icc.mpr I.le)).sub (hd _ (left_mem_Icc.mpr I.le))

abbrev Fn := ℝ → ℝ → ℝ → ℝ → ℝ
def fourCut (I J K M : Window) (F : Fn) :=
  I.cut fun x => J.cut fun y => K.cut fun z => M.cut (F x y z)

theorem four_nonneg (I J K M : Window) (F A B C D : Fn)
    (diff : ∀ x∈I.domain, ∀ y∈J.domain, ∀ z∈K.domain, ∀ w∈M.domain,
      HasDerivAt (fun t => F t y z w) (A x y z w) x ∧
      HasDerivAt (fun t => A x t z w) (B x y z w) y ∧
      HasDerivAt (fun t => B x y t w) (C x y z w) z ∧
      HasDerivAt (fun t => C x y z t) (D x y z w) w ∧ 0≤D x y z w) :
    0≤fourCut I J K M F := by
  apply I.inc (d:=fun x => J.cut fun y => K.cut fun z => M.cut (A x y z))
  · intro x hx; apply J.dcut; intro y hy; apply K.dcut; intro z hz; apply M.dcut; intro w hw
    exact (diff x hx y hy z hz w hw).1
  intro x hx
  apply J.inc (d:=fun y => K.cut fun z => M.cut (B x y z))
  · intro y hy; apply K.dcut; intro z hz; apply M.dcut; intro w hw
    exact (diff x hx y hy z hz w hw).2.1
  intro y hy
  apply K.inc (d:=fun z => M.cut (C x y z))
  · intro z hz; apply M.dcut; intro w hw
    exact (diff x hx y hy z hz w hw).2.2.1
  intro z hz
  exact M.inc (fun w hw => (diff x hx y hy z hz w hw).2.2.2.1)
    (fun w hw => (diff x hx y hy z hz w hw).2.2.2.2)

private def one (s : ℝ) := 1/(2*Real.sqrt s)
def two (s : ℝ) := -1/(4*(Real.sqrt s)^3)

private theorem done {s : ℝ} (pos : 0<s) : HasDerivAt one (two s) s := by
  have h := Real.hasDerivAt_sqrt pos.ne'
  have hs : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
  unfold one two
  convert (hasDerivAt_const s (1:ℝ)).fun_div (h.const_mul 2) (by change 2*Real.sqrt s≠0; positivity) using 1
  field_simp; ring

private def poly (a b : ℝ) := a*b*(b-a)/2
private def poly₁ (a b : ℝ) := b*(b-2*a)/2

private theorem dpoly (a b : ℝ) : HasDerivAt (fun t => poly t b) (poly₁ a b) a := by
  unfold poly poly₁
  convert (((hasDerivAt_id a).mul_const b).mul ((hasDerivAt_const a b).sub (hasDerivAt_id a))).div_const 2
    using 1
  · funext t; simp [id]
  · simp [id]; ring

private theorem dpoly₁ (a b : ℝ) : HasDerivAt (fun t => poly₁ a t) (b-a) b := by
  unfold poly₁
  convert ((hasDerivAt_id b).mul ((hasDerivAt_id b).sub_const (2*a))).div_const 2 using 1
  · funext t; simp [id]
  · simp [id]; ring

private theorem inverse_cube {l s t : ℝ} (hl : 0<l) (ls : l≤s) (st : s≤t) :
    1/s^3-1/t^3 ≤ 3*(t^2-s^2)/(2*l^5) := by
  have hs : 0<s := lt_of_lt_of_le hl ls
  have ht : 0<t := lt_of_lt_of_le hs st
  have step : s^2+s*t+t^2≤3*t^2 := by
    have a : s^2≤t^2 := by gcongr
    have b : s*t≤t*t := by gcongr
    nlinarith
  have lower : (2*l^5)*t^2 ≤ (s+t)*(s^3*t^3) := calc
    _ = (2*l)*(l^3*(l*t^2)) := by ring
    _ ≤ (s+t)*(s^3*(t*t^2)) := by gcongr <;> linarith
    _ = _ := by ring
  have w := mul_le_mul_of_nonneg_right step (show 0≤2*l^5 by positivity)
  have h : (s^2+s*t+t^2)*(2*l^5)≤3*((s+t)*(s^3*t^3)) := by linarith
  have rhs := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr st)
  calc
    _ = (t^3-s^3)/(s^3*t^3) := by field_simp
    _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [rhs])

theorem kernel_cap {x X y Y L : ℝ} (hl : 0<L) (hx : 0<x+y)
    (hxy : L^4≤(x+y)*(X+Y)) (ordX : x≤X)
    (ordY : y≤Y) :
    two (x+y)*two (X+Y)-two (x+Y)*two (X+y) ≤
      (3/(32*L^10))*(X-x)*(Y-y) := by
  have h₁ : 0<x+Y := by linarith
  have h₂ : 0<X+y := by linarith
  have h₃ : 0<X+Y := by linarith
  let s := Real.sqrt (x+y)*Real.sqrt (X+Y)
  let t := Real.sqrt (x+Y)*Real.sqrt (X+y)
  have es : s^2=(x+y)*(X+Y) := by dsimp [s]; rw [mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt h₃.le]
  have et : t^2=(x+Y)*(X+y) := by dsimp [t]; rw [mul_pow,Real.sq_sqrt h₁.le,Real.sq_sqrt h₂.le]
  have sl : L^2≤s := by
    have ps : 0≤s := by dsimp [s]; positivity
    apply (sq_le_sq₀ (sq_nonneg L) ps).mp
    rw [es,←pow_mul]; exact hxy
  have st : s≤t := by
    have ts : 0≤t := by dsimp [t]; positivity
    nlinarith only [et,es,mul_nonneg (sub_nonneg.mpr ordX) (sub_nonneg.mpr ordY),ts,
      (show 0≤s by linarith [sq_nonneg L])]
  have hk := inverse_cube (sq_pos_of_pos hl) sl st
  have mult (u v : ℝ) (hu : 0<u) (hv : 0<v) :
      two u*two v=(1/(Real.sqrt u*Real.sqrt v)^3)/16 := by
    unfold two; rw [mul_pow]; ring
  rw [mult _ _ hx h₃,mult _ _ h₁ h₂]
  change (1/s^3)/16-(1/t^3)/16≤_
  have diff : t^2-s^2=(X-x)*(Y-y) := by rw [es,et]; ring
  rw [diff,←pow_mul] at hk
  calc
    _ = (1/s^3-1/t^3)/16 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hk (by norm_num : (0:ℝ)≤16)
    _ = _ := by ring

private theorem inverse_cube_lower {s t m : ℝ} (hs : 0<s) (st : s≤t) (tm : t≤m) :
    3*(t^2-s^2)/(2*m^5) ≤ 1/s^3-1/t^3 := by
  have ht := hs.trans_le st
  have hm := ht.trans_le tm
  have step : 3*s^2≤s^2+s*t+t^2 := by
    have a : s^2≤t^2 := by gcongr
    have b : s*s≤s*t := by gcongr
    nlinarith
  have upper : (s+t)*(s^3*t^3)≤(2*m^5)*s^2 := calc
    _ = (s+t)*(s*t^3)*s^2 := by ring
    _ ≤ (2*m)*(m*m^3)*s^2 := by gcongr <;> linarith
    _ = _ := by ring
  have w := mul_le_mul_of_nonneg_right step (show 0≤2*m^5 by positivity)
  have h : 3*((s+t)*(s^3*t^3))≤(s^2+s*t+t^2)*(2*m^5) := by linarith
  have rhs := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr st)
  calc
    _ ≤ (t^3-s^3)/(s^3*t^3) := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [rhs])
    _ = _ := by field_simp

theorem kernel_floor_product {x X y Y M : ℝ} (hm : 0<M) (hx : 0<x+y) (maxxy : (x+Y)*(X+y)≤M^4)
    (ox : x≤X) (oy : y≤Y) :
    (3/(32*M^10))*(X-x)*(Y-y) ≤ two (x+y)*two (X+Y)-two (x+Y)*two (X+y) := by
  have h₁ : 0<x+Y := by linarith
  have h₂ : 0<X+y := by linarith
  have h₃ : 0<X+Y := by linarith
  let s := Real.sqrt (x+y)*Real.sqrt (X+Y)
  let t := Real.sqrt (x+Y)*Real.sqrt (X+y)
  have es : s^2=(x+y)*(X+Y) := by dsimp [s]; rw [mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt h₃.le]
  have et : t^2=(x+Y)*(X+y) := by dsimp [t]; rw [mul_pow,Real.sq_sqrt h₁.le,Real.sq_sqrt h₂.le]
  have tm : t≤M^2 := by
    apply (sq_le_sq₀ (show 0≤t by dsimp [t]; positivity) (sq_nonneg M)).mp
    rw [et,←pow_mul]; exact maxxy
  have ps : 0<s := by dsimp [s]; positivity
  have st : s≤t := by
    have ts : 0≤t := by dsimp [t]; positivity
    nlinarith only [et,es,mul_nonneg (sub_nonneg.mpr ox) (sub_nonneg.mpr oy),ts,ps]
  have hk := inverse_cube_lower ps st tm
  have mult (u v : ℝ) : two u*two v=(1/(Real.sqrt u*Real.sqrt v)^3)/16 := by
    unfold two; rw [mul_pow]; ring
  rw [mult,mult]
  change _≤(1/s^3)/16-(1/t^3)/16
  have diff : t^2-s^2=(X-x)*(Y-y) := by rw [es,et]; ring
  rw [diff,←pow_mul] at hk
  calc
    _ = (3*((X-x)*(Y-y))/(2*M^(2*5)))/16 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hk (by norm_num : (0:ℝ)≤16)
    _ = _ := by ring

private theorem kernel_floor {x X y Y M : ℝ} (hm : 0<M) (hx : 0<x+y) (maxxy : X+Y≤M^2)
    (ox : x≤X) (oy : y≤Y) :
    (3/(32*M^10))*(X-x)*(Y-y) ≤ two (x+y)*two (X+Y)-two (x+Y)*two (X+y) := by
  apply kernel_floor_product hm hx _ ox oy
  calc
    _ ≤ (M^2)*(M^2) := mul_le_mul (by linarith) (by linarith) (by linarith) (sq_nonneg M)
    _ = _ := by ring

def G (c : ℝ) (x X y Y : ℝ) :=
  c*poly x X*poly y Y-(Real.sqrt (x+y)*Real.sqrt (X+Y)-Real.sqrt (x+Y)*Real.sqrt (X+y))
def G₁ (c : ℝ) (x X y Y : ℝ) :=
  c*poly₁ x X*poly y Y-(one (x+y)*Real.sqrt (X+Y)-one (x+Y)*Real.sqrt (X+y))
def G₂ (c : ℝ) (x X y Y : ℝ) :=
  c*(X-x)*poly y Y-(one (x+y)*one (X+Y)-one (x+Y)*one (X+y))
def G₃ (c : ℝ) (x X y Y : ℝ) :=
  c*(X-x)*poly₁ y Y-(two (x+y)*one (X+Y)-one (x+Y)*two (X+y))
def G₄ (c : ℝ) (x X y Y : ℝ) :=
  c*(X-x)*(Y-y)-(two (x+y)*two (X+Y)-two (x+Y)*two (X+y))

private theorem dright {f : ℝ → ℝ} {d x s : ℝ} (h : HasDerivAt f d (x+s)) :
    HasDerivAt (fun z => f (z+s)) d x := by
  simpa only [Function.comp_def,id_eq,mul_one] using h.comp x ((hasDerivAt_id x).add_const s)

private theorem dleft {f : ℝ → ℝ} {d x s : ℝ} (h : HasDerivAt f d (s+x)) :
    HasDerivAt (fun z => f (s+z)) d x := by
  simpa only [Function.comp_def,id_eq,mul_one] using h.comp x ((hasDerivAt_id x).const_add s)

theorem derivatives {x X y Y : ℝ} (c : ℝ) (p : 0<x+y) (ox : x≤X) (oy : y≤Y) :
    HasDerivAt (fun t => G c t X y Y) (G₁ c x X y Y) x ∧
    HasDerivAt (fun t => G₁ c x t y Y) (G₂ c x X y Y) X ∧
    HasDerivAt (fun t => G₂ c x X t Y) (G₃ c x X y Y) y ∧
    HasDerivAt (fun t => G₃ c x X y t) (G₄ c x X y Y) Y := by
  have q : 0<x+Y := by linarith
  have r : 0<X+y := by linarith
  have s : 0<X+Y := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · exact (((dpoly x X).const_mul c).mul_const (poly y Y)).sub
      (((dright (Real.hasDerivAt_sqrt p.ne')).mul_const _).sub
       ((dright (Real.hasDerivAt_sqrt q.ne')).mul_const _))
  · exact (((dpoly₁ x X).const_mul c).mul_const (poly y Y)).sub
      (((dright (Real.hasDerivAt_sqrt s.ne')).const_mul _).sub
       ((dright (Real.hasDerivAt_sqrt r.ne')).const_mul _))
  · exact ((dpoly y Y).const_mul (c*(X-x))).sub
      (((dleft (done p)).mul_const _).sub ((dleft (done r)).const_mul _))
  · exact ((dpoly₁ y Y).const_mul (c*(X-x))).sub
      (((dleft (done s)).const_mul _).sub ((dleft (done q)).mul_const _))

def diff (x X y Y : ℝ) := (Real.sqrt (X+y)-Real.sqrt (x+y))-
  (Real.sqrt (X+Y)-Real.sqrt (x+Y))

theorem difference_formula {x X Z y Y W : ℝ}
    (a : x≤X) (b : X≤Z) (c : y≤Y) (d : Y≤W) (k : ℝ) :
    fourCut ⟨x,X,a⟩ ⟨X,Z,b⟩ ⟨y,Y,c⟩ ⟨Y,W,d⟩ (G k) =
    k/4*((X-x)*(Z-X)*(Z-x)*(Y-y)*(W-Y)*(W-y))-
      (diff x X y Y*diff X Z Y W-diff x X Y W*diff X Z y Y) := by
  unfold fourCut Window.cut G poly diff
  ring

/-- Every grid of real square roots satisfies the sharp upper bound. -/
theorem determinant_bound_product {x X Z y Y W L : ℝ} (hL : 0<L) (small : 0<x+y)
    (root : L^4≤(x+y)*(X+Y))
    (a : x≤X) (b : X≤Z) (c : y≤Y) (d : Y≤W) :
    128*L^10*(diff x X y Y*diff X Z Y W-diff x X Y W*diff X Z y Y) ≤
      3*(X-x)*(Z-X)*(Z-x)*(Y-y)*(W-Y)*(W-y) := by
  let I : Window := ⟨x,X,a⟩
  let J : Window := ⟨X,Z,b⟩
  let K : Window := ⟨y,Y,c⟩
  let M : Window := ⟨Y,W,d⟩
  let k := 3/(32*L^10)
  have h := four_nonneg I J K M (G k) (G₁ k) (G₂ k) (G₃ k) (G₄ k) (by
    intro u hu v hv s hs t ht
    change x≤u ∧ u≤X at hu; change X≤v ∧ v≤Z at hv
    change y≤s ∧ s≤Y at hs; change Y≤t ∧ t≤W at ht
    have p : 0<u+s := by linarith
    have q : L^4≤(u+s)*(v+t) := le_trans root (by gcongr <;> linarith)
    have ox : u≤v := by linarith
    have oy : s≤t := by linarith
    obtain ⟨d₁,d₂,d₃,d₄⟩ := derivatives k p ox oy
    exact ⟨d₁,d₂,d₃,d₄,sub_nonneg.mpr (kernel_cap hL p q ox oy)⟩)
  let det := diff x X y Y*diff X Z Y W-diff x X Y W*diff X Z y Y
  let V := (X-x)*(Z-X)*(Z-x)*(Y-y)*(W-Y)*(W-y)
  have ident : fourCut I J K M (G k) = (k/4)*V-det := difference_formula a b c d k
  rw [ident] at h
  have h' : det ≤ 3*V/(128*L^10) := by
    apply le_trans (sub_nonneg.mp h)
    dsimp [k]; exact le_of_eq (by ring)
  have out := (le_div_iff₀ (by positivity)).mp h'
  change 128*L^10*det ≤ _
  dsimp [V] at out
  linarith

theorem determinant_bound {x X Z y Y W L : ℝ} (hL : 0<L) (root : L^2≤x+y)
    (a : x≤X) (b : X≤Z) (c : y≤Y) (d : Y≤W) :
    128*L^10*(diff x X y Y*diff X Z Y W-diff x X Y W*diff X Z y Y) ≤
      3*(X-x)*(Z-X)*(Z-x)*(Y-y)*(W-Y)*(W-y) := by
  apply determinant_bound_product hL (lt_of_lt_of_le (sq_pos_of_pos hL) root) _ a b c d
  calc
    L^4 = L^2*L^2 := by ring
    _ ≤ _ := by gcongr <;> linarith [sq_nonneg L]

/-- Matching lower envelope using the largest cross root. -/
theorem determinant_lower {x X Z y Y W M : ℝ} (hM : 0<M) (sm : 0<x+y) (big : Z+W≤M^2)
    (a : x≤X) (b : X≤Z) (c : y≤Y) (d : Y≤W) :
    3*(X-x)*(Z-X)*(Z-x)*(Y-y)*(W-Y)*(W-y) ≤
      128*M^10*(diff x X y Y*diff X Z Y W-diff x X Y W*diff X Z y Y) := by
  let I : Window := ⟨x,X,a⟩
  let J : Window := ⟨X,Z,b⟩
  let K : Window := ⟨y,Y,c⟩
  let H : Window := ⟨Y,W,d⟩
  let k := 3/(32*M^10)
  let neg (g : Fn) : Fn := fun w x y z => -(g w x y z)
  have h := four_nonneg I J K H (neg (G k)) (neg (G₁ k)) (neg (G₂ k)) (neg (G₃ k)) (neg (G₄ k)) (by
    intro u hu v hv s hs t ht
    change x≤u ∧ u≤X at hu; change X≤v ∧ v≤Z at hv
    change y≤s ∧ s≤Y at hs; change Y≤t ∧ t≤W at ht
    have p : 0<u+s := by linarith
    have ox : u≤v := by linarith
    have oy : s≤t := by linarith
    obtain ⟨d₁,d₂,d₃,d₄⟩ := derivatives k p ox oy
    refine ⟨d₁.neg,d₂.neg,d₃.neg,d₄.neg,?_⟩
    dsimp [neg,G₄,k]
    exact neg_nonneg.mpr (sub_nonpos.mpr (kernel_floor hM p (by linarith) ox oy)))
  have negation : fourCut I J K H (neg (G k)) = -fourCut I J K H (G k) := by
    unfold fourCut Window.cut neg; ring
  rw [negation,difference_formula a b c d k] at h
  have h' : (3*((X-x)*(Z-X)*(Z-x)*(Y-y)*(W-Y)*(W-y)))/(128*M^10) ≤
      diff x X y Y*diff X Z Y W-diff x X Y W*diff X Z y Y := by
    apply le_trans _ (sub_nonpos.mp (neg_nonneg.mp h))
    dsimp [k]; exact le_of_eq (by ring)
  have out := (div_le_iff₀ (by positivity)).mp h'
  linarith

end

end PairwiseSquares.SharpKernel
