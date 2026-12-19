import ExactSix

/-! A determinant bound for a close triple of upper members. Integrating the
row dependence of the square-root kernel retains the variation across the
three lower members, which need not be close together. -/
namespace PairwiseSquares.ClusteredTop
open SharpKernel MinorParity
noncomputable section

private def z (d x : ℝ) := (Real.sqrt (x+d))⁻¹
private def rowP (d x X : ℝ) := (z d x)^3*z d X - z d x*(z d X)^3
private def row₁ (d x X : ℝ) :=
  -(3/2)*(z d x)^5*z d X + (1/2)*(z d x)^3*(z d X)^3
private def row₂ (d x X : ℝ) :=
  (3/4)*((z d x)^5*(z d X)^3-(z d x)^3*(z d X)^5)
private def colP (y Y : ℝ) := y*Y*(Y-y)
private def col₁ (y Y : ℝ) := Y*(Y-2*y)

private theorem dz {d x : ℝ} (pos : 0<x+d) :
    HasDerivAt (z d) (-(z d x)^3/2) x := by
  have ds := (Real.hasDerivAt_sqrt pos.ne').comp x ((hasDerivAt_id x).add_const d)
  have nz : Real.sqrt (x+d) ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
  unfold z
  convert ds.inv nz using 1
  · rfl
  · simp; field_simp

private theorem row_derivatives {d x X : ℝ} (p : 0<x+d) (q : 0<X+d) :
    HasDerivAt (fun t => rowP d t X) (row₁ d x X) x ∧
    HasDerivAt (fun t => row₁ d x t) (row₂ d x X) X := by
  have a := dz p
  have b := dz q
  constructor
  · unfold rowP row₁
    convert (((a.pow 3).mul_const (z d X)).sub (a.mul_const ((z d X)^3))) using 1; ring
  · unfold row₁ row₂
    convert (b.const_mul (-(3/2)*(z d x)^5)).add
      ((b.pow 3).const_mul ((1/2)*(z d x)^3)) using 1; ring

private theorem col_derivatives (y Y : ℝ) :
    HasDerivAt (fun t => colP t Y) (col₁ y Y) y ∧
    HasDerivAt (fun t => col₁ y t) (2*(Y-y)) Y := by
  constructor
  · unfold colP col₁
    convert (((hasDerivAt_id y).mul_const Y).mul
      ((hasDerivAt_const y Y).sub (hasDerivAt_id y))) using 1
    · rfl
    · simp; ring
  · unfold col₁
    convert (hasDerivAt_id Y).mul ((hasDerivAt_id Y).sub_const (2*y)) using 1
    · rfl
    · simp; ring

private theorem kernel_majorant {d x X y Y : ℝ} (p : 0<x+d) (dy : d≤y) (ox : x≤X) (oy : y≤Y) :
    two (x+y)*two (X+Y)-two (x+Y)*two (X+y) ≤ row₂ d x X*(2*(Y-y))/16 := by
  have q : 0<X+d := by linarith
  let r := Real.sqrt (x+d)
  let t := Real.sqrt (X+d)
  have rp : 0<r := Real.sqrt_pos.mpr p
  have tp : 0<t := Real.sqrt_pos.mpr q
  have rr : r^2=x+d := Real.sq_sqrt p.le
  have tt : t^2=X+d := Real.sq_sqrt q.le
  let L := Real.sqrt (r*t)
  have lp : 0<L := Real.sqrt_pos.mpr (mul_pos rp tp)
  have ll : L^2=r*t := Real.sq_sqrt (mul_pos rp tp).le
  have root : L^4≤(x+y)*(X+Y) := calc
    L^4 = (r*t)^2 := by rw [←ll]; ring
    _ = (x+d)*(X+d) := by rw [mul_pow,rr,tt]
    _ ≤ _ := by gcongr <;> linarith
  have h := kernel_cap lp (by linarith : 0<x+y) root ox oy
  apply h.trans_eq
  have power : L^10=(r*t)^5 := by rw [←ll]; ring
  rw [power]
  change 3/(32*(r*t)^5)*(X-x)*(Y-y) =
    (3/4)*(r⁻¹^5*t⁻¹^3-r⁻¹^3*t⁻¹^5)*(2*(Y-y))/16
  have dif : X-x=t^2-r^2 := by linarith
  rw [dif]; field_simp; ring

/-- Exact upper envelope in the lower-row reciprocal square roots. -/
theorem reciprocal_minor {a b c d e f : ℝ} (p : 0<a+d)
    (ab : a≤b) (bc : b≤c) (de : d≤e) (ef : e≤f) :
    16*(diff a b d e*diff b c e f-diff a b e f*diff b c d e) ≤
      (z d a-z d b)*(z d b-z d c)*(z d a-z d c)*(z d a+z d b+z d c)*
      (e-d)*(f-e)*(f-d) := by
  let I : Window := ⟨a,b,ab⟩
  let J : Window := ⟨b,c,bc⟩
  let K : Window := ⟨d,e,de⟩
  let H : Window := ⟨e,f,ef⟩
  let F : Fn := fun x X y Y => rowP d x X*colP y Y/16 + G 0 x X y Y
  let A : Fn := fun x X y Y => row₁ d x X*colP y Y/16 + G₁ 0 x X y Y
  let B : Fn := fun x X y Y => row₂ d x X*colP y Y/16 + G₂ 0 x X y Y
  let C : Fn := fun x X y Y => row₂ d x X*col₁ y Y/16 + G₃ 0 x X y Y
  let D : Fn := fun x X y Y => row₂ d x X*(2*(Y-y))/16 + G₄ 0 x X y Y
  have bound := four_nonneg I J K H F A B C D (by
    intro x hx X hX y hy Y hY
    change a≤x ∧ x≤b at hx
    change b≤X ∧ X≤c at hX
    change d≤y ∧ y≤e at hy
    change e≤Y ∧ Y≤f at hY
    have ⟨r₁,r₂⟩ := row_derivatives (show 0<x+d by linarith) (show 0<X+d by linarith)
    have ⟨c₁,c₂⟩ := col_derivatives y Y
    have ⟨h₁,h₂,h₃,h₄⟩ := derivatives 0 (show 0<x+y by linarith)
      (show x≤X by linarith) (show y≤Y by linarith)
    refine ⟨((r₁.mul_const _).div_const 16).add h₁, ((r₂.mul_const _).div_const 16).add h₂,
      ((c₁.const_mul _).div_const 16).add h₃, ((c₂.const_mul _).div_const 16).add h₄,?_⟩
    have k := kernel_majorant (show 0<x+d by linarith) hy.1
      (show x≤X by linarith) (show y≤Y by linarith)
    dsimp only [D,G₄]; linarith only [k])
  have id : fourCut I J K H F =
      (z d a-z d b)*(z d b-z d c)*(z d a-z d c)*(z d a+z d b+z d c)*
      (e-d)*(f-e)*(f-d)/16 + fourCut I J K H (G 0) := by
    dsimp only [fourCut,Window.cut,F,I,J,K,H,colP,rowP]; ring
  rw [id,difference_formula ab bc de ef 0] at bound
  linarith only [bound]

private def volume (x y w : ℝ) := (x-y)*(y-w)*(x-w)*(x+y+w)

private theorem grid_product (v : Fin 6 → ℤ) (h : PositiveSix v) {m : ℤ}
    (dvd : m ∣ (RootGrid.ofPositive v h).det) :
    16*(m:ℝ) ≤ volume (z (v 3) (v 0)) (z (v 3) (v 1)) (z (v 3) (v 2)) *
      ((v 4:ℝ)-v 3)*((v 5:ℝ)-v 4)*((v 5:ℝ)-v 3) := by
  let g := RootGrid.ofPositive v h
  have ordered (i j : Fin 3) (ij : i<j) :
      v (row i)<v (row j) ∧ v (col i)<v (col j) :=
    ⟨h.2.1 _ _ (by change i.val<j.val; omega),h.2.1 _ _ (by change i.val+3<j.val+3; omega)⟩
  have gp := SixMinor.grid_det_positive v g ordered (L:=1) (by decide)
      (by have := h.1 0; have := h.1 3; omega)
  have minimum : (m:ℝ)≤g.det := by exact_mod_cast Int.le_of_dvd gp dvd
  have cross (i j : Fin 3) : Real.sqrt ((v (row i):ℝ)+v (col j))=(g.r i j:ℝ) := by
    have eq : (g.r i j:ℝ)^2=(v (row i):ℝ)+v (col j) := by
      rw [sq]; exact_mod_cast g.square i j
    rw [←eq,Real.sqrt_sq (by exact_mod_cast g.nonneg i j)]
  have mixed (i k j l : Fin 3) :
      diff (v (row i)) (v (row k)) (v (col j)) (v (col l))=(g.mixed i k j l:ℝ) := by
    simp only [diff,cross,RootGrid.mixed,Int.cast_sub]
  have det : diff (v 0) (v 1) (v 3) (v 4)*diff (v 1) (v 2) (v 4) (v 5)-
      diff (v 0) (v 1) (v 4) (v 5)*diff (v 1) (v 2) (v 3) (v 4)=(g.det:ℝ) := by
    have h₁ := mixed 0 1 0 1; have h₂ := mixed 1 2 1 2
    have h₃ := mixed 0 1 1 2; have h₄ := mixed 1 2 0 1
    dsimp [row,col] at h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄,RootGrid.det]; push_cast; ring
  have mono {i j : Fin 6} (lt : i<j) : (v i:ℝ)≤v j := by exact_mod_cast (h.2.1 _ _ lt).le
  have envelope := reciprocal_minor (show 0<(v 0:ℝ)+v 3 from add_pos (by exact_mod_cast h.1 0) (by exact_mod_cast h.1 3))
    (mono (i:=0) (j:=1) (by decide)) (mono (i:=1) (j:=2) (by decide))
    (mono (i:=3) (j:=4) (by decide)) (mono (i:=4) (j:=5) (by decide))
  rw [det] at envelope
  dsimp only [volume]
  linarith only [envelope,minimum]

private theorem grid_bound (v : Fin 6 → ℤ) (h : PositiveSix v) :
    512 ≤ volume (z (v 3) (v 0)) (z (v 3) (v 1)) (z (v 3) (v 2)) *
      ((v 5:ℝ)-v 3)^3 := by
  have mono {i j : Fin 6} (lt : i<j) : (v i:ℝ)≤v j := by exact_mod_cast (h.2.1 _ _ lt).le
  let V := volume (z (v 3) (v 0)) (z (v 3) (v 1)) (z (v 3) (v 2))
  let l := (v 4:ℝ)-v 3
  let r := (v 5:ℝ)-v 4
  have t : (v 5:ℝ)-v 3=l+r := by dsimp [l,r]; ring
  have span : 0≤l+r := by rw [←t]; exact sub_nonneg.mpr (mono (by decide))
  have raw : 128≤V*l*r*(l+r) := by
    rw [←t]; dsimp only [V,l,r]
    have g8 := grid_product v h ((RootGrid.ofPositive v h).det_dvd_eight h)
    norm_num only [Int.cast_ofNat] at g8
    linarith only [g8]
  have vp : 0≤V := by
    by_contra! neg
    have := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg neg.le
        (sub_nonneg.mpr (mono (i:=3) (j:=4) (by decide))))
        (sub_nonneg.mpr (mono (i:=4) (j:=5) (by decide)))) span
    linarith
  have room := mul_nonneg (mul_nonneg vp (sq_nonneg (l-r))) span
  change 512≤V*((v 5:ℝ)-v 3)^3
  rw [t]; nlinarith only [raw,room]

private theorem amgm4 {a b c d : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    256*(a*b*c*d)≤(a+b+c+d)^4 := by
  have x : 4*a*b≤(a+b)^2 := by nlinarith only [sq_nonneg (a-b)]
  have y : 4*c*d≤(c+d)^2 := by nlinarith only [sq_nonneg (c-d)]
  have t := mul_le_mul x y (by positivity) (sq_nonneg _)
  have z : 4*(a+b)*(c+d)≤(a+b+c+d)^2 := by nlinarith only [sq_nonneg ((a+b)-(c+d))]
  have u := pow_le_pow_left₀ (by positivity) z 2
  nlinarith only [t,u]

private theorem volume_bound {x y w k K : ℝ} (hw : 0≤w) (wy : w≤y) (yx : y≤x)
    (ratio : k*x≤w) (Kp : 0≤K)
    (weights : (277850-247850*k)^4*K ≤ 512*(256*180281*170281*87569*10000)) :
    K*volume x y w≤512*x^4 := by
  let a := 180281*(x-y)
  let b := 170281*(y-w)
  let c := 87569*(x-w)
  let d := 10000*(x+y+w)
  have x0 : 0≤x := le_trans hw (le_trans wy yx)
  have ha : 0≤a := by dsimp [a]; linarith
  have hb : 0≤b := by dsimp [b]; linarith
  have hc : 0≤c := by dsimp [c]; linarith
  have hd : 0≤d := by dsimp [d]; linarith
  have cert := amgm4 ha hb hc hd
  have lim : a+b+c+d≤(277850-247850*k)*x := by dsimp [a,b,c,d]; linarith only [ratio]
  have fourth := pow_le_pow_left₀ (by positivity : 0≤a+b+c+d) lim 4
  have t := mul_le_mul_of_nonneg_right (cert.trans fourth) Kp
  have q := mul_le_mul_of_nonneg_right weights (pow_nonneg x0 4)
  dsimp only [a,b,c,d] at t
  unfold volume
  nlinarith only [t,q]

private theorem gap_product_at (v : Fin 6 → ℤ) (h : PositiveSix v) {m K : ℤ} {k : ℝ}
    (dvd : m ∣ (RootGrid.ofPositive v h).det) (kp : 0≤k) (Kp : 0≤K)
    (cross : k^2*((v 2:ℝ)+v 3)≤(v 0:ℝ)+v 3)
    (weights : (277850-247850*k)^4*(K:ℝ) ≤ 512*(256*180281*170281*87569*10000)) :
    m*K*(v 3)^2 ≤ 32*(v 4-v 3)*(v 5-v 4)*(v 5-v 3) := by
  let d : ℝ := v 3
  let x := z d (v 0); let y := z d (v 1); let w := z d (v 2)
  have dp : 0<d := by dsimp [d]; exact_mod_cast h.1 3
  have vp (i : Fin 6) : 0<(v i:ℝ) := by exact_mod_cast h.1 i
  have mono {i j : Fin 6} (ij : i<j) : (v i:ℝ)≤v j := by exact_mod_cast (h.2.1 _ _ ij).le
  have pos (i : Fin 6) : 0<z d (v i) := inv_pos.mpr (Real.sqrt_pos.mpr (add_pos (vp i) dp))
  have rev {i j : Fin 6} (ij : i<j) : z d (v j)≤z d (v i) :=
    inv_anti₀ (Real.sqrt_pos.mpr (add_pos (vp i) dp)) (Real.sqrt_le_sqrt (by linarith [mono ij]))
  have eq (i : Fin 6) : (z d (v i))^2*((v i:ℝ)+d)=1 := by
    dsimp [z]
    rw [inv_pow,Real.sq_sqrt (add_pos (vp i) dp).le]
    exact inv_mul_cancel₀ (add_pos (vp i) dp).ne'
  have x0 : 0<x := pos 0
  have w0 : 0<w := pos 2
  have scaled := mul_le_mul_of_nonneg_left cross (sq_nonneg w)
  have ratio : k*x≤w := by
    apply (sq_le_sq₀ (mul_nonneg kp x0.le) w0.le).mp
    apply le_of_mul_le_mul_right (a:=(v 0:ℝ)+d) _ (add_pos (vp 0) dp)
    have q := congrArg (fun t : ℝ => k^2*t) (eq 2)
    have a := congrArg (fun t : ℝ => k^2*t) (eq 0)
    dsimp only [x,w,d] at *
    nlinarith only [q,a,scaled]
  have K0 : (0:ℝ)≤K := by exact_mod_cast Kp
  have V := volume_bound w0.le (rev (i:=1) (j:=2) (by decide)) (rev (i:=0) (j:=1) (by decide)) ratio K0 weights
  let G := ((v 4:ℝ)-d)*((v 5:ℝ)-v 4)*((v 5:ℝ)-d)
  have gp : 0≤G := mul_nonneg (mul_nonneg (sub_nonneg.mpr (mono (by decide)))
    (sub_nonneg.mpr (mono (by decide)))) (sub_nonneg.mpr (mono (by decide)))
  have raw : 16*(m:ℝ)≤volume x y w*G := by
    simpa only [G,mul_assoc] using grid_product v h dvd
  have times := mul_le_mul_of_nonneg_right V gp
  have left : (m:ℝ)*K ≤ 32*x^4*G := by
    nlinarith only [times,mul_le_mul_of_nonneg_right raw K0]
  have den : x^2*d≤1 := calc
    x^2*d ≤ x^2*((v 0:ℝ)+d) := by gcongr; linarith [vp 0]
    _ = 1 := eq 0
  have den2 := pow_le_pow_left₀ (mul_nonneg (sq_nonneg x) dp.le) den 2
  have stiff := mul_le_mul_of_nonneg_right left (sq_nonneg d)
  have lim := mul_le_mul_of_nonneg_right den2 gp
  have result : (m:ℝ)*K*d^2≤32*G := by nlinarith only [stiff,lim]
  dsimp only [G,d] at result
  simp only [mul_assoc] at result ⊢
  exact_mod_cast result

private theorem four_times_product {l r : ℤ} (h : 0≤l+r) :
    4*l*r*(l+r) ≤ (l+r)^3 := by
  nlinarith only [mul_nonneg (sq_nonneg (l-r)) h]

private theorem universal_product (v : Fin 6 → ℤ) (h : PositiveSix v) {m : ℤ}
    (dvd : m ∣ (RootGrid.ofPositive v h).det) :
    m*31805*(v 3)^2 ≤ 32*(v 4-v 3)*(v 5-v 4)*(v 5-v 3) := by
  apply gap_product_at v h (k:=70710678/100000000) dvd (by norm_num) (by decide)
  · have c : (v 2:ℝ)≤v 3 := by exact_mod_cast (h.2.1 2 3 (by decide)).le
    have d : 0<(v 3:ℝ) := by exact_mod_cast h.1 3
    have a : 0<(v 0:ℝ) := by exact_mod_cast h.1 0
    linarith only [a,c,d]
  · norm_num

/-- The two successive upper gaps must have a sufficiently large product. -/
theorem gap_product (v : Fin 6 → ℤ) (h : PositiveSix v) :
    31805*(v 3)^2 ≤ 4*(v 4-v 3)*(v 5-v 4)*(v 5-v 3) := by
  linarith only [universal_product v h ((RootGrid.ofPositive v h).det_dvd_eight h)]

/-- Every positive sextuple has a top-three span whose cube is at least
31,805 times the square of its fourth-smallest member. -/
theorem cubic_gap (v : Fin 6 → ℤ) (h : PositiveSix v) :
    31805*(v 3)^2 ≤ (v 5-v 3)^3 := by
  have ord := h.2.1 3 5 (by decide)
  have c := four_times_product (l:=v 4-v 3) (r:=v 5-v 4) (by omega)
  nlinarith only [gap_product v h,c]

/-- In a thin band the determinant can take only a few positive multiples of eight. -/
theorem det_gap (v : Fin 6 → ℤ) (h : PositiveSix v) :
    (RootGrid.ofPositive v h).det*31805*(v 3)^2 ≤ 8*(v 5-v 3)^3 := by
  have ord := h.2.1 3 5 (by decide)
  have prod := four_times_product (l:=v 4-v 3) (r:=v 5-v 4) (by omega)
  nlinarith only [universal_product v h (dvd_refl (RootGrid.ofPositive v h).det),prod]

/-- With six even members all four mixed differences are multiples of four. -/
theorem even_cubic_gap (v : Fin 6 → ℤ) (h : PositiveSix v) (even : ∀ i, v i%2=0) :
    63610*(v 3)^2 ≤ (v 5-v 3)^3 := by
  let g := RootGrid.ofPositive v h
  have m (i k j l : Fin 3) := g.mixed_four i k j l (even _) (even _) (even _) (even _)
  obtain ⟨a,ha⟩ := m 0 1 0 1
  obtain ⟨b,hb⟩ := m 1 2 1 2
  obtain ⟨c,hc⟩ := m 0 1 1 2
  obtain ⟨d,hd⟩ := m 1 2 0 1
  have dvd : 16 ∣ g.det := ⟨a*b-c*d, by rw [RootGrid.det,ha,hb,hc,hd]; ring⟩
  have ord := h.2.1 3 5 (by decide)
  have prod := four_times_product (l:=v 4-v 3) (r:=v 5-v 4) (by omega)
  nlinarith only [universal_product v h dvd,prod]

/-- Candidate-specific integer test using three roots already determined by
the four smallest members. -/
theorem root_cap_test (v : Fin 6 → ℤ) (h : PositiveSix v) {r s t B : ℤ}
    (rp : 0<r) (sp : 0<s) (tp : 0<t)
    (ar : r^2=v 0+v 3) (bs : s^2=v 1+v 3) (ct : t^2=v 2+v 3) (cap : v 5≤B) :
    512*(r*s*t)^3 ≤ (s-r)*(t-s)*(t-r)*(r*s+r*t+s*t)*(B-v 3)^3 := by
  have root {u i : ℤ} (up : 0<u) (eq : u^2=i+v 3) : z (v 3) i=(u:ℝ)⁻¹ := by
    have e : (u:ℝ)^2=(i:ℝ)+v 3 := by exact_mod_cast eq
    rw [z,←e,Real.sqrt_sq (by exact_mod_cast up.le)]
  have raw := grid_bound v h
  rw [root rp ar,root sp bs,root tp ct] at raw
  have r0 : 0<(r:ℝ) := by exact_mod_cast rp
  have s0 : 0<(s:ℝ) := by exact_mod_cast sp
  have t0 : 0<(t:ℝ) := by exact_mod_cast tp
  have identity : volume (r:ℝ)⁻¹ (s:ℝ)⁻¹ (t:ℝ)⁻¹ =
      ((s:ℝ)-r)*(t-s)*(t-r)*(r*s+r*t+s*t)/((r:ℝ)*s*t)^3 := by
    unfold volume
    field_simp
    ring
  rw [identity,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at raw
  have rs : r≤s := (sq_le_sq₀ rp.le sp.le).mp (by linarith only [ar,bs,h.2.1 0 1 (by decide)])
  have st : s≤t := (sq_le_sq₀ sp.le tp.le).mp (by linarith only [bs,ct,h.2.1 1 2 (by decide)])
  have old : 512*(r*s*t)^3 ≤ (s-r)*(t-s)*(t-r)*(r*s+r*t+s*t)*(v 5-v 3)^3 := by
    exact_mod_cast raw
  have dif₁ := sub_nonneg.mpr rs
  have dif₂ := sub_nonneg.mpr st
  have dif₃ := sub_nonneg.mpr (rs.trans st)
  exact old.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (sub_nonneg.mpr (h.2.1 3 5 (by decide)).le) (sub_le_sub_right cap _) 3) (by positivity))

/-- The first completed 12-trillion band supplies the fourth-member
premise. The remaining argument is independent of the search software. -/
theorem largest_gt_of_band (v : Fin 6 → ℤ) (h : PositiveSix v)
    (band : v 5≤12000000000000 → 10249999999999≤v 3) :
    10265022000000<v 5 := by
  by_contra! cap
  have d0 := band (by omega)
  let l := v 4-v 3
  let r := v 5-v 4
  let T : ℤ := 15022000001
  have lp : 0≤l := by dsimp [l]; have := h.2.1 3 4 (by decide); omega
  have rp : 0≤r := by dsimp [r]; have := h.2.1 4 5 (by decide); omega
  have room : l+r≤T := by dsimp [l,r,T]; omega
  have dp := pow_le_pow_left₀ (by decide : (0:ℤ)≤10249999999999) d0 2
  have prod : 31805*(v 3)^2 ≤ 4*l*r*(l+r) := by
    have := gap_product v h; dsimp only [l,r]; linarith only [this]
  have rbound : r≤8410000000 := by
    by_contra! bad
    have hi : l*r≤(T-r)*r := mul_le_mul_of_nonneg_right (by omega) rp
    have z := mul_nonneg (show 0≤r-8410000000 by omega)
      (show 0≤r+8410000000-T by dsimp [T]; omega)
    have lr : l*r≤(T-8410000000)*8410000000 := by nlinarith only [hi,z]
    have top := mul_le_mul lr room (add_nonneg lp rp) (by dsimp [T]; decide)
    dsimp only [T] at top
    nlinarith only [top,prod,dp]
  have cd := h.2.1 2 3 (by decide)
  have de := h.2.1 3 4 (by decide)
  have ef := h.2.1 4 5 (by decide)
  have gap : 87720000000≤v 3-v 2 := by
    by_contra! close
    have rect := rectangle_gap_product cd ef (h.2.2 2 4 (by decide)) (h.2.2 2 5 (by decide))
      (h.2.2 3 4 (by decide)) (h.2.2 3 5 (by decide)) (L:=4517995) (by decide) (by omega)
    have top := mul_le_mul close.le rbound rp (by decide : (0:ℤ)≤87720000000)
    dsimp only [r] at top
    omega
  have gp := gap_product_at v h (K:=32275) (k:=70862228/100000000)
    ((RootGrid.ofPositive v h).det_dvd_eight h) (by norm_num) (by decide) (by
      have cg : (87720000000:ℝ)≤(v 3:ℝ)-v 2 := by exact_mod_cast gap
      have dlim : (v 3:ℝ)≤10265022000000 := by exact_mod_cast (show v 3≤10265022000000 by omega)
      have a : 0<(v 0:ℝ) := by exact_mod_cast h.1 0
      linarith only [cg,dlim,a]) (by norm_num)
  have cube := four_times_product (l:=l) (r:=r) (add_nonneg lp rp)
  have limit := pow_le_pow_left₀ (add_nonneg lp rp) room 3
  dsimp only [l,r,T] at cube limit
  nlinarith only [gp,cube,limit,dp]

end
end PairwiseSquares.ClusteredTop
