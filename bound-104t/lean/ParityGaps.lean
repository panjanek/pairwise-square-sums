import RectangleGaps

/-! Parity strengthens the rectangle inequalities for four even members.
    All six possible positions of the exceptional odd member are allowed. -/
namespace PairwiseSquares.ParityGaps

private theorem monoSq {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a*a ≤ b*b := by
  have := Int.mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ b+a by omega)
  grind

private theorem square_mod_four {n : Int} (hn : IsSquare n) : n%4 = 0 ∨ n%4 = 1 := by
  obtain ⟨r, _, er⟩ := hn
  rw [←er, Int.mul_emod]
  have : r%4 = 0 ∨ r%4 = 1 ∨ r%4 = 2 ∨ r%4 = 3 := by omega
  rcases this with h|h|h|h <;> simp [h]

/-- In a square-sum triple each two members include an even one. -/
theorem even_in_pair {a b c : Int} (ab : IsSquare (a+b)) (ac : IsSquare (a+c))
    (bc : IsSquare (b+c)) : a%2 = 0 ∨ b%2 = 0 := by
  have h₁ := square_mod_four ab
  have h₂ := square_mod_four ac
  have h₃ := square_mod_four bc
  omega

private theorem quarter {n : Int} (hn : IsSquare n) (he : n%2 = 0) :
    ∃ r : Int, 0 ≤ r ∧ 4*(r*r) = n := by
  obtain ⟨s,hs,es⟩ := hn
  have parity : (s*s)%2 = s%2 := by
    rw [Int.mul_emod]
    have : s%2 = 0 ∨ s%2 = 1 := by omega
    rcases this with h|h <;> simp [h]
  have e : s = 2*(s/2) := by omega
  refine ⟨s/2, by omega, ?_⟩
  calc
    _ = (2*(s/2))*(2*(s/2)) := by grind
    _ = n := by rw [←e, es]

/-- With four even endpoints the cross roots halve to another integer rectangle,
    doubling the general product bound for the same minimum cross-root. -/
theorem even_rectangle {a b c d H : Int} (ab : a < b) (cd : c < d)
    (ac : IsSquare (a+c)) (ad : IsSquare (a+d)) (bc : IsSquare (b+c))
    (bd : IsSquare (b+d)) (ea : a%2=0) (eb : b%2=0) (ec : c%2=0) (ed : d%2=0)
    (hH : 0 ≤ H) (low : (2*H)*(2*H) ≤ a+c) :
    16*(2*H)*(2*H)*(2*H) ≤ (b-a)*(d-c) := by
  obtain ⟨x,hx,ex⟩ := quarter ac (by omega)
  obtain ⟨u,hu,eu⟩ := quarter ad (by omega)
  obtain ⟨v,hv,ev⟩ := quarter bc (by omega)
  obtain ⟨y,hy,ey⟩ := quarter bd (by omega)
  have half := rectangle_gap_product (a:=x*x) (b:=v*v) (c:=0) (d:=u*u-x*x)
    (L:=H) (by omega) (by omega) ⟨x,hx,by grind⟩ ⟨u,hu,by grind⟩
    ⟨v,hv,by grind⟩ ⟨y,hy,by omega⟩ hH (by grind)
  have gap₁ : b-a = 4*(v*v-x*x) := by omega
  have gap₂ : d-c = 4*(u*u-x*x) := by omega
  rw [gap₁,gap₂]
  grind

private theorem sum_bound {u v t : Int} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (prod : t*t < 4*(u*v)) : t < u+v := by
  apply Classical.byContradiction
  intro hn
  have := monoSq (show 0 ≤ u+v by omega) (show u+v ≤ t by omega)
  have d : 0 ≤ (u-v)*(u-v) := by
    by_cases h : 0 ≤ u-v
    · exact Int.mul_nonneg h h
    · have hp := Int.mul_nonneg (show 0 ≤ v-u by omega) (show 0 ≤ v-u by omega)
      grind
  grind

private structure Gaps (v : Fin 6 → Int) (M : Int) : Prop where
  g13 : M ≤ (v 1-v 0)*(v 3-v 2)
  g14 : M ≤ (v 1-v 0)*(v 4-v 3)
  g15 : M ≤ (v 1-v 0)*(v 5-v 4)
  g24 : M ≤ (v 2-v 1)*(v 4-v 3)
  g25 : M ≤ (v 2-v 1)*(v 5-v 4)
  g35 : M ≤ (v 3-v 2)*(v 5-v 4)

private theorem rectangles (v : Fin 6 → Int) (h : PositiveSix v) {H : Int}
    (nonneg : 0 ≤ H) (low : (2*H)*(2*H) ≤ v 0+v 2) :
    Gaps v (8*(2*H)*(2*H)*(2*H)) := by
  obtain ⟨_,ord,pair⟩ := h
  have rect (i j k l : Fin 6) (ij : i<j) (jk : j<k) (kl : k<l)
      (hlow : v 0+v 2 ≤ v i+v k) :=
    rectangle_gap_product (ord i j ij) (ord k l kl) (pair i k (by omega))
      (pair i l (by omega)) (pair j k (by omega)) (pair j l (by omega))
      (L:=2*H) (by omega) (by omega)
  have h01 := ord 0 1 (by decide)
  have h12 := ord 1 2 (by decide)
  have h23 := ord 2 3 (by decide)
  have h34 := ord 3 4 (by decide)
  exact ⟨rect 0 1 2 3 (by decide) (by decide) (by decide) (by omega),
    rect 0 1 3 4 (by decide) (by decide) (by decide) (by omega),
    rect 0 1 4 5 (by decide) (by decide) (by decide) (by omega),
    rect 1 2 3 4 (by decide) (by decide) (by decide) (by omega),
    rect 1 2 4 5 (by decide) (by decide) (by decide) (by omega),
    rect 2 3 4 5 (by decide) (by decide) (by decide) (by omega)⟩

theorem pairParity (v : Fin 6 → Int) (h : PositiveSix v) {i j : Fin 6}
    (ne : i ≠ j) : v i%2=0 ∨ v j%2=0 := by
  have pair (x y : Fin 6) (hne : x≠y) : IsSquare (v x+v y) := by
    by_cases xy : x<y
    · exact h.2.2 x y xy
    · simpa only [Int.add_comm] using h.2.2 y x (by omega)
  have third : ∃ k : Fin 6, i≠k ∧ j≠k := by
    by_cases b₀ : i=0 ∨ j=0
    · by_cases b₁ : i=1 ∨ j=1
      · exact ⟨2,by omega,by omega⟩
      · exact ⟨1,by omega,by omega⟩
    · exact ⟨0,by omega,by omega⟩
  obtain ⟨k,ik,jk⟩ := third
  exact even_in_pair (pair i j ne) (pair i k ik) (pair j k jk)

private theorem improved (v : Fin 6 → Int) (h : PositiveSix v) {H : Int}
    (nonneg : 0 ≤ H) (low : (2*H)*(2*H) ≤ v 0+v 2) :
    let m := 8*(2*H)*(2*H)*(2*H)
    2*m ≤ (v 1-v 0)*(v 3-v 2) ∨ 2*m ≤ (v 3-v 2)*(v 5-v 4) ∨
    2*m ≤ (v 1-v 0)*(v 4-v 3) ∨ 2*m ≤ (v 1-v 0)*(v 5-v 4) := by
  have ord := h.2.1; have pair := h.2.2
  have rect (i j k l : Fin 6) (ij : i<j) (jk : j<k) (kl : k<l)
      (hlow : v 0+v 2 ≤ v i+v k) (hi : v i%2=0) (hj : v j%2=0)
      (hk : v k%2=0) (hl : v l%2=0) :=
    even_rectangle (ord i j ij) (ord k l kl) (pair i k (by omega))
      (pair i l (by omega)) (pair j k (by omega)) (pair j l (by omega)) hi hj hk hl
      nonneg (by omega)
  have h01 := ord 0 1 (by decide)
  have h12 := ord 1 2 (by decide)
  have h23 := ord 2 3 (by decide)
  have h34 := ord 3 4 (by decide)
  have other {k : Fin 6} (odd : v k%2≠0) (i : Fin 6) (ne : i≠k) :=
    (pairParity v h ne).resolve_right odd
  dsimp
  by_cases e₀ : v 0%2=0
  · by_cases e₁ : v 1%2=0
    · by_cases e₂ : v 2%2=0
      · by_cases e₃ : v 3%2=0
        · left
          have := rect 0 1 2 3 (by decide) (by decide) (by decide) (by omega) e₀ e₁ e₂ e₃
          grind
        · right; right; right
          have := rect 0 1 4 5 (by decide) (by decide) (by decide) (by omega) e₀ e₁
            (other e₃ 4 (by decide)) (other e₃ 5 (by decide))
          grind
      · right; right; left
        have := rect 0 1 3 4 (by decide) (by decide) (by decide) (by omega) e₀ e₁
          (other e₂ 3 (by decide)) (other e₂ 4 (by decide))
        grind
    · right; left
      have := rect 2 3 4 5 (by decide) (by decide) (by decide) (by omega)
        (other e₁ _ (by decide)) (other e₁ _ (by decide)) (other e₁ _ (by decide)) (other e₁ _ (by decide))
      grind
  · right; left
    have := rect 2 3 4 5 (by decide) (by decide) (by decide) (by omega)
      (other e₀ _ (by decide)) (other e₀ _ (by decide)) (other e₀ _ (by decide)) (other e₀ _ (by decide))
    grind

private theorem weighted {a b c d e M T : Int}
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) (he : 0≤e)
    (hd₁ : M≤a*d) (hd₂ : M≤b*d) (he₃ : M≤c*e)
    (en : 2*M≤a*c ∨ 2*M≤c*e ∨ 2*M≤a*d ∨ 2*M≤a*e)
    (hT : T*T<2*M) : 10*T < a+2*b+3*c+4*d+4*e := by
  have tpos : 0 ≤ T*T := by
    by_cases h : 0≤T
    · exact Int.mul_nonneg h h
    · have h' := Int.mul_nonneg (show 0≤ -T by omega) (show 0≤ -T by omega)
      grind
  have mpos : 0 ≤ M := by omega
  rcases en with h|h|h|h
  · have s := sum_bound (u:=a) (v:=c) (t:=2*T) (by omega) (by omega) (by grind)
    have q := sum_bound (u:=b) (v:=2*d) (t:=2*T) (by omega) (by omega) (by grind)
    have r := sum_bound (u:=c) (v:=2*e) (t:=2*T) (by omega) (by omega) (by grind)
    omega
  · have s := sum_bound (u:=a+2*b) (v:=4*d) (t:=4*T) (by omega) (by omega) (by grind)
    have q := sum_bound (u:=3*c) (v:=4*e) (t:=6*T) (by omega) (by omega) (by grind)
    omega
  · have s := sum_bound (u:=2*(a+2*b)) (v:=8*d) (t:=11*T) (by omega) (by omega) (by grind)
    have q := sum_bound (u:=6*c) (v:=8*e) (t:=9*T) (by omega) (by omega) (by grind)
    omega
  · have s := sum_bound (u:=a) (v:=e) (t:=2*T) (by omega) (by omega) (by grind)
    have q := sum_bound (u:=b) (v:=2*d) (t:=2*T) (by omega) (by omega) (by grind)
    have r := sum_bound (u:=3*c) (v:=3*e) (t:=4*T) (by omega) (by omega) (by grind)
    omega

private theorem bootstrap (v : Fin 6 → Int) (h : PositiveSix v) {H T : Int}
    (nonneg : 0≤H) (low : (2*H)*(2*H) ≤ v 0+v 2)
    (sq : T*T<2*(8*(2*H)*(2*H)*(2*H))) :
    4*T < (v 5-v 1)+(v 5-v 3) := by
  have g := rectangles v h nonneg low
  have d := g.g24; have e := g.g35
  have a := h.2.1 1 2 (by decide); have b := h.2.1 2 3 (by decide)
  have c := h.2.1 3 4 (by decide); have f := h.2.1 4 5 (by decide)
  have p := sum_bound (u:=v 2-v 1) (v:=2*(v 4-v 3)) (t:=2*T) (by omega) (by omega) (by grind)
  have q := sum_bound (u:=v 3-v 2) (v:=2*(v 5-v 4)) (t:=2*T) (by omega) (by omega) (by grind)
  omega

/-- Conditional only on the already audited sum frontier, for every positive sextuple. -/
theorem largest_gt_of_parity (v : Fin 6 → Int) (h : PositiveSix v)
    (frontier : 20_000_000_000_000 ≤ v 0+v 1+v 2+v 3) :
    5_056_139_368_142 < v 5 := by
  apply Classical.byContradiction
  intro hn
  have a := h.2.1 0 1 (by decide); have b := h.2.1 1 2 (by decide)
  have c := h.2.1 2 3 (by decide); have d := h.2.1 3 4 (by decide)
  have e := h.2.1 4 5 (by decide)
  have t₀ := bootstrap v h (H:=1572237) (T:=22303961333) (by decide) (by omega) (by decide)
  have t₁ := bootstrap v h (H:=1579314) (T:=22454723552) (by decide) (by omega) (by decide)
  have lower : (2*(1579362:Int))*(2*1579362) ≤ v 0+v 2 := by omega
  have g := rectangles v h (H:=1579362) (by decide) lower
  have extra := improved v h (H:=1579362) (by decide) lower
  have total := weighted (a:=v 1-v 0) (b:=v 2-v 1) (c:=v 3-v 2) (d:=v 4-v 3)
    (e:=v 5-v 4) (T:=22455747257) (by omega) (by omega) (by omega) (by omega) (by omega)
    g.g14 g.g24 g.g35 extra (by decide)
  omega

end PairwiseSquares.ParityGaps
