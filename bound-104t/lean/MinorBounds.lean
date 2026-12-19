import RectangleGaps

/-! Numerical consequences of a three-by-three square-root minor.
    The finite certificate subdivides a two-dimensional space of gap bounds.
    Its implication is proved for all ordered positive tuples. -/
namespace PairwiseSquares.MinorBounds

def MinorCondition (v : Fin 6 → Int) (C : Int) : Prop :=
  ∀ L : Int, 0<L → L*L ≤ v 0+v 3 →
    2*L^4 < (v 2-v 0)*(v 5-v 3) ∨
    C*L^10 ≤ 3*(v 1-v 0)*(v 2-v 1)*(v 2-v 0)*(v 4-v 3)*(v 5-v 4)*(v 5-v 3)

private structure Box where
  b₀ : Int
  b₁ : Int
  z₀ : Int
  z₁ : Int

private def Box.contains (q : Box) (b z : Int) : Prop :=
  q.b₀≤b ∧ b≤q.b₁ ∧ q.z₀≤z ∧ z≤q.z₁

private def Box.children (q : Box) : List Box :=
  let bm := (q.b₀+q.b₁)/2
  let zm := (q.z₀+q.z₁)/2
  [⟨q.b₀,bm,q.z₀,zm⟩,⟨q.b₀,bm,zm+1,q.z₁⟩,
   ⟨bm+1,q.b₁,q.z₀,zm⟩,⟨bm+1,q.b₁,zm+1,q.z₁⟩]

private theorem subdivides {q : Box} {b z : Int} (h : q.contains b z) :
    ∃ r ∈ q.children, r.contains b z := by
  rcases h with ⟨bl,bh,zl,zh⟩
  let bm := (q.b₀+q.b₁)/2
  let zm := (q.z₀+q.z₁)/2
  by_cases hb : b≤bm
  · by_cases hz : z≤zm
    · exact ⟨⟨q.b₀,bm,q.z₀,zm⟩,by simp [Box.children,bm,zm],bl,hb,zl,hz⟩
    · exact ⟨⟨q.b₀,bm,zm+1,q.z₁⟩,by simp [Box.children,bm,zm],bl,hb,show zm+1≤z by omega,zh⟩
  · by_cases hz : z≤zm
    · exact ⟨⟨bm+1,q.b₁,q.z₀,zm⟩,by simp [Box.children,bm,zm],show bm+1≤b by omega,bh,zl,hz⟩
    · exact ⟨⟨bm+1,q.b₁,zm+1,q.z₁⟩,by simp [Box.children,bm,zm],show bm+1≤b by omega,bh,show zm+1≤z by omega,zh⟩

private def rootGuess (x : Int) : Int :=
  let step (u : Int) := (u+x/u)/2
  let u := step (step (step (step (step (step 8000000)))))
  if u*u≤x then u else u-1

private def rootLower (base : Int) (q : Box) : Int := rootGuess (base+q.b₀+2*q.z₀)

private def reject (C base W : Int) (q : Box) : Bool :=
  let A := W-2*q.b₀-4*q.z₀
  let AB := W-q.b₀-4*q.z₀
  let L := rootLower base q
  decide (A≤0) || decide (0<L ∧ L*L≤base+q.b₀+2*q.z₀ ∧
    AB*q.z₁≤2*L^4 ∧ 3*A*q.b₁*AB*q.z₁^3 < 4*C*L^10)

private def certifyBy (accept : Box → Bool) : Nat → Box → Bool
  | 0,q => accept q
  | n+1,q => accept q || q.children.all (certifyBy accept n)

private abbrev certify (C base W : Int) := certifyBy (reject C base W)

private theorem leaf {accept : Box → Bool} {n : Nat} {q : Box} {b z : Int}
    (ok : certifyBy accept n q = true) (cover : q.contains b z) :
    ∃ r : Box, r.contains b z ∧ accept r = true := by
  induction n generalizing q with
  | zero => exact ⟨q,cover,ok⟩
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp ok with yes|deeper
    · exact ⟨q,cover,yes⟩
    · obtain ⟨r, mem, hr⟩ := subdivides cover
      exact ih (List.all_eq_true.mp deeper r mem) hr

private theorem mulBounds {a b c d : Int} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a*c ≤ b*d := by
  have := Int.mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ d by omega)
  have := Int.mul_nonneg ha (show 0 ≤ d-c by omega)
  grind

private theorem product_bound {a b c d A B AB Z : Int}
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (ba : a≤A) (bb : b≤B) (bt : a+b≤AB) (bz : c+d≤Z) :
    4*(3*a*b*(a+b)*c*d*(c+d)) ≤ 3*A*B*AB*Z^3 := by
  have sq : 0≤(c-d)*(c-d) := by
    by_cases h : 0≤c-d
    · exact Int.mul_nonneg h h
    · have h' := Int.mul_nonneg (show 0≤d-c by omega) (show 0≤d-c by omega)
      grind
  have ab := mulBounds ha hb ba bb
  have ab0 := Int.mul_nonneg ha hb
  have left := mulBounds ab0 (show 0≤a+b by omega) ab bt
  have zz := mulBounds (show 0≤c+d by omega) (show 0≤c+d by omega) bz bz
  have cd0 := Int.mul_nonneg hc hd
  have cd : 4*(c*d) ≤ Z*Z := by grind
  have right := mulBounds (show 0≤4*(c*d) by omega) (show 0≤c+d by omega) cd bz
  have whole := mulBounds (Int.mul_nonneg ab0 (show 0≤a+b by omega))
    (Int.mul_nonneg (show 0≤4*(c*d) by omega) (show 0≤c+d by omega)) left right
  grind

private def initial (W : Int) : Box := ⟨0,W/2,0,W/4⟩

/-- Verifying this small certificate excludes every sextuple under the proposed cap. -/
private theorem excludes (v : Fin 6 → Int) (h : PositiveSix v) {S F C : Int}
    (minor : MinorCondition v C) (frontier : S ≤ v 0+v 1+v 2+v 3) {depth : Nat}
    (checked : certify C (S-2*F) (4*F-S) depth (initial (4*F-S)) = true) : F < v 5 := by
  apply Classical.byContradiction
  intro hn
  have h01 := h.2.1 0 1 (by decide); have h12 := h.2.1 1 2 (by decide)
  have h23 := h.2.1 2 3 (by decide); have h34 := h.2.1 3 4 (by decide)
  have h45 := h.2.1 4 5 (by decide)
  let a := v 1-v 0
  let b := v 2-v 1
  let c := v 4-v 3
  let d := v 5-v 4
  let z := c+d
  let W := 4*F-S
  let base := S-2*F
  have ha : 0<a := by dsimp [a]; omega
  have hb : 0<b := by dsimp [b]; omega
  have hc : 0<c := by dsimp [c]; omega
  have hd : 0<d := by dsimp [d]; omega
  have w : a+2*b+4*z≤W := by dsimp [a,b,z,c,d,W]; omega
  have lo : base+b+2*z≤v 0+v 3 := by dsimp [base,b,z,c,d]; omega
  have cover : (initial W).contains b z := by dsimp [initial,Box.contains,z] at *; omega
  obtain ⟨q,⟨bl,bh,zl,zh⟩,valid⟩ := leaf checked cover
  let L := rootLower base q
  change reject C base W q = true at valid
  simp only [reject, Bool.or_eq_true, decide_eq_true_eq] at valid
  rcases valid with impossible|⟨hl,lsq,p₁,p₂⟩
  · omega
  change L*L ≤ base+q.b₀+2*q.z₀ at lsq
  change (W-q.b₀-4*q.z₀)*q.z₁ ≤ 2*L^4 at p₁
  have cases := minor L hl (by omega)
  have A : a≤W-2*q.b₀-4*q.z₀ := by omega
  have AB : a+b≤W-q.b₀-4*q.z₀ := by omega
  have abInter : v 2-v 0 = a+b := by dsimp [a,b]; omega
  have zInter : v 5-v 3 = c+d := by dsimp [c,d]; omega
  rw [abInter,zInter] at cases
  rcases cases with large|det
  · have := mulBounds (show 0≤a+b by omega) (show 0≤z by dsimp [z]; omega) AB zh
    change 2*L^4 < (a+b)*z at large
    omega
  · have bound := product_bound (show 0≤a by omega) (show 0≤b by omega)
      (show 0≤c by omega) (show 0≤d by omega) A bh AB zh
    change C*L^10 ≤ 3*a*b*(a+b)*c*d*(c+d) at det
    change 3*(W-2*q.b₀-4*q.z₀)*q.b₁*(W-q.b₀-4*q.z₀)*q.z₁^3 < 4*C*L^10 at p₂
    have final : 4*(C*L^10) ≤ 4*(3*a*b*(a+b)*c*d*(c+d)) := by omega
    have eq : 4*C*L^10 = 4*(C*L^10) := by grind
    omega

set_option maxHeartbeats 0 in
private theorem baseBox : certify 128 (20000000000000-2*5233000000000)
    (4*5233000000000-20000000000000) 9 (initial (4*5233000000000-20000000000000)) = true := by decide

set_option maxHeartbeats 0 in
private theorem capBox : certify 128 (38390000000000-2*10000000000000)
    (4*10000000000000-38390000000000) 9 (initial (4*10000000000000-38390000000000)) = true := by decide

theorem largest_gt_128 (v : Fin 6 → Int) (h : PositiveSix v) (minor : MinorCondition v 128)
    (frontier : 20_000_000_000_000 ≤ v 0+v 1+v 2+v 3) : 5_233_000_000_000 < v 5 :=
  excludes v h minor frontier baseBox

theorem ten_trillion_cap_128 (v : Fin 6 → Int) (h : PositiveSix v) (minor : MinorCondition v 128)
    (cap : v 5 ≤ 10_000_000_000_000) : v 0+v 1+v 2+v 3 < 38_390_000_000_000 := by
  apply Classical.byContradiction
  intro hn
  have := excludes v h minor (show 38390000000000 ≤ v 0+v 1+v 2+v 3 by omega) capBox
  omega

set_option maxHeartbeats 0 in
private theorem parityBaseBox : certify 256 (20000000000000-2*5261000000000)
    (4*5261000000000-20000000000000) 9 (initial (4*5261000000000-20000000000000)) = true := by decide

set_option maxHeartbeats 0 in
private theorem parityCapBox : certify 256 (38203000000000-2*10000000000000)
    (4*10000000000000-38203000000000) 9 (initial (4*10000000000000-38203000000000)) = true := by decide

theorem largest_gt_256 (v : Fin 6 → Int) (h : PositiveSix v) (minor : MinorCondition v 256)
    (frontier : 20_000_000_000_000 ≤ v 0+v 1+v 2+v 3) : 5_261_000_000_000 < v 5 :=
  excludes v h minor frontier parityBaseBox

theorem ten_trillion_cap_256 (v : Fin 6 → Int) (h : PositiveSix v) (minor : MinorCondition v 256)
    (cap : v 5 ≤ 10_000_000_000_000) : v 0+v 1+v 2+v 3 < 38_203_000_000_000 := by
  apply Classical.byContradiction
  intro hn
  have := excludes v h minor (show 38203000000000 ≤ v 0+v 1+v 2+v 3 by omega) parityCapBox
  omega

/-- Necessary test involving just the four known members, the trial cap and a
    cross-root floor. The two missing members were maximized analytically. -/
theorem four_cap_test (v : Fin 6 → Int) (h : PositiveSix v) (minor : MinorCondition v 256)
    {L F : Int} (cap : v 5≤F) (pos : 0<L) (low : L*L≤v 0+v 3)
    (room : (v 2-v 0)*(F-v 3)≤2*L^4) :
    1024*L^10 ≤ 3*(v 1-v 0)*(v 2-v 1)*(v 2-v 0)*(F-v 3)^3 := by
  have h01 := h.2.1 0 1 (by decide); have h12 := h.2.1 1 2 (by decide)
  have h34 := h.2.1 3 4 (by decide); have h45 := h.2.1 4 5 (by decide)
  have z : v 5-v 3 = (v 4-v 3)+(v 5-v 4) := by omega
  have ab : v 2-v 0 = (v 1-v 0)+(v 2-v 1) := by omega
  rcases minor L pos low with large|det
  · have := mulBounds (a:=v 2-v 0) (c:=v 5-v 3) (by omega) (by omega)
      (Int.le_refl _) (show v 5-v 3≤F-v 3 by omega)
    omega
  · have p := product_bound (a:=v 1-v 0) (b:=v 2-v 1) (c:=v 4-v 3) (d:=v 5-v 4)
      (A:=v 1-v 0) (B:=v 2-v 1) (AB:=v 2-v 0) (Z:=F-v 3) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [←ab,←z] at p
    omega

private def rejectFourth (base W : Int) (q : Box) : Bool :=
  let a := W-2*q.b₀-3*q.z₀
  let span := W-q.b₀-2*q.z₀
  let s := rootGuess (base+q.b₀+q.z₀)
  let t := rootGuess (base+q.z₀)
  decide (a≤0) ||
  decide (0≤s ∧ s*s≤base+q.b₀+q.z₀ ∧ a*q.z₁<8*s*s*s) ||
  decide (0≤t ∧ t*t≤base+q.z₀ ∧ q.b₁*span<8*t*t*t)

private theorem fourth_of_box (v : Fin 6 → Int) (h : PositiveSix v) {S F : Int}
    (frontier : S ≤ v 0+v 1+v 2+v 3) {depth : Nat}
    (checked : certifyBy (rejectFourth (S-2*F) (4*F-S)) depth
      ⟨0,(4*F-S)/2,0,(4*F-S)/3⟩ = true) : F<v 3 := by
  apply Classical.byContradiction
  intro hn
  have h01 := h.2.1 0 1 (by decide); have h12 := h.2.1 1 2 (by decide)
  have h23 := h.2.1 2 3 (by decide)
  let a := v 1-v 0; let b := v 2-v 1; let c := v 3-v 2
  let base := S-2*F; let W := 4*F-S
  have ha : 0≤a := by dsimp [a]; omega
  have hb : 0≤b := by dsimp [b]; omega
  have hc : 0≤c := by dsimp [c]; omega
  have w : a+2*b+3*c≤W := by dsimp [a,b,c,W]; omega
  have l₁ : base+b+c≤v 0+v 2 := by dsimp [b,c,base]; omega
  have l₂ : base+c≤v 0+v 1 := by dsimp [c,base]; omega
  have cover : (Box.mk 0 (W/2) 0 (W/3)).contains b c := by dsimp [Box.contains]; omega
  obtain ⟨q,⟨bl,bh,cl,ch⟩,valid⟩ := leaf checked cover
  change rejectFourth base W q=true at valid
  simp only [rejectFourth, Bool.or_eq_true, decide_eq_true_eq] at valid
  rcases valid with (bad|⟨pos,sq,upper⟩)|⟨pos,sq,upper⟩
  · dsimp [a] at *; omega
  · have gp := rectangle_gap_product h01 h23 (h.2.2 0 2 (by decide)) (h.2.2 0 3 (by decide))
      (h.2.2 1 2 (by decide)) (h.2.2 1 3 (by decide)) pos (by omega)
    have p := mulBounds ha hc (show a≤W-2*q.b₀-3*q.z₀ by omega) ch
    change 8*_*_*_≤a*c at gp
    omega
  · have gp := rectangle_gap_product (h.2.1 0 3 (by decide)) h12
      (h.2.2 0 1 (by decide)) (h.2.2 0 2 (by decide))
      (show IsSquare (v 3+v 1) by simpa only [Int.add_comm] using h.2.2 1 3 (by decide))
      (show IsSquare (v 3+v 2) by simpa only [Int.add_comm] using h.2.2 2 3 (by decide)) pos (by omega)
    have span : 0≤v 3-v 0 := by omega
    have bound : v 3-v 0 ≤ W-q.b₀-2*q.z₀ := by dsimp [a,b,c] at *; omega
    have p := mulBounds hb span bh bound
    rw [Int.mul_comm b (v 3-v 0)] at p
    change 8*_*_*_≤(v 3-v 0)*b at gp
    omega

set_option maxHeartbeats 0 in
private theorem fourthBox :
    let F : Int := 5_016_655_000_000
    let S : Int := 20_000_000_000_000
    let W := 4*F-S
    certifyBy (rejectFourth (S-2*F) W) 12 ⟨0,W/2,0,W/3⟩ = true := by decide

/-- Uses only the three pairings of four members and the audited sum premise. -/
theorem fourth_gt_from_rectangles (v : Fin 6 → Int) (h : PositiveSix v)
    (frontier : 20_000_000_000_000 ≤ v 0+v 1+v 2+v 3) : 5_016_655_000_000 < v 3 :=
  fourth_of_box v h frontier fourthBox

end PairwiseSquares.MinorBounds
