import RootPatterns

/-! A parity obstruction on the three integer steps in either upper gap. -/
namespace PairwiseSquares.StepParity
open RootPatterns MinorParity

private theorem eight_of_four {p u g : ℤ} (eq : g=p*(2*u+p)) (zero : p%4=0) :
    8 ∣ g := by
  have h : p=4*(p/4) := by omega
  refine ⟨p/4*(u+2*(p/4)),?_⟩
  calc g = (4*(p/4))*(2*u+4*(p/4)) := by conv_lhs => rw [eq,h]
       _ = _ := by ring

private theorem odd_of_two {p u g : ℤ} (eq : g=p*(2*u+p)) (two : p%4=2) (eight : 8 ∣ g) :
    u%2=1 := by
  by_contra! h
  have hp : p=4*(p/4)+2 := by omega
  have hu : u=2*(u/2) := by omega
  have value : g=8*(2*(p/4)*(u/2)+2*(p/4)^2+2*(p/4)+u/2)+4 := by
    calc g = (4*(p/4)+2)*(2*(2*(u/2))+(4*(p/4)+2)) := by conv_lhs => rw [eq,hp,hu]
         _ = _ := by ring
  omega

def step {v} (g : RootGrid v) (i j k : Fin 3) : ℤ := g.r i k-g.r i j

/-- Two steps congruent to two, together with a third divisible by four,
would produce two odd lower members. This works at every height. -/
theorem forbidden (v : Fin 6 → ℤ) (six : PositiveSix v) (g : RootGrid v)
    {i n t j k : Fin 3} (diff : i≠n) (jk : j<k)
    (p : step g i j k%4=2) (q : step g n j k%4=2) (z : step g t j k%4=0) : False := by
  let gap := v (col k)-v (col j)
  have factors (a : Fin 3) : gap=step g a j k*(2*g.r a j+step g a j k) := by
    dsimp [gap,step]; nlinarith only [g.square a j,g.square a k]
  have eight := eight_of_four (factors t) z
  have cp := ParityGaps.pairParity v six (i:=col j) (j:=col k) (by
    intro eq; have e := congrArg Fin.val eq; change j.val+3=k.val+3 at e; omega)
  have upper_even : v (col j)%2=0 := by dsimp [gap] at eight; omega
  have odd (a : Fin 3) (two : step g a j k%4=2) : v (row a)%2=1 := by
    have u := odd_of_two (factors a) two eight
    have sq := congrArg (fun x : ℤ => x%2) (g.square a j)
    change (g.r a j*g.r a j)%2=(v (row a)+v (col j))%2 at sq
    rw [Int.mul_emod,u] at sq
    omega
  have pair := ParityGaps.pairParity v six (i:=row i) (j:=row n) (by
    intro eq; apply diff; apply Fin.ext; exact congrArg (fun z : Fin 6 => z.val) eq)
  have := odd i p; have := odd n q; omega

/-- The first step in each upper gap is at least fifteen. -/
theorem first_steps (v : Fin 6 → ℤ) (six : PositiveSix v) (g : RootGrid v) :
    15≤leftStep g 0 ∧ 15≤rightStep g 0 := by
  have bound {j k : Fin 3} (jk : j<k)
      (ratio : 12*step g 0 j k≤17*step g 2 j k) : 15≤step g 0 j k := by
    have separate (i n : Fin 3) (lt : i<n) :
        2≤step g i j k-step g n j k ∧ 2 ∣ step g i j k-step g n j k := by
      have eq : step g i j k-step g n j k=g.mixed i n j k := by unfold step RootGrid.mixed; ring
      rw [eq]; exact ⟨mixed_two v six g lt jk,g.mixed_even _ _ _ _⟩
    have a := separate 0 1 (by decide)
    have b := separate 1 2 (by decide)
    by_contra! low
    exact forbidden v six g (i:=0) (n:=2) (t:=1) (by decide) jk (by omega) (by omega) (by omega)
  have ranges := step_ranges v six g
  exact ⟨bound (j:=0) (k:=1) (by decide) ranges.2.1,bound (j:=1) (k:=2) (by decide) ranges.2.2⟩

end PairwiseSquares.StepParity
