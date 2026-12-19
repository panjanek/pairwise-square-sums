import ParityGaps

/-! Integral cross roots of a sextuple, their two successive mixed differences, and
    the divisibility of the resulting two-by-two determinant. -/
namespace PairwiseSquares.MinorParity

def row (i : Fin 3) : Fin 6 := ⟨i.val,by omega⟩
def col (j : Fin 3) : Fin 6 := ⟨j.val+3,by omega⟩

structure RootGrid (v : Fin 6 → Int) where
  r : Fin 3 → Fin 3 → Int
  nonneg : ∀ i j, 0 ≤ r i j
  square : ∀ i j, r i j*r i j = v (row i)+v (col j)

namespace RootGrid

noncomputable def ofCross (v : Fin 6 → Int)
    (roots : ∀ i j : Fin 3, IsSquare (v (row i)+v (col j))) : RootGrid v :=
  { r := fun i j => Classical.choose (roots i j)
    nonneg := fun i j => (Classical.choose_spec (roots i j)).1
    square := fun i j => (Classical.choose_spec (roots i j)).2 }

noncomputable def ofPositive (v : Fin 6 → Int) (h : PositiveSix v) : RootGrid v :=
  ofCross v (fun i j => h.2.2 (row i) (col j) (by change i.val<j.val+3; omega))

theorem exists_of_positive (v : Fin 6 → Int) (h : PositiveSix v) : Nonempty (RootGrid v) :=
  ⟨ofPositive v h⟩

def mixed {v} (g : RootGrid v) (i k j l : Fin 3) : Int :=
  (g.r k j-g.r i j)-(g.r k l-g.r i l)

def det {v} (g : RootGrid v) : Int :=
  g.mixed 0 1 0 1*g.mixed 1 2 1 2-g.mixed 0 1 1 2*g.mixed 1 2 0 1

private theorem sqParity (t : Int) : (t*t)%2 = t%2 := by
  rw [Int.mul_emod]
  have : t%2=0 ∨ t%2=1 := by omega
  rcases this with e|e <;> simp [e]

private theorem even_difference {x y u w : Int} (eq : x*x+y*y=u*u+w*w) :
    2 ∣ (u-x)-(y-w) := by
  have h₁ := sqParity x; have h₂ := sqParity y
  have h₃ := sqParity u; have h₄ := sqParity w
  omega

theorem mixed_even {v} (g : RootGrid v) (i k j l : Fin 3) : 2 ∣ g.mixed i k j l := by
  exact even_difference (x:=g.r i j) (y:=g.r k l) (u:=g.r k j) (w:=g.r i l)
    (by rw [g.square, g.square, g.square, g.square]; omega)

private theorem evenRoot {v} (g : RootGrid v) (i j : Fin 3)
    (a : v (row i)%2=0) (b : v (col j)%2=0) : 2 ∣ g.r i j := by
  have ep := sqParity (g.r i j)
  rw [g.square] at ep
  omega

theorem mixed_four {v} (g : RootGrid v) (i k j l : Fin 3)
    (iE : v (row i)%2=0) (kE : v (row k)%2=0)
    (jE : v (col j)%2=0) (lE : v (col l)%2=0) : 4 ∣ g.mixed i k j l := by
  obtain ⟨x,ex⟩ := evenRoot g i j iE jE
  obtain ⟨y,ey⟩ := evenRoot g k l kE lE
  obtain ⟨u,eu⟩ := evenRoot g k j kE jE
  obtain ⟨w,ew⟩ := evenRoot g i l iE lE
  have s₁ := g.square i j; have s₂ := g.square k l
  have s₃ := g.square k j; have s₄ := g.square i l
  rw [ex] at s₁; rw [ey] at s₂; rw [eu] at s₃; rw [ew] at s₄
  obtain ⟨t,ht⟩ := even_difference (x:=x) (y:=y) (u:=u) (w:=w) (by grind)
  refine ⟨t,?_⟩
  unfold mixed
  omega

private theorem div_row {a b c d : Int} (ea : 2 ∣ a) (eb : 2 ∣ b)
    (ec : 2 ∣ c) (ed : 2 ∣ d)
    (extra : (4 ∣ a ∧ 4 ∣ b) ∨ (4 ∣ c ∧ 4 ∣ d) ∨ (4 ∣ a+c ∧ 4 ∣ b+d)) :
    8 ∣ a*d-b*c := by
  rcases extra with ⟨⟨x,hx⟩,⟨y,hy⟩⟩|⟨⟨x,hx⟩,⟨y,hy⟩⟩|⟨⟨x,hx⟩,⟨y,hy⟩⟩
  · obtain ⟨u,hu⟩ := ec; obtain ⟨w,hw⟩ := ed
    exact ⟨x*w-y*u,by rw [hx,hy,hu,hw]; grind⟩
  · obtain ⟨u,hu⟩ := ea; obtain ⟨w,hw⟩ := eb
    exact ⟨u*y-w*x,by rw [hx,hy,hu,hw]; grind⟩
  · obtain ⟨u,hu⟩ := ec; obtain ⟨w,hw⟩ := ed
    refine ⟨x*w-y*u,?_⟩
    have a' : a=4*x-c := by omega
    have b' : b=4*y-d := by omega
    rw [a',b',hu,hw]
    grind

private theorem row_dvd {v} (g : RootGrid v) (i k : Fin 3)
    (ik : i<k) (iE : v (row i)%2=0) (kE : v (row k)%2=0)
    (evenCol : ∀ j, v (col j)%2=0) : 8 ∣ g.det := by
  have m := mixed_four g i k 0 1 iE kE (evenCol 0) (evenCol 1)
  have n := mixed_four g i k 1 2 iE kE (evenCol 1) (evenCol 2)
  apply div_row (mixed_even g 0 1 0 1) (mixed_even g 0 1 1 2)
    (mixed_even g 1 2 0 1) (mixed_even g 1 2 1 2)
  have choices : (i=0 ∧ k=1) ∨ (i=1 ∧ k=2) ∨ (i=0 ∧ k=2) := by omega
  rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨m,n⟩
  · exact Or.inr (Or.inl ⟨m,n⟩)
  · right; right
    unfold mixed at *
    omega

private theorem col_dvd {v} (g : RootGrid v) (j l : Fin 3)
    (jl : j<l) (jE : v (col j)%2=0) (lE : v (col l)%2=0)
    (evenRow : ∀ i, v (row i)%2=0) : 8 ∣ g.det := by
  have m := mixed_four g 0 1 j l (evenRow 0) (evenRow 1) jE lE
  have n := mixed_four g 1 2 j l (evenRow 1) (evenRow 2) jE lE
  unfold det
  rw [Int.mul_comm (g.mixed 0 1 1 2) (g.mixed 1 2 0 1)]
  apply div_row (mixed_even g 0 1 0 1) (mixed_even g 1 2 0 1)
    (mixed_even g 0 1 1 2) (mixed_even g 1 2 1 2)
  have choices : (j=0 ∧ l=1) ∨ (j=1 ∧ l=2) ∨ (j=0 ∧ l=2) := by omega
  rcases choices with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨m,n⟩
  · exact Or.inr (Or.inl ⟨m,n⟩)
  · right; right
    unfold mixed at *
    omega

theorem det_dvd_eight_of_parity {v} (g : RootGrid v)
    (hp : ∀ i j : Fin 6, i≠j → v i%2=0 ∨ v j%2=0) : 8 ∣ g.det := by
  have unique {k : Fin 6} (odd : v k%2≠0) (i : Fin 6) (ne : i≠k) :=
    (hp i k ne).resolve_right odd
  have separate (i j : Fin 3) : row i ≠ col j := by
    intro eq
    have x := congrArg Fin.val eq
    change i.val=j.val+3 at x
    omega
  have rc : (∀ i, v (row i)%2=0) ∨ (∀ j, v (col j)%2=0) := by
    by_cases hr : ∀ i, v (row i)%2=0
    · exact Or.inl hr
    · obtain ⟨i,hi⟩ := Classical.not_forall.mp hr
      exact Or.inr (fun j => unique hi _ (Ne.symm (separate i j)))
  have findPair (f : Fin 3 → Fin 6) (inj : ∀ i j, i≠j → f i≠f j) :
      ∃ i k, i<k ∧ v (f i)%2=0 ∧ v (f k)%2=0 := by
    by_cases e₀ : v (f 0)%2=0
    · by_cases e₁ : v (f 1)%2=0
      · exact ⟨0,1,by decide,e₀,e₁⟩
      · exact ⟨0,2,by decide,e₀,unique e₁ _ (inj 2 1 (by decide))⟩
    · exact ⟨1,2,by decide,unique e₀ _ (inj 1 0 (by decide)),unique e₀ _ (inj 2 0 (by decide))⟩
  rcases rc with rows|cols
  · obtain ⟨j,l,jl,ej,el⟩ := findPair col (by
      intro i j ne eq; have x := congrArg Fin.val eq; change i.val+3=j.val+3 at x; omega)
    exact col_dvd g j l jl ej el rows
  · obtain ⟨i,k,ik,ei,ek⟩ := findPair row (by
      intro i j ne eq; have x := congrArg Fin.val eq; change i.val=j.val at x; omega)
    exact row_dvd g i k ik ei ek cols

theorem det_dvd_eight {v} (g : RootGrid v) (h : PositiveSix v) : 8 ∣ g.det :=
  g.det_dvd_eight_of_parity (fun _ _ ne => ParityGaps.pairParity v h ne)

end RootGrid
end PairwiseSquares.MinorParity
