import QuotientTwenty

namespace PairwiseSquares.RegularFive

private def edge (a b : Fin 32) : Bool :=
  let s := (a.val+b.val)%32
  s==0 || s==1 || s==4 || s==9 || s==16 || s==17 || s==25

private theorem sq32 {n : ℤ} (h : IsSquare n) :
    n%32=0 ∨ n%32=1 ∨ n%32=4 ∨ n%32=9 ∨ n%32=16 ∨ n%32=17 ∨ n%32=25 := by
  obtain ⟨r,_,e⟩:=h
  rw [←e,Int.mul_emod]
  have hl:=Int.emod_nonneg r (by decide : (32:ℤ)≠0)
  have hu:=Int.emod_lt_of_pos r (by decide : (0:ℤ)<32)
  interval_cases r%32 <;> decide

set_option maxRecDepth 8192 in
private theorem four : ∀ a : Fin 32, a.val%4≠0 → ∀ b : Fin 32, b.val%4≠0 →
    edge a b → ∀ c : Fin 32, c.val%4≠0 → edge a c → edge b c →
    ∀ d : Fin 32, d.val%4≠0 → edge a d → edge b d → edge c d →
    a.val%16=2 ∨ b.val%16=2 := by decide +kernel

private theorem pair (v : Fin 6 → ℤ) (h : PositiveSix v) {i j : Fin 6} (ne : i≠j) :
    IsSquare (v i+v j) := by
  by_cases lt : i<j
  · exact h.2.2 i j lt
  · simpa only [add_comm] using h.2.2 j i (by omega)

private theorem others (i j : Fin 6) : ∃ k l : Fin 6, i≠k ∧ j≠k ∧ i≠l ∧ j≠l ∧ k≠l := by
  revert i j; decide

/-- In the non-multiple-of-four branch at most one member can lie outside
the residue two modulo sixteen. -/
theorem regular_pair (v : Fin 6 → ℤ) (h : PositiveSix v) (unit : ∀ i, v i%4≠0)
    {i j : Fin 6} (ne : i≠j) : v i%16=2 ∨ v j%16=2 := by
  let r (t : Fin 6) : Fin 32 := ⟨(v t%32).toNat,by omega⟩
  have lift (t : Fin 6) : ((r t).val:ℤ)=v t%32 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have nh (t : Fin 6) : (r t).val%4≠0 := by have:=lift t; have:=unit t; omega
  have link {k l : Fin 6} (d : k≠l) : edge (r k) (r l) := by
    have x:=sq32 (pair v h d); have a:=lift k; have b:=lift l
    simp [edge]; omega
  obtain ⟨k,l,ik,jk,il,jl,kl⟩:=others i j
  have ok:=four (r i) (nh _) (r j) (nh _) (link ne) (r k) (nh _) (link ik) (link jk)
    (r l) (nh _) (link il) (link jl) (link kl)
  have a:=lift i; have b:=lift j; omega

/-- Five members share a single residue, either two or eighteen modulo 32. -/
theorem homogeneous (v : Fin 6 → ℤ) (h : PositiveSix v) (unit : ∀ i, v i%4≠0) :
    ∃ (o : Fin 6) (R : ℤ), (R=2 ∨ R=18) ∧ ∀ i, i≠o → v i%32=R := by
  have exc : ∃ o : Fin 6, ∀ i, i≠o → v i%16=2 := by
    by_cases has : ∃ o, v o%16≠2
    · obtain ⟨o,no⟩:=has
      exact ⟨o,fun i ne => (regular_pair v h unit ne).resolve_right no⟩
    · push Not at has; exact ⟨0,fun i _ => has i⟩
  obtain ⟨o,ok⟩:=exc
  obtain ⟨k,_,ne,_,_,_,_⟩:=others o o
  have base:=ok k ne.symm
  refine ⟨o,v k%32,by omega,?_⟩
  intro i io
  by_cases eq : i=k
  · rw [eq]
  · have a:=ok i io; have b:=sq32 (pair v h eq); omega

/-- Every root used by a complementary representation lies in one progression. -/
theorem root_progression {a b R t : ℤ} (choice : R=2 ∨ R=18)
    (ha : a%32=R) (hb : b%32=R) (sq : t*t=a+b) : t%4=2 := by
  have h : (t*t)%8=4 := by rw [sq]; omega
  rw [Int.mul_emod] at h
  have hl:=Int.emod_nonneg t (by decide : (8:ℤ)≠0)
  have hu:=Int.emod_lt_of_pos t (by decide : (0:ℤ)<8)
  have lift : t%4=(t%8)%4 := by omega
  rw [lift]; interval_cases t%8 <;> norm_num at *

theorem sum_progression {a b c d R : ℤ} (choice : R=2 ∨ R=18)
    (ha : a%32=R) (hb : b%32=R) (hc : c%32=R) (hd : d%32=R) :
    (a+b+c+d)%32=8 := by omega

private def skip (o : Fin 6) (i : Fin 5) : Fin 6 :=
  if i.val<o.val then i.castSucc else i.succ

private theorem positions (o : Fin 6) (i : Fin 5) :
    skip o i ≠ o ∧ i.castSucc ≤ skip o i ∧ skip o i ≤ i.succ := by revert o i; decide

private theorem increasing (o : Fin 6) : StrictMono (skip o) := by revert o; decide

def Clear (cap : ℤ) := ∀ (u : Fin 5 → ℤ) (R y : ℤ),
  (∀ i, 0<u i) → StrictMono u → (∀ i j, i<j → IsSquare (u i+u j)) →
  (R=2 ∨ R=18) → (∀ i, u i%32=R ∧ u i%3≠0) →
  u 3≤cap → 20000000000000≤u 0+u 1+u 2+u 3 →
  0<y → (∀ i, y≠u i ∧ IsSquare (y+u i)) → False

/-- A search of only the homogeneous fives suffices to bound the runner-up.
The fifth member of such a five and its positive addition can both be unbounded. -/
theorem second_gt {cap : ℤ} (v : Fin 6 → ℤ) (six : PositiveSix v)
    (ordinary : 20000000000000≤v 0+v 1+v 2+v 3)
    (quarter : QuotientTwenty.Clear cap 2) (ninth : QuotientTwenty.Clear cap 3)
    (clear : Clear cap) : cap<v 4 := by
  by_contra! upper
  have unit := (QuotientTwenty.eight_classes v six upper ordinary quarter ninth).1
  obtain ⟨o,R,choice,hom⟩:=homogeneous v six (fun i => (unit i).2)
  let u (i : Fin 5) := v (skip o i)
  have vm : StrictMono v := fun i j ij => six.2.1 i j ij
  have lower (i : Fin 5) : v i.castSucc≤u i := vm.monotone (positions o i).2.1
  apply clear u R (v o) (fun i => six.1 _) (vm.comp (increasing o))
    (fun i j lt => six.2.2 _ _ (increasing o lt)) choice
    (fun i => ⟨hom _ (positions o i).1,(unit _).1⟩)
  · exact (vm.monotone (positions o 3).2.2).trans upper
  · have a : v 0≤u 0 := lower 0
    have b : v 1≤u 1 := lower 1
    have c : v 2≤u 2 := lower 2
    have d : v 3≤u 3 := lower 3
    linarith only [a,b,c,d,ordinary]
  · exact six.1 o
  · intro i
    exact ⟨fun eq => (positions o i).1 (vm.injective eq).symm,pair v six (positions o i).1.symm⟩

end PairwiseSquares.RegularFive
