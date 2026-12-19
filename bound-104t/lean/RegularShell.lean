import RegularBand

namespace PairwiseSquares.RegularFive

/-- Every homogeneous five in this narrow interval for its two largest members
has been tested for an insertion at any positive height. -/
def ShellClear (low high : ℤ) := ∀ (u : Fin 5 → ℤ) (R y : ℤ),
  (∀ i, 0<u i) → StrictMono u → (∀ i j, i<j → IsSquare (u i+u j)) →
  (R=2 ∨ R=18) → (∀ i, u i%32=R ∧ u i%3≠0) →
  low<u 3 → u 4≤high → 20000000000000≤u 0+u 1+u 2+u 3 →
  0<y → (∀ i, y≠u i ∧ IsSquare (y+u i)) → False

private def skipIndex (o : Fin 6) (i : Fin 5) : Fin 6 :=
  if i.val<o.val then i.castSucc else i.succ

private theorem positions (o : Fin 6) (i : Fin 5) :
    skipIndex o i ≠ o ∧ i.castSucc ≤ skipIndex o i ∧ skipIndex o i ≤ i.succ := by revert o i; decide

private theorem increasing (o : Fin 6) : StrictMono (skipIndex o) := by revert o; decide

theorem largest_of_shell {low high : ℤ} (within : high≤20000000000000)
    (v : Fin 6 → ℤ) (six : PositiveSix v)
    (ordinary : 20000000000000≤v 0+v 1+v 2+v 3)
    (quarter : QuotientTwenty.Clear 20000000000000 2)
    (ninth : QuotientTwenty.Clear 20000000000000 3)
    (prior : Clear low) (shell : ShellClear low high) : high<v 5 := by
  by_contra! bounded
  have vm : StrictMono v := fun i j ij => six.2.1 i j ij
  have upper : v 4≤20000000000000 := by have := vm (by decide : (4:Fin 6)<5); omega
  have unit := (QuotientTwenty.eight_classes v six upper ordinary quarter ninth).1
  obtain ⟨o,R,choice,hom⟩:=homogeneous v six (fun i => (unit i).2)
  let u (i : Fin 5) := v (skipIndex o i)
  have pos (i : Fin 5) : 0<u i := six.1 _
  have mono : StrictMono u := vm.comp (increasing o)
  have pairs (i j : Fin 5) (lt : i<j) : IsSquare (u i+u j) :=
    six.2.2 _ _ (increasing o lt)
  have units (i : Fin 5) : u i%32=R ∧ u i%3≠0 :=
    ⟨hom _ (positions o i).1,(unit _).1⟩
  have sum : 20000000000000≤u 0+u 1+u 2+u 3 := by
    have lower (i : Fin 5) : v i.castSucc≤u i := vm.monotone (positions o i).2.1
    have a : v 0≤u 0 := lower 0
    have b : v 1≤u 1 := lower 1
    have c : v 2≤u 2 := lower 2
    have d : v 3≤u 3 := lower 3
    omega
  have ext (i : Fin 5) : v o≠u i ∧ IsSquare (v o+u i) := by
    have ne := (positions o i).1.symm
    refine ⟨fun eq => ne (vm.injective eq),?_⟩
    by_cases lt : o<skipIndex o i
    · exact six.2.2 _ _ lt
    · simpa only [add_comm] using six.2.2 (skipIndex o i) o (by omega)
  by_cases small : u 3≤low
  · exact prior u R (v o) pos mono pairs choice units small sum (six.1 o) ext
  · have top : u 4≤v 5 := vm.monotone (positions o 4).2.2
    exact shell u R (v o) pos mono pairs choice units (lt_of_not_ge small)
      (top.trans bounded) sum (six.1 o) ext

/-- The two factors of each common gap lie on opposite residue classes
modulo eight when their underlying roots are both two modulo four. -/
theorem gap_classes {r s : ℤ} (hr : r%4=2) (hs : s%4=2) :
    (s-r)%4=0 ∧ (s+r-(s-r)-4)%8=0 ∧ s^2-r^2=(s-r)*(s+r) := by
  refine ⟨by omega,by omega,by ring⟩

end PairwiseSquares.RegularFive
