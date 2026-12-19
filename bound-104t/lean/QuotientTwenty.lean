import SecondBand

namespace PairwiseSquares.QuotientTwenty
open PrimitiveCensus

def Clear (cap q : ℤ) := ∀ (u : Fin 5 → ℤ) (y : ℤ),
  (∀ i, 0<u i) → StrictMono u → (∀ i j, i<j → IsSquare (u i+u j)) →
  q*q*u 3≤cap → 20000000000000≤q*q*(u 0+u 1+u 2+u 3) →
  0<y → (∀ i, y≠q*q*u i ∧ IsSquare (y+q*q*u i)) → False

private def skip (o : Fin 6) (i : Fin 5) : Fin 6 :=
  if i.val<o.val then i.castSucc else i.succ

private theorem positions (o : Fin 6) (i : Fin 5) :
    skip o i ≠ o ∧ i.castSucc ≤ skip o i ∧ skip o i ≤ i.succ := by revert o i; decide

private theorem ordering (o : Fin 6) : StrictMono (skip o) := by revert o; decide

private theorem exclude {cap q : ℤ} (v : Fin 6 → ℤ) (six : PositiveSix v)
    (choice : q=2 ∨ q=3) (clear : Clear cap q) (upper : v 4≤cap)
    (sum : 20000000000000≤v 0+v 1+v 2+v 3) (div : FiveDivisible v (q*q)) : False := by
  obtain ⟨o,w,yp,_,links,pairs⟩:=archive_branch v six choice (le_refl (v 5)) div
  let u (i : Fin 5) := w (skip o i)
  have a (i : Fin 5) := links (skip o i) (positions o i).1
  have b {i j : Fin 5} (ij : i<j) := pairs _ _ (positions o i).1 (positions o j).1 (ordering o ij)
  have vm : StrictMono v := fun i j ij => six.2.1 i j ij
  have lower (i : Fin 5) : v i.castSucc≤q*q*u i := by
    change v i.castSucc≤q*q*w (skip o i)
    rw [(a i).2.1]
    exact vm.monotone (positions o i).2.1
  apply clear u (v o) (fun i => (a i).1) (fun _ _ lt => (b lt).1) (fun _ _ lt => (b lt).2)
  · exact (a 3).2.1.le.trans ((vm.monotone (positions o 3).2.2).trans upper)
  · have l0 : v 0≤q*q*u 0 := lower 0
    have l1 : v 1≤q*q*u 1 := lower 1
    have l2 : v 2≤q*q*u 2 := lower 2
    have l3 : v 3≤q*q*u 3 := lower 3
    linarith only [l0,l1,l2,l3,sum]
  · exact yp
  · intro i; exact ⟨(a i).2.2.2.1,(a i).2.2.2.2⟩

/-- Every residue exclusion depends only on the runner-up; the sixth
member can have arbitrary height. -/
theorem eight_classes {cap : ℤ} (v : Fin 6 → ℤ) (six : PositiveSix v)
    (upper : v 4≤cap) (sum : 20000000000000≤v 0+v 1+v 2+v 3)
    (quarter : Clear cap 2) (ninth : Clear cap 3) :
    (∀ i, v i%3≠0 ∧ v i%4≠0) ∧ SecondBand.SumClasses (v 0+v 1+v 2+v 3) := by
  have n3 (i : Fin 6) (zero : v i%3=0) :=
    exclude v six (Or.inr rfl) ninth upper sum (nine_of_one v six zero)
  have n4 (i : Fin 6) (zero : v i%4=0) :=
    exclude v six (Or.inl rfl) quarter upper sum (four_of_one v six zero)
  refine ⟨fun i => ⟨n3 i,n4 i⟩,?_⟩
  let s := v 0+v 1+v 2+v 3
  have r := residual_sum v six n3 n4
  change s%3≠0 ∧ (s%16=4 ∨ s%16=5 ∨ s%16=8 ∨ s%16=13) at r
  change SecondBand.SumClasses s
  unfold SecondBand.SumClasses
  omega

/-- The first four of an eligible quotient are within the ordinary census.
Strict ordering also covers the exact 20T boundary of that census. -/
theorem quotient_sum {q : ℤ} (u : Fin 5 → ℤ) (pos : ∀ i, 0<u i) (mono : StrictMono u)
    (choice : q=2 ∨ q=3) (cap : q*q*u 3≤20000000000000) :
    u 0+u 1+u 2+u 3<20000000000000 := by
  have a := mono (by decide : (0:Fin 5)<3)
  have b := mono (by decide : (1:Fin 5)<3)
  have c := mono (by decide : (2:Fin 5)<3)
  have d := pos 3
  rcases choice with h|h <;> subst q <;> omega

end PairwiseSquares.QuotientTwenty
