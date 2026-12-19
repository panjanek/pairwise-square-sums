import PrimitiveCensus
import ClusteredTop

/-! Removing one exceptional residue leaves five square-scaled integers.
Bounding the second-largest original member bounds the fourth quotient,
even when the largest original member is arbitrarily large. -/
namespace PairwiseSquares.SecondBand
open PrimitiveCensus

private def skipIndex (o : Fin 6) (i : Fin 5) : Fin 6 :=
  if i.val<o.val then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩

private theorem positions (o : Fin 6) (i : Fin 5) :
    skipIndex o i ≠ o ∧ i.castSucc ≤ skipIndex o i ∧ (skipIndex o i).val ≤ i.val + 1 := by
  revert i o
  decide

private theorem order (o : Fin 6) {i j : Fin 5} (h : i<j) : skipIndex o i<skipIndex o j := by
  change (skipIndex o i).val < (skipIndex o j).val
  have lt : i.val<j.val := h
  unfold skipIndex
  split <;> split <;> dsimp <;> omega

def SumClasses (s : ℤ) := s%48=4 ∨ s%48=5 ∨ s%48=8 ∨ s%48=13 ∨
  s%48=20 ∨ s%48=29 ∨ s%48=37 ∨ s%48=40

/-- Every row of this finite quotient census is tested for a sixth distinct
positive integer at the original scale, with no bound on that integer. -/
def QuotientClear (q : ℤ) := ∀ (u : Fin 5 → ℤ) (y : ℤ),
  (∀ i, 0<u i) → StrictMono u →
  (∀ i j, i<j → IsSquare (u i+u j)) →
  q*q*u 3≤12000000000000 → 20000000000000≤q*q*(u 0+u 1+u 2+u 3) →
  0<y → (∀ i, y≠q*q*u i ∧ IsSquare (y+q*q*u i)) → False

/-- The 525 receipts enumerate the eligible fives; the separate factor-pair
check exhausts their integer extensions. -/
def BandFivesClear := ∀ (u : Fin 5 → ℤ) (y : ℤ),
  (∀ i, 0<u i) → StrictMono u → (∀ i j, i<j → IsSquare (u i+u j)) →
  (∀ i, u i%3≠0 ∧ u i%4≠0) → SumClasses (u 0+u 1+u 2+u 3) →
  20000000000000≤u 0+u 1+u 2+u 3 → u 0+u 1+u 2+u 3<40999999999987 →
  u 3≤10249999999998 → u 4≤12000000000000 →
  u 4<y → (∀ i, IsSquare (u i+y)) → False

private theorem exclude (v : Fin 6 → ℤ) (h : PositiveSix v) {q : ℤ} (choice : q=2 ∨ q=3)
    (clear : QuotientClear q) (cap : v 4≤12000000000000)
    (frontier : 20000000000000≤v 0+v 1+v 2+v 3) (five : FiveDivisible v (q*q)) : False := by
  obtain ⟨o,u,ypos,_,links,pairs⟩ := archive_branch v h choice (le_refl (v 5)) five
  let t (i : Fin 5) := u (skipIndex o i)
  have one (i : Fin 5) := links (skipIndex o i) (positions o i).1
  have two {i j : Fin 5} (ij : i<j) := pairs _ _ (positions o i).1 (positions o j).1 (order o ij)
  have mono {i j : Fin 6} (le : i≤j) : v i≤v j := (show StrictMono v from fun _ _ lt => h.2.1 _ _ lt).monotone le
  have dom (i : Fin 5) : v i.castSucc≤q*q*t i := by
    change v i.castSucc≤q*q*u (skipIndex o i)
    rw [(one i).2.1]
    exact mono (positions o i).2.1
  apply clear t (v o) (fun i => (one i).1) (fun _ _ lt => (two lt).1)
    (fun _ _ lt => (two lt).2)
  · have le : skipIndex o 3≤4 := by have hi := (positions o 3).2.2; change (skipIndex o 3).val≤4; exact hi
    exact (one 3).2.1.le.trans ((mono le).trans cap)
  · have a := dom 0; have b := dom 1; have c := dom 2; have d := dom 3
    change v 0≤_ at a; change v 1≤_ at b; change v 2≤_ at c; change v 3≤_ at d
    linarith only [frontier,a,b,c,d]
  · exact ypos
  · intro i
    exact ⟨(one i).2.2.2.1,(one i).2.2.2.2⟩

/-- The residue exclusions depend only on a second-largest-member cap. -/
theorem residual_of_second (v : Fin 6 → ℤ) (h : PositiveSix v) (cap : v 4≤12000000000000)
    (frontier : 20000000000000≤v 0+v 1+v 2+v 3) (q2 : QuotientClear 2) (q3 : QuotientClear 3) :
    (∀ i, v i%3≠0 ∧ v i%4≠0) ∧ SumClasses (v 0+v 1+v 2+v 3) := by
  have n3 (i : Fin 6) (hz : v i%3=0) := exclude v h (Or.inr rfl) q3 cap frontier (nine_of_one v h hz)
  have n4 (i : Fin 6) (hz : v i%4=0) := exclude v h (Or.inl rfl) q2 cap frontier (four_of_one v h hz)
  refine ⟨fun i => ⟨n3 i,n4 i⟩,?_⟩
  have res := residual_sum v h n3 n4
  let s := v 0+v 1+v 2+v 3
  change s%3≠0 ∧ (s%16=4 ∨ s%16=5 ∨ s%16=8 ∨ s%16=13) at res
  change SumClasses s
  unfold SumClasses
  have lift3 : s%3=(s%48)%3 := by omega
  have lift16 : s%16=(s%48)%16 := by omega
  rw [lift3,lift16] at res
  have lo := Int.emod_nonneg s (by decide : (48:ℤ)≠0)
  have hi := Int.emod_lt_of_pos s (by decide : (0:ℤ)<48)
  interval_cases s%48 <;> first | decide | norm_num at res

/-- The fourth-member lower bound now applies for e ≤ 12T at any f. -/
theorem fourth_of_second (v : Fin 6 → ℤ) (h : PositiveSix v) (cap : v 4≤12000000000000)
    (frontier : 20000000000000≤v 0+v 1+v 2+v 3) (q2 : QuotientClear 2) (q3 : QuotientClear 3)
    (band : BandFivesClear) : 10249999999999≤v 3 := by
  by_contra! small
  obtain ⟨units,classes⟩ := residual_of_second v h cap frontier q2 q3
  let t (i : Fin 5) := v i.castSucc
  have order_v : StrictMono v := fun _ _ lt => h.2.1 _ _ lt
  apply band t (v 5) (fun i => h.1 i.castSucc) (fun _ _ lt => order_v lt)
    (fun i j lt => h.2.2 i.castSucc j.castSucc lt)
    (fun i => units i.castSucc) classes frontier _ (by dsimp [t]; omega) cap
    (h.2.1 4 5 (by decide)) (fun i => h.2.2 i.castSucc 5 (by have := i.isLt; exact this))
  have h01 := h.2.1 0 1 (by decide)
  have h12 := h.2.1 1 2 (by decide)
  have h23 := h.2.1 2 3 (by decide)
  change v 0+v 1+v 2+v 3<40999999999987
  omega

end PairwiseSquares.SecondBand
