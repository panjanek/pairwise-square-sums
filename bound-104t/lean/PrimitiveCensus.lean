import ParityGaps
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Reductions to five earlier integer members and one prescribed rational
denominator in a largest-member search. -/
namespace PairwiseSquares.PrimitiveCensus

private theorem pair (v : Fin 6 → ℤ) (h : PositiveSix v) {i j : Fin 6} (ne : i≠j) :
    IsSquare (v i+v j) := by
  by_cases lt : i<j
  · exact h.2.2 i j lt
  · simpa [add_comm] using h.2.2 j i (show j<i by omega)

private theorem square3 {n : ℤ} (sq : IsSquare n) : n%3=0 ∨ n%3=1 := by
  obtain ⟨r,_,e⟩:=sq
  rw [←e,Int.mul_emod]
  have hl:=Int.emod_nonneg r (by decide : (3:ℤ)≠0)
  have hu:=Int.emod_lt_of_pos r (by decide : (0:ℤ)<3)
  interval_cases r%3 <;> decide

private theorem square4 {n : ℤ} (sq : IsSquare n) : n%4=0 ∨ n%4=1 := by
  obtain ⟨r,_,e⟩:=sq
  rw [←e,Int.mul_emod]
  have hl:=Int.emod_nonneg r (by decide : (4:ℤ)≠0)
  have hu:=Int.emod_lt_of_pos r (by decide : (0:ℤ)<4)
  interval_cases r%4 <;> decide

private theorem nine {n : ℤ} (sq : IsSquare n) (zero : n%3=0) : n%9=0 := by
  obtain ⟨r,_,e⟩:=sq
  rw [←e,Int.mul_emod] at zero ⊢
  have hl:=Int.emod_nonneg r (by decide : (9:ℤ)≠0)
  have hu:=Int.emod_lt_of_pos r (by decide : (0:ℤ)<9)
  have transfer : r%3=(r%9)%3 := by omega
  rw [transfer] at zero
  interval_cases r%9 <;> norm_num at *

def FiveDivisible (v : Fin 6 → ℤ) (m : ℤ) := ∃ o : Fin 6, ∀ i, i≠o → v i%m=0

theorem four_of_one (v : Fin 6 → ℤ) (h : PositiveSix v) {k : Fin 6} (z : v k%4=0) :
    FiveDivisible v 4 := by
  have allEven (i : Fin 6) (e : v i%2=0) : v i%4=0 := by
    by_cases ne : i=k
    · simpa [ne] using z
    · have sq:=square4 (pair v h ne); omega
  by_cases all : ∀ i, v i%2=0
  · exact ⟨0,fun i _ => allEven i (all i)⟩
  · obtain ⟨o,odd⟩:=Classical.not_forall.mp all
    exact ⟨o,fun i ne => allEven i ((ParityGaps.pairParity v h ne).resolve_right odd)⟩

private theorem two_more : ∀ i o : Fin 6, ∃ j k : Fin 6,
  j≠o ∧ k≠o ∧ i≠j ∧ i≠k ∧ j≠k := by decide

theorem nine_of_one (v : Fin 6 → ℤ) (h : PositiveSix v) {k : Fin 6} (z : v k%3=0) :
    FiveDivisible v 9 := by
  have types (i : Fin 6) : v i%3=0 ∨ v i%3=1 := by
    by_cases ne : i=k
    · exact Or.inl (ne ▸ z)
    · have sq:=square3 (pair v h ne); omega
  have base : FiveDivisible v 3 := by
    by_cases all : ∀ i, v i%3=0
    · exact ⟨0,fun i _ => all i⟩
    · obtain ⟨o,one⟩:=Classical.not_forall.mp all
      refine ⟨o,fun i ne => ?_⟩
      have a:=types i; have b:=types o; have c:=square3 (pair v h ne); omega
  obtain ⟨o,div⟩:=base
  refine ⟨o,fun i ne => ?_⟩
  obtain ⟨j,l,nj,nl,ij,il,jl⟩:=two_more i o
  have a:=div i ne; have b:=div j nj; have c:=div l nl
  have x:=nine (pair v h ij) (by omega)
  have y:=nine (pair v h il) (by omega)
  have t:=nine (pair v h jl) (by omega)
  omega

private theorem scaled_root {r d : ℤ} (choice : d=2 ∨ d=3) (z : (r*r)%(d*d)=0) :
    d*(r/d)=r := by
  rcases choice with c|c <;> subst d
  · have rz : (r*r)%2=0 := by omega
    rw [Int.mul_emod] at rz
    have alt : r%2=0 ∨ r%2=1 := by omega
    rcases alt with a|a <;> rw [a] at rz <;> omega
  · have rz : (r*r)%3=0 := by omega
    rw [Int.mul_emod] at rz
    have alt : r%3=0 ∨ r%3=1 ∨ r%3=2 := by omega
    rcases alt with a|a|a <;> rw [a] at rz <;> omega

/-- The five quotients are integers with square pair sums. The omitted member
is a positive, distinct numerator for the extension with denominator d squared.
The cap applies to each of the five quotients, in their original integer scale. -/
theorem archive_branch (v : Fin 6 → ℤ) (h : PositiveSix v) {d B : ℤ} (choice : d=2 ∨ d=3)
    (cap : v 5≤B) (div : FiveDivisible v (d*d)) :
    ∃ o : Fin 6, ∃ u : Fin 6 → ℤ, 0<v o ∧ v o≤B ∧
      (∀ i, i≠o → 0<u i ∧ d*d*u i=v i ∧ d*d*u i≤B ∧ v o≠d*d*u i ∧ IsSquare (v o+d*d*u i)) ∧
      (∀ i j, i≠o → j≠o → i<j → u i<u j ∧ IsSquare (u i+u j)) := by
  obtain ⟨o,all⟩:=div
  let u (i : Fin 6) := v i/(d*d)
  have d0 : 0<d*d := by rcases choice with c|c <;> subst d <;> decide
  have eq (i : Fin 6) (ne : i≠o) : d*d*u i=v i := by
    have q:=Int.emod_add_mul_ediv (v i) (d*d)
    rw [all i ne,zero_add] at q; exact q
  have bounded (i : Fin 6) : v i≤B := by
    by_cases top : i=5
    · simpa [top] using cap
    · exact (h.2.1 i 5 (by omega)).le.trans cap
  refine ⟨o,u,h.1 o,bounded o,?_,?_⟩
  · intro i ne
    have ei:=eq i ne
    have pos : 0<u i := by by_contra! h'; have := mul_nonpos_of_nonneg_of_nonpos d0.le h'; linarith [h.1 i]
    rw [ei]; refine ⟨pos,rfl,bounded i,?_,pair v h ne.symm⟩
    by_cases a : i<o
    · exact (h.2.1 _ _ a).ne'
    · exact (h.2.1 _ _ (show o<i by omega)).ne
  · intro i j ni nj ij
    have ei:=eq i ni; have ej:=eq j nj
    have order : u i<u j := (mul_lt_mul_iff_right₀ d0).mp (by rw [ei,ej]; exact h.2.1 _ _ ij)
    obtain ⟨r,r0,rr⟩:=h.2.2 i j ij
    have rs : r*r=(d*d)*(u i+u j) := by rw [mul_add,ei,ej,rr]
    have dr:=scaled_root choice (show (r*r)%(d*d)=0 by simp [rs])
    refine ⟨order,r/d,Int.ediv_nonneg r0 (by rcases choice with c|c <;> omega),?_⟩
    apply (mul_right_injective₀ (ne_of_gt d0))
    calc d*d*(r/d*(r/d)) = (d*(r/d))*(d*(r/d)) := by ring
         _ = _ := by rw [dr,rs]

private theorem all_scaled (v : Fin 6 → ℤ) (h : PositiveSix v) {d : ℤ} (choice : d=2 ∨ d=3)
    (all : ∀ i, v i%(d*d)=0) : PositiveSix (fun i => v i/(d*d)) := by
  have d0 : 0<d*d := by rcases choice with c|c <;> subst d <;> decide
  have eq (i : Fin 6) : d*d*(v i/(d*d))=v i := by
    have q:=Int.emod_add_mul_ediv (v i) (d*d); rwa [all i,zero_add] at q
  refine ⟨fun i => ?_,fun i j ord => ?_,fun i j ord => ?_⟩
  · by_contra! h'; have := mul_nonpos_of_nonneg_of_nonpos d0.le h'; linarith only [this,eq i,h.1 i]
  · exact (mul_lt_mul_iff_right₀ d0).mp (by rw [eq,eq]; exact h.2.1 _ _ ord)
  · obtain ⟨r,r0,rr⟩:=h.2.2 i j ord
    have rs : r*r=(d*d)*(v i/(d*d)+v j/(d*d)) := by rw [mul_add,eq,eq,rr]
    have dr:=scaled_root choice (show (r*r)%(d*d)=0 by simp [rs])
    refine ⟨r/d,Int.ediv_nonneg r0 (by rcases choice with c|c <;> omega),?_⟩
    apply (mul_right_injective₀ (ne_of_gt d0))
    calc d*d*(r/d*(r/d)) = (d*(r/d))*(d*(r/d)) := by ring
         _ = _ := by rw [dr,rs]

theorem exceptional_is_unit (v : Fin 6 → ℤ) (h : PositiveSix v) {d : ℤ} (choice : d=2 ∨ d=3)
    (cap : v 5≤10000000000000)
    (census : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (o : Fin 6) (div : ∀ i, i≠o → v i%(d*d)=0) : v o%d≠0 := by
  intro bad
  have alt : ∃ j : Fin 6, j≠o := (by decide : ∀ k : Fin 6, ∃ j, j≠k) o
  obtain ⟨j,ne⟩:=alt
  have one:=div j ne
  have links:=pair v h ne
  have all : ∀ i, v i%(d*d)=0 := by
    intro i; by_cases eq : i=o
    · subst i; rcases choice with dd|dd <;> subst d
      · have z:=square4 links; omega
      · have z:=nine links (by omega); omega
    · exact div i eq
  have low:=census _ (all_scaled v h choice all)
  have a:=h.2.1 0 5 (by decide); have b:=h.2.1 1 5 (by decide)
  have c:=h.2.1 2 5 (by decide); have e:=h.2.1 3 5 (by decide)
  rcases choice with dd|dd <;> subst d <;> dsimp at low <;> omega

private theorem sq16 {n : ℤ} (sq : IsSquare n) : n%16=0 ∨ n%16=1 ∨ n%16=4 ∨ n%16=9 := by
  obtain ⟨r,_,e⟩:=sq
  rw [←e,Int.mul_emod]
  have hl:=Int.emod_nonneg r (by decide : (16:ℤ)≠0)
  have hu:=Int.emod_lt_of_pos r (by decide : (0:ℤ)<16)
  interval_cases r%16 <;> decide

private def residues (a b : Fin 16) : Bool :=
  let s:=(a.val+b.val)%16
  s==0 || s==1 || s==4 || s==9

private def allowed (s : ℕ) := s%16=4 ∨ s%16=5 ∨ s%16=8 ∨ s%16=13
private instance (s : ℕ) : Decidable (allowed s) := by unfold allowed; infer_instance
set_option maxRecDepth 8192 in
private theorem sample16 : ∀ a : Fin 16, a.val%4≠0 → ∀ b : Fin 16, b.val%4≠0 →
    residues a b → ∀ c : Fin 16, c.val%4≠0 → residues a c → residues b c →
    ∀ e : Fin 16, e.val%4≠0 → residues a e → residues b e → residues c e →
    allowed (a.val+b.val+c.val+e.val) := by decide +kernel

/-- Every base four in the remaining branch uses one of four sum classes
modulo sixteen and a sum prime to three. -/
theorem residual_sum (v : Fin 6 → ℤ) (h : PositiveSix v)
    (no3 : ∀ i, v i%3≠0) (no4 : ∀ i, v i%4≠0) :
    let s:=v 0+v 1+v 2+v 3
    s%3≠0 ∧ (s%16=4 ∨ s%16=5 ∨ s%16=8 ∨ s%16=13) := by
  let r (i : Fin 6) : Fin 16 := ⟨(v i%16).toNat,by omega⟩
  have lift (i : Fin 6) : ((r i).val:ℤ)=v i%16 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have nh (i : Fin 6) : (r i).val%4≠0 := by have:=lift i; have:=no4 i; omega
  have link {i j : Fin 6} (ij : i<j) : residues (r i) (r j) := by
    have x:=sq16 (h.2.2 _ _ ij); have a:=lift i; have b:=lift j
    simp [residues]; omega
  have ok:=sample16 (r 0) (nh _) (r 1) (nh _) (link (by decide))
    (r 2) (nh _) (link (by decide)) (link (by decide))
    (r 3) (nh _) (link (by decide)) (link (by decide)) (link (by decide))
  constructor
  · have a:=no3 0; have b:=no3 1; have c:=no3 2; have d:=no3 3
    have A:=square3 (h.2.2 0 1 (by decide)); have B:=square3 (h.2.2 0 2 (by decide))
    have C:=square3 (h.2.2 0 3 (by decide)); have D:=square3 (h.2.2 1 2 (by decide))
    have E:=square3 (h.2.2 1 3 (by decide)); have F:=square3 (h.2.2 2 3 (by decide))
    omega
  · have a:=lift 0; have b:=lift 1; have c:=lift 2; have d:=lift 3
    unfold allowed at ok; omega

/-- The finite statement tested against the complete raw five census. The
five entries retain their original ordering after deleting the index o. -/
def ArchiveClear (d B : ℤ) := ∀ (o : Fin 6) (u : Fin 6 → ℤ) (y : ℤ),
  0<y → y≤B → y%d≠0 →
  (∀ i, i≠o → 0<u i ∧ d*d*u i≤B ∧ IsSquare (y+d*d*u i)) →
  (∀ i j, i≠o → j≠o → i<j → u i<u j ∧ IsSquare (u i+u j)) → False

/-- Combine the two external finite checks with the earlier census. -/
theorem capped_residues (v : Fin 6 → ℤ) (h : PositiveSix v) (cap : v 5≤10000000000000)
    (census : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (a2 : ArchiveClear 2 10000000000000) (a3 : ArchiveClear 3 10000000000000) :
    (∀ i, v i%3≠0 ∧ v i%4≠0) ∧
    (let s:=v 0+v 1+v 2+v 3
     s%48=4 ∨ s%48=5 ∨ s%48=8 ∨ s%48=13 ∨ s%48=20 ∨ s%48=29 ∨ s%48=37 ∨ s%48=40) := by
  have exclude (d : ℤ) (choice : d=2 ∨ d=3) (ac : ArchiveClear d 10000000000000)
      (five : FiveDivisible v (d*d)) : False := by
    obtain ⟨o,u,y0,capy,links,ordered⟩:=archive_branch v h choice cap five
    have div (i : Fin 6) (ne : i≠o) : v i%(d*d)=0 := by
      rw [←(links i ne).2.1]; simp
    apply ac o u (v o) y0 capy (exceptional_is_unit v h choice cap census o div) _ ordered
    intro i ne
    exact ⟨(links i ne).1,(links i ne).2.2.1,(links i ne).2.2.2.2⟩
  have n3 (i : Fin 6) (z : v i%3=0) := exclude 3 (Or.inr rfl) a3 (nine_of_one v h z)
  have n4 (i : Fin 6) (z : v i%4=0) := exclude 2 (Or.inl rfl) a2 (four_of_one v h z)
  refine ⟨fun i => ⟨n3 i,n4 i⟩,?_⟩
  have q:=residual_sum v h n3 n4
  let s:=v 0+v 1+v 2+v 3
  change s%3≠0 ∧ (s%16=4 ∨ s%16=5 ∨ s%16=8 ∨ s%16=13) at q
  change s%48=4 ∨ s%48=5 ∨ s%48=8 ∨ s%48=13 ∨ s%48=20 ∨ s%48=29 ∨ s%48=37 ∨ s%48=40
  have three : s%3=(s%48)%3 := by omega
  have sixteen : s%16=(s%48)%16 := by omega
  rw [three,sixteen] at q
  have lo:=Int.emod_nonneg s (by decide : (48:ℤ)≠0)
  have hi:=Int.emod_lt_of_pos s (by decide : (0:ℤ)<48)
  interval_cases s%48 <;> first | decide | norm_num at q

end PairwiseSquares.PrimitiveCensus
