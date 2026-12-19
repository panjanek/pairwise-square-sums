import RegularBeyondTwentyFour
import RegularShell

/-! A shell argument for the largest member. Assume the largest member of a
six is at most `F ≤ 104T`. The earlier campaign already forces the runner-up
above 26T, so only three kinds of five remain:

* a member divisible by 3: five members are divisible by 9
  (`ScaledClear lo F 3`). For `F ≤ 45T` the quotient five lies in the
  ordinary archive (`scaled_sum`); for `F ≤ 58.5T` its four smallest members
  are at most 6.5T (`ninth_fourth`), the range of the unrestricted
  fourth-member census; for `F ≤ 104T` they are at most ⌊104T/9⌋
  (`ninth_fourth_wide`), which needs that census continued to there;
* otherwise a member divisible by 4: five members are divisible by 4. If the
  sixth is too, the whole six divided by 4 is a smaller six. Otherwise the
  quotients are all 2 modulo 4 (`QuarterShellClear`, `QuarterExceptionClear`)
  or all divisible by 4 (`ScaledClear lo F 4`; for `F ≤ 80T` these
  quotients lie in the ordinary archive, `sixteenth_sum`, and for
  `F ≤ 104T` their four smallest members are at most 6.5T,
  `sixteenth_fourth`). The quotients that are 2 modulo 4 are at most 26T
  (`quarter_fourth`), the range of the regular band censuses;
* otherwise five members share the class 2 or 18 modulo 32
  (`RegularFive.ShellClear`).

The ceiling 104T is where the case of a six wholly divisible by four stops
following from the 26T runner-up bound. All finite computations are
hypotheses of `largest_gt`. -/
namespace PairwiseSquares.ShellLargest
open PrimitiveCensus

/-! ### Square residues -/

private theorem sq4 {n : ℤ} (h : IsSquare n) : n%4=0 ∨ n%4=1 := by
  obtain ⟨r,_,e⟩:=h
  rw [←e,Int.mul_emod]
  have hl:=Int.emod_nonneg r (by decide : (4:ℤ)≠0)
  have hu:=Int.emod_lt_of_pos r (by decide : (0:ℤ)<4)
  interval_cases r%4 <;> decide

private theorem sq8 {n : ℤ} (h : IsSquare n) : n%8=0 ∨ n%8=1 ∨ n%8=4 := by
  obtain ⟨r,_,e⟩:=h
  rw [←e,Int.mul_emod]
  have hl:=Int.emod_nonneg r (by decide : (8:ℤ)≠0)
  have hu:=Int.emod_lt_of_pos r (by decide : (0:ℤ)<8)
  interval_cases r%8 <;> decide

private theorem sq32 {n : ℤ} (h : IsSquare n) :
    n%32=0 ∨ n%32=1 ∨ n%32=4 ∨ n%32=9 ∨ n%32=16 ∨ n%32=17 ∨ n%32=25 := by
  obtain ⟨r,_,e⟩:=h
  rw [←e,Int.mul_emod]
  have hl:=Int.emod_nonneg r (by decide : (32:ℤ)≠0)
  have hu:=Int.emod_lt_of_pos r (by decide : (0:ℤ)<32)
  interval_cases r%32 <;> decide

private theorem pair5 (u : Fin 5 → ℤ) (pairs : ∀ i j, i<j → IsSquare (u i+u j))
    {i j : Fin 5} (ne : i≠j) : IsSquare (u i+u j) := by
  by_cases lt : i<j
  · exact pairs i j lt
  · simpa only [add_comm] using pairs j i (by omega)

/-! ### (L1) Parity of the quarter quotients -/

/-- (L1) Five integers with pairwise square sums, each of which becomes a
square after multiplication by four and the addition of one fixed integer
that is not a multiple of four, are all 2 modulo 4 or all 0 modulo 4. -/
theorem quarter_parity (u : Fin 5 → ℤ) (y : ℤ)
    (pairs : ∀ i j, i<j → IsSquare (u i+u j)) (odd : y%4≠0)
    (ext : ∀ i, IsSquare (y+4*u i)) : (∀ i, u i%4=2) ∨ (∀ i, u i%4=0) := by
  have e0 := sq8 (ext 0)
  have e1 := sq8 (ext 1)
  have e2 := sq8 (ext 2)
  have p01 := sq4 (pairs 0 1 (by decide))
  have p02 := sq4 (pairs 0 2 (by decide))
  have p12 := sq4 (pairs 1 2 (by decide))
  have base : u 0%4=2 ∨ u 0%4=0 := by omega
  have same (i : Fin 5) : u i%4=u 0%4 := by
    by_cases z : i=0
    · rw [z]
    · have ei := sq8 (ext i)
      have p := sq4 (pair5 u pairs z)
      omega
  rcases base with b|b
  · exact Or.inl fun i => (same i).trans b
  · exact Or.inr fun i => (same i).trans b

/-- In the situation of (L1) the fixed integer is 1 modulo 8. -/
theorem quarter_height (u : Fin 5 → ℤ) (y : ℤ)
    (pairs : ∀ i j, i<j → IsSquare (u i+u j)) (odd : y%4≠0)
    (ext : ∀ i, IsSquare (y+4*u i)) : y%8=1 := by
  have e0 := sq8 (ext 0)
  rcases quarter_parity u y pairs odd ext with h|h <;> have := h 0 <;> omega

/-! ### (L2) Residues modulo 32 of members that are 2 modulo 4 -/

private def edge (a b : Fin 32) : Bool :=
  let s := (a.val+b.val)%32
  s==0 || s==1 || s==4 || s==9 || s==16 || s==17 || s==25

set_option maxRecDepth 8192 in
private theorem four : ∀ a : Fin 32, a.val%4≠0 → ∀ b : Fin 32, b.val%4≠0 →
    edge a b → ∀ c : Fin 32, c.val%4≠0 → edge a c → edge b c →
    ∀ d : Fin 32, d.val%4≠0 → edge a d → edge b d → edge c d →
    a.val%16=2 ∨ b.val%16=2 := by decide +kernel

private theorem others (i j : Fin 5) :
    ∃ k l : Fin 5, i≠k ∧ j≠k ∧ i≠l ∧ j≠l ∧ k≠l := by
  revert i j; decide

/-- Among five integers with pairwise square sums, none a multiple of four,
at most one lies outside the class 2 modulo 16. -/
theorem regular_pair (u : Fin 5 → ℤ) (pairs : ∀ i j, i<j → IsSquare (u i+u j))
    (unit : ∀ i, u i%4≠0) {i j : Fin 5} (ne : i≠j) : u i%16=2 ∨ u j%16=2 := by
  let r (t : Fin 5) : Fin 32 := ⟨(u t%32).toNat,by omega⟩
  have lift (t : Fin 5) : ((r t).val:ℤ)=u t%32 :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have nh (t : Fin 5) : (r t).val%4≠0 := by have:=lift t; have:=unit t; omega
  have link {k l : Fin 5} (d : k≠l) : edge (r k) (r l) := by
    have x:=sq32 (pair5 u pairs d); have a:=lift k; have b:=lift l
    simp [edge]; omega
  obtain ⟨k,l,ik,jk,il,jl,kl⟩:=others i j
  have ok:=four (r i) (nh _) (r j) (nh _) (link ne) (r k) (nh _) (link ik) (link jk)
    (r l) (nh _) (link il) (link jl) (link kl)
  have a:=lift i; have b:=lift j; omega

/-- (L2, corrected) Five integers that are all 2 modulo 4 and have pairwise
square sums either share one class, 2 or 18 modulo 32, or exactly four of
them share such a class and the fifth is 14 modulo 16.

The statement "three or more such integers share the class 2 or 18" is
false: see `inhomogeneous_three`. The exceptional alternative occurs for
five members as well: see `inhomogeneous_five`. -/
theorem two_classes (u : Fin 5 → ℤ) (pairs : ∀ i j, i<j → IsSquare (u i+u j))
    (two : ∀ i, u i%4=2) :
    ∃ R : ℤ, (R=2 ∨ R=18) ∧
      ((∀ i, u i%32=R) ∨ ∃ e : Fin 5, u e%16=14 ∧ ∀ i, i≠e → u i%32=R) := by
  have unit (i : Fin 5) : u i%4≠0 := by have := two i; omega
  have same {i j : Fin 5} (ne : i≠j) (a : u i%16=2) (b : u j%16=2) :
      u j%32=u i%32 := by
    have s := sq32 (pair5 u pairs ne); omega
  by_cases has : ∃ o, u o%16≠2
  · obtain ⟨o,no⟩:=has
    have ok (i : Fin 5) (ne : i≠o) : u i%16=2 :=
      (regular_pair u pairs unit ne).resolve_right no
    obtain ⟨k,_,ne,_,_,_,_⟩:=others o o
    have base := ok k ne.symm
    refine ⟨u k%32,by omega,Or.inr ⟨o,?_,?_⟩⟩
    · have s := sq32 (pair5 u pairs ne); have t := two o; omega
    · intro i io
      by_cases eq : i=k
      · rw [eq]
      · exact same (Ne.symm eq) base (ok i io)
  · push Not at has
    refine ⟨u 0%32,by have := has 0; omega,Or.inl fun i => ?_⟩
    by_cases eq : i=0
    · rw [eq]
    · exact same (Ne.symm eq) (has 0) (has i)

private theorem sq64 {n : ℤ} (h : IsSquare n) (z : n%16=0) : n%64=0 ∨ n%64=16 := by
  obtain ⟨r,_,e⟩:=h
  rw [←e,Int.mul_emod] at z ⊢
  have hl:=Int.emod_nonneg r (by decide : (64:ℤ)≠0)
  have hu:=Int.emod_lt_of_pos r (by decide : (0:ℤ)<64)
  have transfer : r%16=(r%64)%16 := by omega
  rw [transfer] at z
  interval_cases r%64 <;> norm_num at *

/-- Structure of the exceptional alternative of `two_classes`, for a search:
the exceptional member has a pair sum divisible by 16 with each of the other
four (roots divisible by four), the other four have pair sums 4 modulo 32
(roots 2 modulo 4), and the other four share one class modulo 64. -/
theorem exception_classes (u : Fin 5 → ℤ) (pairs : ∀ i j, i<j → IsSquare (u i+u j))
    {R : ℤ} (choice : R=2 ∨ R=18) {e : Fin 5} (he : u e%16=14)
    (rest : ∀ i, i≠e → u i%32=R) :
    (∀ i, i≠e → (u i+u e)%16=0) ∧ (∀ i j, i≠e → j≠e → (u i+u j)%32=4) ∧
      (∀ i j, i≠e → j≠e → u i%64=u j%64) := by
  have link (i : Fin 5) (ie : i≠e) : (u i+u e)%64=0 ∨ (u i+u e)%64=16 := by
    have r := rest i ie
    exact sq64 (pair5 u pairs ie) (by omega)
  refine ⟨fun i ie => ?_,fun i j ie je => ?_,fun i j ie je => ?_⟩
  · have := rest i ie; omega
  · have := rest i ie; have := rest j je; omega
  · have := rest i ie; have := rest j je; have := link i ie; have := link j je; omega

/-- Three integers, all 2 modulo 4, with pairwise square sums 64, 144 and
196, and with three different residues 6, 26 and 10 modulo 32. -/
theorem inhomogeneous_three :
    IsSquare (6+58) ∧ IsSquare (6+138) ∧ IsSquare (58+138) ∧
      (6:ℤ)%4=2 ∧ (58:ℤ)%4=2 ∧ (138:ℤ)%4=2 ∧
      (6:ℤ)%32=6 ∧ (58:ℤ)%32=26 ∧ (138:ℤ)%32=10 :=
  ⟨⟨8,by decide,by decide⟩,⟨12,by decide,by decide⟩,⟨14,by decide,by decide⟩,
    by decide,by decide,by decide,by decide,by decide,by decide⟩

/-- A five from the ordinary archive, all members 2 modulo 4 and prime to
three, that is not homogeneous: its residues modulo 32 are 18, 18, 30, 18,
18. The exceptional alternative of `two_classes` therefore occurs among
actual fives. -/
theorem inhomogeneous_five :
    IsSquare (334226+515858) ∧ IsSquare (334226+641918) ∧ IsSquare (334226+3835538) ∧
      IsSquare (334226+7629458) ∧ IsSquare (515858+641918) ∧ IsSquare (515858+3835538) ∧
      IsSquare (515858+7629458) ∧ IsSquare (641918+3835538) ∧ IsSquare (641918+7629458) ∧
      IsSquare (3835538+7629458) ∧
      (334226:ℤ)%32=18 ∧ (515858:ℤ)%32=18 ∧ (641918:ℤ)%32=30 ∧ (3835538:ℤ)%32=18 ∧
      (7629458:ℤ)%32=18 ∧
      (334226:ℤ)%3≠0 ∧ (515858:ℤ)%3≠0 ∧ (641918:ℤ)%3≠0 ∧ (3835538:ℤ)%3≠0 ∧
      (7629458:ℤ)%3≠0 :=
  ⟨⟨922,by decide,by decide⟩,⟨988,by decide,by decide⟩,⟨2042,by decide,by decide⟩,
    ⟨2822,by decide,by decide⟩,⟨1076,by decide,by decide⟩,⟨2086,by decide,by decide⟩,
    ⟨2854,by decide,by decide⟩,⟨2116,by decide,by decide⟩,⟨2876,by decide,by decide⟩,
    ⟨3386,by decide,by decide⟩,by decide,by decide,by decide,by decide,by decide,
    by decide,by decide,by decide,by decide,by decide⟩

/-! ### (L3) Division of a whole six by four -/

private theorem even_root {r : ℤ} (z : (r*r)%4=0) : 2*(r/2)=r := by
  have rz : (r*r)%2=0 := by omega
  rw [Int.mul_emod] at rz
  have alt : r%2=0 ∨ r%2=1 := by omega
  rcases alt with a|a <;> rw [a] at rz <;> omega

/-- A square sum of two multiples of four stays a square after division by four. -/
theorem quarter_pair {a b : ℤ} (za : a%4=0) (zb : b%4=0) (sq : IsSquare (a+b)) :
    IsSquare (a/4+b/4) := by
  obtain ⟨r,r0,rr⟩:=sq
  have rs : (r*r)%4=0 := by rw [rr]; omega
  have dr := even_root rs
  refine ⟨r/2,by omega,?_⟩
  have h : 4*(r/2*(r/2))=(2*(r/2))*(2*(r/2)) := by ring
  rw [dr,rr] at h
  omega

/-- (L3) If all six members are divisible by four, the quotients form a six. -/
theorem quarter_six (v : Fin 6 → ℤ) (h : PositiveSix v) (all : ∀ i, v i%4=0) :
    PositiveSix (fun i => v i/4) := by
  refine ⟨fun i => ?_,fun i j ord => ?_,fun i j ord => ?_⟩
  · have := h.1 i; have := all i; show 0<v i/4; omega
  · have := h.2.1 i j ord; have := all i; have := all j; show v i/4<v j/4; omega
  · exact quarter_pair (all i) (all j) (h.2.2 i j ord)

/-! ### The finite hypotheses -/

/-- Every five whose members, multiplied by `q*q`, have their two largest
entries in the shell `(lo, F]` was tested for a sixth positive integer at
any height. Used with `q=3` (members divisible by 9) and with `q=4`
(members divisible by 16). For `F ≤ 45T` these fives lie in the ordinary
archive: see `scaled_sum`; above 45T see `sixteenth_sum` and `ninth_fourth`;
above 58.5T see `sixteenth_fourth` and `ninth_fourth_wide`. -/
def ScaledClear (lo F q : ℤ) : Prop := ∀ (u : Fin 5 → ℤ) (y : ℤ),
  (∀ i, 0<u i) → StrictMono u → (∀ i j, i<j → IsSquare (u i+u j)) →
  lo<q*q*u 3 → q*q*u 4≤F →
  0<y → (∀ i, y≠q*q*u i ∧ IsSquare (y+q*q*u i)) → False

/-- Quarter scale, homogeneous: all five quotients share the class 2 or 18
modulo 32 and are prime to three. -/
def QuarterShellClear (lo F : ℤ) : Prop := ∀ (u : Fin 5 → ℤ) (R y : ℤ),
  (∀ i, 0<u i) → StrictMono u → (∀ i j, i<j → IsSquare (u i+u j)) →
  (R=2 ∨ R=18) → (∀ i, u i%32=R ∧ u i%3≠0) →
  lo<4*u 3 → 4*u 4≤F →
  0<y → (∀ i, y≠4*u i ∧ IsSquare (y+4*u i)) → False

/-- Quarter scale, one exception: four quotients share the class 2 or 18
modulo 32, the quotient at position `e` is 14 modulo 16, and all five are
prime to three. This alternative of `two_classes` occurs among actual fives
(`inhomogeneous_five`), so it is a separate finite hypothesis; see
`exception_classes` for the root classes a search can use. -/
def QuarterExceptionClear (lo F : ℤ) : Prop := ∀ (u : Fin 5 → ℤ) (R y : ℤ) (e : Fin 5),
  (∀ i, 0<u i) → StrictMono u → (∀ i j, i<j → IsSquare (u i+u j)) →
  (R=2 ∨ R=18) → u e%16=14 → (∀ i, i≠e → u i%32=R) → (∀ i, u i%3≠0) →
  lo<4*u 3 → 4*u 4≤F →
  0<y → (∀ i, y≠4*u i ∧ IsSquare (y+4*u i)) → False

/-- Quarter scale without any class distinction: all five quotients are
2 modulo 4 and prime to three. One search of this larger family replaces
both `QuarterShellClear` and `QuarterExceptionClear`. -/
def QuarterTwoClear (lo F : ℤ) : Prop := ∀ (u : Fin 5 → ℤ) (y : ℤ),
  (∀ i, 0<u i) → StrictMono u → (∀ i j, i<j → IsSquare (u i+u j)) →
  (∀ i, u i%4=2 ∧ u i%3≠0) →
  lo<4*u 3 → 4*u 4≤F →
  0<y → (∀ i, y≠4*u i ∧ IsSquare (y+4*u i)) → False

theorem quarter_of_two {lo F : ℤ} (clear : QuarterTwoClear lo F) :
    QuarterShellClear lo F ∧ QuarterExceptionClear lo F := by
  constructor
  · intro u R y pos mono sq choice units lower upper yp ext
    exact clear u y pos mono sq
      (fun i => ⟨by have := (units i).1; omega,(units i).2⟩) lower upper yp ext
  · intro u R y e pos mono sq choice he rest three lower upper yp ext
    refine clear u y pos mono sq (fun i => ⟨?_,three i⟩) lower upper yp ext
    by_cases ie : i=e
    · rw [ie]; omega
    · have := rest i ie; omega

/-- The fives of `ScaledClear` have a four-smallest sum below 20T, so they
are rows of the ordinary archive. -/
theorem scaled_sum {F q : ℤ} (hF : F≤45000000000000) (choice : q=3 ∨ q=4)
    (u : Fin 5 → ℤ) (mono : StrictMono u) (cap : q*q*u 4≤F) :
    u 0+u 1+u 2+u 3<20000000000000 := by
  have a := mono (by decide : (0:Fin 5)<4)
  have b := mono (by decide : (1:Fin 5)<4)
  have c := mono (by decide : (2:Fin 5)<4)
  have d := mono (by decide : (3:Fin 5)<4)
  rcases choice with h|h <;> subst q <;> omega

/-- Up to 80T the sixteenth quotients of `ScaledClear lo F 4` still have a
four-smallest sum below 20T, so they are rows of the ordinary archive. -/
theorem sixteenth_sum {F : ℤ} (hF : F≤80000000000000)
    (u : Fin 5 → ℤ) (mono : StrictMono u) (cap : 4*4*u 4≤F) :
    u 0+u 1+u 2+u 3<20000000000000 := by
  have a := mono (by decide : (0:Fin 5)<4)
  have b := mono (by decide : (1:Fin 5)<4)
  have c := mono (by decide : (2:Fin 5)<4)
  have d := mono (by decide : (3:Fin 5)<4)
  omega

/-- Up to 58.5T the ninth quotients of `ScaledClear lo F 3` have fourth
member below 6.5T. Such a five is a row of the ordinary archive when its
four-smallest sum is below 20T, and otherwise a five of the unrestricted
fourth-member census through 6.5T (the census behind the quarter slabs of
`after_runner_26t`). -/
theorem ninth_fourth {F : ℤ} (hF : F≤58500000000000)
    (u : Fin 5 → ℤ) (mono : StrictMono u) (cap : 3*3*u 4≤F) :
    u 3<6500000000000 ∧ u 4≤6500000000000 := by
  have d := mono (by decide : (3:Fin 5)<4)
  constructor <;> omega

/-- Up to 104T the sixteenth quotients of `ScaledClear lo F 4` have fourth
member below 6.5T. Such a five is a row of the ordinary archive when its
four-smallest sum is below 20T, and otherwise a five of the unrestricted
fourth-member census through 6.5T, exactly as for the ninth scale up to
58.5T. -/
theorem sixteenth_fourth {F : ℤ} (hF : F≤104000000000000)
    (u : Fin 5 → ℤ) (mono : StrictMono u) (cap : 4*4*u 4≤F) :
    u 3<6500000000000 ∧ u 4≤6500000000000 := by
  have d := mono (by decide : (3:Fin 5)<4)
  constructor <;> omega

/-- Up to 104T the ninth quotients of `ScaledClear lo F 3` have fourth member
below 11,555,555,555,555 = ⌊104T/9⌋. Beyond the ordinary archive
(four-smallest sum below 20T) and the census through 6.5T, the remaining
fives have their four smallest members in the unrestricted fourth-member
census of the band (6.5T, 11,555,555,555,555]. -/
theorem ninth_fourth_wide {F : ℤ} (hF : F≤104000000000000)
    (u : Fin 5 → ℤ) (mono : StrictMono u) (cap : 3*3*u 4≤F) :
    u 3<11555555555555 ∧ u 4≤11555555555555 := by
  have d := mono (by decide : (3:Fin 5)<4)
  constructor <;> omega

/-- Up to 104T a quarter quotient five has fourth member below 26T. When it
is homogeneous and its four-smallest sum is at least 20T, its four smallest
members are therefore a four of the regular band censuses through 26T, which
recorded every larger fifth member. -/
theorem quarter_fourth {F : ℤ} (hF : F≤104000000000000)
    (u : Fin 5 → ℤ) (mono : StrictMono u) (cap : 4*u 4≤F) :
    u 3<26000000000000 ∧ u 4≤26000000000000 := by
  have d := mono (by decide : (3:Fin 5)<4)
  constructor <;> omega

/-! ### Reductions -/

private def skip (o : Fin 6) (i : Fin 5) : Fin 6 :=
  if i.val<o.val then i.castSucc else i.succ

private theorem positions (o : Fin 6) (i : Fin 5) :
    skip o i ≠ o ∧ i.castSucc ≤ skip o i ∧ skip o i ≤ i.succ := by revert o i; decide

private theorem increasing (o : Fin 6) : StrictMono (skip o) := by revert o; decide

/-- The two quotient censuses at 26T that follow from the 25T censuses and
the three slabs (the composition used inside `after_runner_26t`). -/
theorem quotients_26t
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true) :
    QuotientTwenty.Clear 26000000000000 2 ∧ QuotientTwenty.Clear 26000000000000 3 := by
  have noNinthTail : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 false := by
    intro u y pos mono sq lower cap sum outside
    have h : (3:ℤ)=2 := outside.1
    omega
  exact ⟨QuotientTwenty.next_quotient (Or.inl rfl) (by decide) quarter a b,
    QuotientTwenty.next_quotient (Or.inr rfl) (by decide) ninth c noNinthTail⟩

/-- Five members divisible by `d*d`, in their original order, as a five of
quotients; the omitted member `v o` is the sixth integer. -/
private theorem quotient_five (v : Fin 6 → ℤ) (six : PositiveSix v) {d F : ℤ}
    (choice : d=2 ∨ d=3) (cap : v 5≤F) (div : FiveDivisible v (d*d)) :
    ∃ (o : Fin 6) (u : Fin 5 → ℤ), (∀ i, 0<u i) ∧ StrictMono u ∧
      (∀ i j, i<j → IsSquare (u i+u j)) ∧ (∀ i, d*d*u i=v (skip o i)) ∧
      (∀ i, i≠o → v i%(d*d)=0) ∧
      (∀ i, v i.castSucc≤d*d*u i) ∧ (∀ i, d*d*u i≤F) ∧ 0<v o ∧
      (∀ i, v o≠d*d*u i ∧ IsSquare (v o+d*d*u i)) := by
  obtain ⟨o,w,yp,_,links,pairs⟩:=archive_branch v six choice cap div
  have a (i : Fin 5) := links (skip o i) (positions o i).1
  have b {i j : Fin 5} (ij : i<j) :=
    pairs _ _ (positions o i).1 (positions o j).1 (increasing o ij)
  have vm : StrictMono v := fun i j ij => six.2.1 i j ij
  refine ⟨o,fun i => w (skip o i),fun i => (a i).1,fun _ _ lt => (b lt).1,
    fun _ _ lt => (b lt).2,fun i => (a i).2.1,fun i ne => ?_,fun i => ?_,
    fun i => (a i).2.2.1,yp,fun i => ⟨(a i).2.2.2.1,(a i).2.2.2.2⟩⟩
  · rw [←(links i ne).2.1]; simp
  · show v i.castSucc≤d*d*w (skip o i)
    rw [(a i).2.1]
    exact vm.monotone (positions o i).2.1

/-! ### The largest member -/

/-- If the finite checks hold up to the ceiling `F ≤ 104T`, the largest
member of every six exceeds `F`. The first eight hypotheses are those of
`RegularFive.after_runner_26t`. The ceiling is used once, for a six wholly
divisible by four. -/
theorem largest_gt {F : ℤ} (hF : F≤104000000000000)
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 F)
    (quarterShell : QuarterShellClear 26000000000000 F)
    (quarterException : QuarterExceptionClear 26000000000000 F)
    (sixteenth : ScaledClear 26000000000000 F 4)
    (ninthShell : ScaledClear 26000000000000 F 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : F<v 5 := by
  by_contra! bounded
  have vm : StrictMono v := fun i j ij => six.2.1 i j ij
  have sum := ordinaryAll v six
  obtain ⟨q2,q3⟩ := quotients_26t quarter ninth a b c
  have regular : RegularFive.Clear 26000000000000 := RegularFive.join prior band
  by_cases three : ∃ i, v i%3=0
  · -- A member divisible by three: the ninth quotients.
    obtain ⟨k,z⟩:=three
    obtain ⟨o,u,pos,mono,sq,_,_,low,high,yp,ext⟩ :=
      quotient_five (d:=3) v six (Or.inr rfl) bounded (nine_of_one v six z)
    by_cases small : 3*3*u 3≤26000000000000
    · refine q3 u (v o) pos mono sq small ?_ yp ext
      have l0 : v 0≤3*3*u 0 := low 0
      have l1 : v 1≤3*3*u 1 := low 1
      have l2 : v 2≤3*3*u 2 := low 2
      have l3 : v 3≤3*3*u 3 := low 3
      linarith only [l0,l1,l2,l3,sum]
    · exact ninthShell u (v o) pos mono sq (lt_of_not_ge small) (high 4) yp ext
  · push Not at three
    by_cases fours : ∃ i, v i%4=0
    · -- A member divisible by four: the quarter quotients.
      obtain ⟨k,z⟩:=fours
      obtain ⟨o,u,pos,mono,sq,eq,div,low,high,yp,ext⟩ :=
        quotient_five (d:=2) v six (Or.inl rfl) bounded (four_of_one v six z)
      have large : 26000000000000<4*u 3 := by
        by_contra! small
        refine q2 u (v o) pos mono sq (by omega) ?_ yp ext
        have l0 : v 0≤2*2*u 0 := low 0
        have l1 : v 1≤2*2*u 1 := low 1
        have l2 : v 2≤2*2*u 2 := low 2
        have l3 : v 3≤2*2*u 3 := low 3
        linarith only [l0,l1,l2,l3,sum]
      by_cases whole : v o%4=0
      · -- All six are divisible by four: divide the whole six.
        have all (i : Fin 6) : v i%4=0 := by
          by_cases io : i=o
          · rw [io]; exact whole
          · exact div i io
        have six4 := quarter_six v six all
        have runner : 26000000000000<v 4/4 :=
          (RegularFive.after_runner_26t _ six4 (ordinaryAll _ six4)
            quarter ninth a b c prior band).1
        have top := vm (by decide : (4:Fin 6)<5)
        have z4 := all 4
        omega
      · have high4 (i : Fin 5) : 4*u i≤F := by have := high i; omega
        have ext4 (i : Fin 5) : v o≠4*u i ∧ IsSquare (v o+4*u i) := by
          have e : 2*2*u i=4*u i := by ring
          rw [←e]; exact ext i
        rcases quarter_parity u (v o) sq whole (fun i => (ext4 i).2) with two|zero
        · -- All quotients are 2 modulo 4.
          have n3 (i : Fin 5) : u i%3≠0 := by
            have h := three (skip o i); have e := eq i; omega
          obtain ⟨R,choice,hom|⟨e,he,rest⟩⟩:=two_classes u sq two
          · exact quarterShell u R (v o) pos mono sq choice (fun i => ⟨hom i,n3 i⟩)
              large (high4 4) yp ext4
          · exact quarterException u R (v o) e pos mono sq choice he rest n3
              large (high4 4) yp ext4
        · -- All quotients are divisible by four: members divisible by sixteen.
          let t (i : Fin 5) := u i/4
          have e (i : Fin 5) : 4*t i=u i := by
            have := zero i; show 4*(u i/4)=u i; omega
          have ee (i : Fin 5) : 4*4*t i=4*u i := by have := e i; omega
          refine sixteenth t (v o) (fun i => ?_) (fun i j lt => ?_) (fun i j lt => ?_)
            ?_ ?_ yp (fun i => ?_)
          · have := pos i; have := e i; omega
          · have := mono lt; have := e i; have := e j; omega
          · exact quarter_pair (zero i) (zero j) (sq i j lt)
          · rw [ee]; exact large
          · rw [ee]; exact high4 4
          · rw [ee]; exact ext4 i
    · -- No member divisible by three or four: five homogeneous members.
      push Not at fours
      obtain ⟨o,R,choice,hom⟩:=RegularFive.homogeneous v six fours
      let u (i : Fin 5) := v (skip o i)
      have pos (i : Fin 5) : 0<u i := six.1 _
      have mono : StrictMono u := vm.comp (increasing o)
      have pairs (i j : Fin 5) (lt : i<j) : IsSquare (u i+u j) :=
        six.2.2 _ _ (increasing o lt)
      have units (i : Fin 5) : u i%32=R ∧ u i%3≠0 :=
        ⟨hom _ (positions o i).1,three _⟩
      have total : 20000000000000≤u 0+u 1+u 2+u 3 := by
        have lower (i : Fin 5) : v i.castSucc≤u i := vm.monotone (positions o i).2.1
        have l0 : v 0≤u 0 := lower 0
        have l1 : v 1≤u 1 := lower 1
        have l2 : v 2≤u 2 := lower 2
        have l3 : v 3≤u 3 := lower 3
        omega
      have ext (i : Fin 5) : v o≠u i ∧ IsSquare (v o+u i) := by
        have ne := (positions o i).1.symm
        refine ⟨fun eq => ne (vm.injective eq),?_⟩
        by_cases lt : o<skip o i
        · exact six.2.2 _ _ lt
        · simpa only [add_comm] using six.2.2 (skip o i) o (by omega)
      by_cases small : u 3≤26000000000000
      · exact regular u R (v o) pos mono pairs choice units small total (six.1 o) ext
      · have top : u 4≤v 5 := vm.monotone (positions o 4).2.2
        exact shell u R (v o) pos mono pairs choice units (lt_of_not_ge small)
          (top.trans bounded) total (six.1 o) ext

/-- The same bound with one search of all quarter quotients that are
2 modulo 4 in place of the two class-restricted searches. -/
theorem largest_gt_of_two {F : ℤ} (hF : F≤104000000000000)
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 F)
    (quarterTwo : QuarterTwoClear 26000000000000 F)
    (sixteenth : ScaledClear 26000000000000 F 4)
    (ninthShell : ScaledClear 26000000000000 F 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : F<v 5 :=
  largest_gt hF ordinaryAll quarter ninth a b c prior band shell
    (quarter_of_two quarterTwo).1 (quarter_of_two quarterTwo).2 sixteenth ninthShell v six

/-! ### The quarter branch from an unrestricted census

The unrestricted fourth-member census that produced the two quarter slabs
of `after_runner_26t` can be continued instead of the class-restricted
quarter searches. It then covers the whole quarter branch. -/

/-- Quarter slabs without a ceiling on `D`: the ordinary archive and the
unrestricted census of fives with fourth member at most `D` clear every
quarter quotient up to `4*D`. -/
theorem quarter_slabs {lo D : ℤ} (old : QuotientTwenty.Clear lo 2)
    (ordinary : QuotientTwenty.SlabClear lo 2 D true)
    (tail : QuotientTwenty.SlabClear lo 2 D false) : QuotientTwenty.Clear (4*D) 2 := by
  intro u y pos mono sq cap sum yp ext
  by_cases prior : 2*2*u 3≤lo
  · exact old u y pos mono sq prior sum yp ext
  · by_cases inside : u 0+u 1+u 2+u 3<20000000000000
    · exact ordinary u y pos mono sq (lt_of_not_ge prior) cap sum inside yp ext
    · have outside : (2:ℤ)=2 ∧ u 3≤D ∧ 20000000000000≤u 0+u 1+u 2+u 3 :=
        ⟨rfl,by omega,by omega⟩
      exact tail u y pos mono sq (lt_of_not_ge prior) cap sum outside yp ext

/-- A quarter census at all heights up to `F` implies every quarter
hypothesis of `largest_gt`. -/
theorem quarter_of_census {lo F : ℤ} (floor : 20000000000000≤lo)
    (clear : QuotientTwenty.Clear F 2) : QuarterTwoClear lo F ∧ ScaledClear lo F 4 := by
  constructor
  · intro u y pos mono sq _ lower upper yp ext
    have top := mono (by decide : (3:Fin 5)<4)
    have p0 := pos 0; have p1 := pos 1; have p2 := pos 2
    refine clear u y pos mono sq (by omega) (by omega) yp (fun i => ?_)
    have e : 2*2*u i=4*u i := by ring
    rw [e]; exact ext i
  · intro u y pos mono sq lower upper yp ext
    have top := mono (by decide : (3:Fin 5)<4)
    have p0 := pos 0; have p1 := pos 1; have p2 := pos 2
    refine clear (fun i => 4*u i) y (fun i => ?_) (fun i j lt => ?_) (fun i j lt => ?_)
      ?_ ?_ yp (fun i => ?_)
    · have := pos i; show 0<4*u i; omega
    · have := mono lt; show 4*u i<4*u j; omega
    · obtain ⟨r,r0,rr⟩:=sq i j lt
      refine ⟨2*r,by omega,?_⟩
      show 2*r*(2*r)=4*u i+4*u j
      have h : 2*r*(2*r)=4*(r*r) := by ring
      rw [h,rr]; ring
    · show 2*2*(4*u 3)≤F; omega
    · show 20000000000000≤2*2*(4*u 0+4*u 1+4*u 2+4*u 3); omega
    · have e : 2*2*(4*u i)=4*4*u i := by ring
      show y≠2*2*(4*u i) ∧ IsSquare (y+2*2*(4*u i))
      rw [e]; exact ext i

/-- The bound with an all-height quarter census up to `F` in place of the
three quarter hypotheses of `largest_gt`. -/
theorem largest_gt_of_census {F : ℤ} (hF : F≤104000000000000)
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 F)
    (quarterAll : QuotientTwenty.Clear F 2)
    (ninthShell : ScaledClear 26000000000000 F 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : F<v 5 :=
  largest_gt_of_two hF ordinaryAll quarter ninth a b c prior band shell
    (quarter_of_census (by decide) quarterAll).1
    (quarter_of_census (by decide) quarterAll).2 ninthShell v six

/-! ### Fixed ceilings -/

theorem largest_gt_28T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 28000000000000)
    (quarterShell : QuarterShellClear 26000000000000 28000000000000)
    (quarterException : QuarterExceptionClear 26000000000000 28000000000000)
    (sixteenth : ScaledClear 26000000000000 28000000000000 4)
    (ninthShell : ScaledClear 26000000000000 28000000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 28000000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

theorem largest_gt_30T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 30000000000000)
    (quarterShell : QuarterShellClear 26000000000000 30000000000000)
    (quarterException : QuarterExceptionClear 26000000000000 30000000000000)
    (sixteenth : ScaledClear 26000000000000 30000000000000 4)
    (ninthShell : ScaledClear 26000000000000 30000000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 30000000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

theorem largest_gt_31T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 31000000000000)
    (quarterShell : QuarterShellClear 26000000000000 31000000000000)
    (quarterException : QuarterExceptionClear 26000000000000 31000000000000)
    (sixteenth : ScaledClear 26000000000000 31000000000000 4)
    (ninthShell : ScaledClear 26000000000000 31000000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 31000000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

theorem largest_gt_32T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 32000000000000)
    (quarterShell : QuarterShellClear 26000000000000 32000000000000)
    (quarterException : QuarterExceptionClear 26000000000000 32000000000000)
    (sixteenth : ScaledClear 26000000000000 32000000000000 4)
    (ninthShell : ScaledClear 26000000000000 32000000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 32000000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

theorem largest_gt_33T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 33000000000000)
    (quarterShell : QuarterShellClear 26000000000000 33000000000000)
    (quarterException : QuarterExceptionClear 26000000000000 33000000000000)
    (sixteenth : ScaledClear 26000000000000 33000000000000 4)
    (ninthShell : ScaledClear 26000000000000 33000000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 33000000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

theorem largest_gt_34T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 34000000000000)
    (quarterShell : QuarterShellClear 26000000000000 34000000000000)
    (quarterException : QuarterExceptionClear 26000000000000 34000000000000)
    (sixteenth : ScaledClear 26000000000000 34000000000000 4)
    (ninthShell : ScaledClear 26000000000000 34000000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 34000000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

theorem largest_gt_35T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 35000000000000)
    (quarterShell : QuarterShellClear 26000000000000 35000000000000)
    (quarterException : QuarterExceptionClear 26000000000000 35000000000000)
    (sixteenth : ScaledClear 26000000000000 35000000000000 4)
    (ninthShell : ScaledClear 26000000000000 35000000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 35000000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

theorem largest_gt_40T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 40000000000000)
    (quarterShell : QuarterShellClear 26000000000000 40000000000000)
    (quarterException : QuarterExceptionClear 26000000000000 40000000000000)
    (sixteenth : ScaledClear 26000000000000 40000000000000 4)
    (ninthShell : ScaledClear 26000000000000 40000000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 40000000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

theorem largest_gt_45T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 45000000000000)
    (quarterShell : QuarterShellClear 26000000000000 45000000000000)
    (quarterException : QuarterExceptionClear 26000000000000 45000000000000)
    (sixteenth : ScaledClear 26000000000000 45000000000000 4)
    (ninthShell : ScaledClear 26000000000000 45000000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 45000000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

theorem largest_gt_50T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 50000000000000)
    (quarterShell : QuarterShellClear 26000000000000 50000000000000)
    (quarterException : QuarterExceptionClear 26000000000000 50000000000000)
    (sixteenth : ScaledClear 26000000000000 50000000000000 4)
    (ninthShell : ScaledClear 26000000000000 50000000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 50000000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

theorem largest_gt_55T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 55000000000000)
    (quarterShell : QuarterShellClear 26000000000000 55000000000000)
    (quarterException : QuarterExceptionClear 26000000000000 55000000000000)
    (sixteenth : ScaledClear 26000000000000 55000000000000 4)
    (ninthShell : ScaledClear 26000000000000 55000000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 55000000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

theorem largest_gt_58T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 58000000000000)
    (quarterShell : QuarterShellClear 26000000000000 58000000000000)
    (quarterException : QuarterExceptionClear 26000000000000 58000000000000)
    (sixteenth : ScaledClear 26000000000000 58000000000000 4)
    (ninthShell : ScaledClear 26000000000000 58000000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 58000000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

theorem largest_gt_58_5T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 58500000000000)
    (quarterShell : QuarterShellClear 26000000000000 58500000000000)
    (quarterException : QuarterExceptionClear 26000000000000 58500000000000)
    (sixteenth : ScaledClear 26000000000000 58500000000000 4)
    (ninthShell : ScaledClear 26000000000000 58500000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 58500000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

theorem largest_gt_60T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 60000000000000)
    (quarterShell : QuarterShellClear 26000000000000 60000000000000)
    (quarterException : QuarterExceptionClear 26000000000000 60000000000000)
    (sixteenth : ScaledClear 26000000000000 60000000000000 4)
    (ninthShell : ScaledClear 26000000000000 60000000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 60000000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

theorem largest_gt_70T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 70000000000000)
    (quarterShell : QuarterShellClear 26000000000000 70000000000000)
    (quarterException : QuarterExceptionClear 26000000000000 70000000000000)
    (sixteenth : ScaledClear 26000000000000 70000000000000 4)
    (ninthShell : ScaledClear 26000000000000 70000000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 70000000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

theorem largest_gt_80T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 80000000000000)
    (quarterShell : QuarterShellClear 26000000000000 80000000000000)
    (quarterException : QuarterExceptionClear 26000000000000 80000000000000)
    (sixteenth : ScaledClear 26000000000000 80000000000000 4)
    (ninthShell : ScaledClear 26000000000000 80000000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 80000000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

theorem largest_gt_104T
    (ordinaryAll : ∀ w : Fin 6 → ℤ, PositiveSix w → 20000000000000≤w 0+w 1+w 2+w 3)
    (quarter : QuotientTwenty.Clear 25000000000000 2)
    (ninth : QuotientTwenty.Clear 25000000000000 3)
    (a : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 true)
    (b : QuotientTwenty.SlabClear 25000000000000 2 6500000000000 false)
    (c : QuotientTwenty.SlabClear 25000000000000 3 6500000000000 true)
    (prior : RegularFive.Clear 25000000000000)
    (band : RegularFive.BandClear 25000000000000 26000000000000)
    (shell : RegularFive.ShellClear 26000000000000 104000000000000)
    (quarterShell : QuarterShellClear 26000000000000 104000000000000)
    (quarterException : QuarterExceptionClear 26000000000000 104000000000000)
    (sixteenth : ScaledClear 26000000000000 104000000000000 4)
    (ninthShell : ScaledClear 26000000000000 104000000000000 3)
    (v : Fin 6 → ℤ) (six : PositiveSix v) : 104000000000000<v 5 :=
  largest_gt (by decide) ordinaryAll quarter ninth a b c prior band shell
    quarterShell quarterException sixteenth ninthShell v six

/-! ### Pruning rules of the shell search

A shell search enumerates a base of four members: two of the three smallest
members of a five together with its two largest members. -/

private theorem sq3 {n : ℤ} (h : IsSquare n) : n%3=0 ∨ n%3=1 := by
  obtain ⟨r,_,e⟩:=h
  rw [←e,Int.mul_emod]
  have hl:=Int.emod_nonneg r (by decide : (3:ℤ)≠0)
  have hu:=Int.emod_lt_of_pos r (by decide : (0:ℤ)<3)
  interval_cases r%3 <;> decide

/-- Among five integers with pairwise square sums, none a multiple of three,
at most one is 1 modulo 3: if one member is, every other member is 2 modulo 3.
Hence two of the three smallest members are 2 modulo 3; their sum is 1 modulo
3 and no square root of it is a multiple of three. -/
theorem base_mod_three (u : Fin 5 → ℤ) (pairs : ∀ i j, i<j → IsSquare (u i+u j))
    (three : ∀ i, u i%3≠0) :
    (∀ i j, i≠j → u i%3=1 → u j%3=2) ∧
      ∃ i j : Fin 5, i<j ∧ j<3 ∧ u i%3=2 ∧ u j%3=2 ∧ (u i+u j)%3=1 ∧
        ∀ r : ℤ, r*r=u i+u j → r%3≠0 := by
  have one {i j : Fin 5} (ne : i≠j) (hi : u i%3=1) : u j%3=2 := by
    have s := sq3 (pair5 u pairs ne); have := three j; omega
  have root {i j : Fin 5} (a : u i%3=2) (b : u j%3=2) :
      (u i+u j)%3=1 ∧ ∀ r : ℤ, r*r=u i+u j → r%3≠0 := by
    have s : (u i+u j)%3=1 := by omega
    refine ⟨s,fun r rr r0 => ?_⟩
    have d : (3:ℤ)∣r*r :=
      Int.dvd_trans (Int.dvd_of_emod_eq_zero r0) (Int.dvd_mul_right r r)
    rw [rr] at d
    omega
  refine ⟨fun i j ne hi => one ne hi,?_⟩
  have t0 := three 0
  by_cases a : u 0%3=2
  · by_cases b : u 1%3=2
    · exact ⟨0,1,by decide,by decide,a,b,root a b⟩
    · have t1 := three 1
      have c : u 2%3=2 := one (by decide : (1:Fin 5)≠2) (by omega)
      exact ⟨0,2,by decide,by decide,a,c,root a c⟩
  · have h0 : u 0%3=1 := by omega
    have b : u 1%3=2 := one (by decide : (0:Fin 5)≠1) h0
    have c : u 2%3=2 := one (by decide : (0:Fin 5)≠2) h0
    exact ⟨1,2,by decide,by decide,b,c,root b c⟩

/-- Window of the base sums. If the two largest members of an increasing
positive five satisfy `E<u 3`, `G<u 4` and `u 4≤F`, every base made of two
of the three smallest members and the two largest has a sum strictly between
`E+G` and `4*F`. -/
theorem base_sum {E G F : ℤ} (u : Fin 5 → ℤ) (pos : ∀ i, 0<u i) (mono : StrictMono u)
    (lower : E<u 3) (second : G<u 4) (upper : u 4≤F) {i j : Fin 5} (ij : i<j)
    (j3 : j<3) : E+G<u i+u j+u 3+u 4 ∧ u i+u j+u 3+u 4<4*F := by
  have p := pos i
  have q := pos j
  have a := mono ij
  have b := mono j3
  have c := mono (by decide : (3:Fin 5)<4)
  constructor <;> omega

/-- Sums in the exceptional alternative of `two_classes` (four members in the
class `R`, 2 or 18 modulo 32, and the member at position `e` 14 modulo 16):
two regular members sum to 4 modulo 32, a regular member and the exceptional
one sum to 0 modulo 16, and every sum of three regular members and the
exceptional one is 4 modulo 16. -/
theorem exception_sums (u : Fin 5 → ℤ) {R : ℤ} (choice : R=2 ∨ R=18) {e : Fin 5}
    (he : u e%16=14) (rest : ∀ i, i≠e → u i%32=R) :
    (∀ i j, i≠e → j≠e → (u i+u j)%32=4) ∧ (∀ i, i≠e → (u i+u e)%16=0) ∧
      (∀ i j k, i≠e → j≠e → k≠e → (u i+u j+u k+u e)%16=4) := by
  refine ⟨fun i j ie je => ?_,fun i ie => ?_,fun i j k ie je ke => ?_⟩
  · have := rest i ie; have := rest j je; omega
  · have := rest i ie; omega
  · have := rest i ie; have := rest j je; have := rest k ke; omega

end PairwiseSquares.ShellLargest
