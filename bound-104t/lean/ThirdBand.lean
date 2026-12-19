import RegularBand

namespace PairwiseSquares.ThirdBand

/-- Every four-smallest sum in a disjoint fourth-member band is between
the ordinary frontier and the exclusive upper sum endpoint. -/
theorem sum_cap (v : Fin 6 → ℤ) (six : PositiveSix v) {cap : ℤ} (h : v 3≤cap) :
    v 0+v 1+v 2+v 3<4*cap-5 := by
  have ab:=six.2.1 0 1 (by decide)
  have bc:=six.2.1 1 2 (by decide)
  have cd:=six.2.1 2 3 (by decide)
  omega

def Clear (lo hi floor past : ℤ) := ∀ (v : Fin 6 → ℤ), PositiveSix v →
  lo<v 3 → v 3≤hi → floor≤v 0+v 1+v 2+v 3 → v 0+v 1+v 2+v 3<past → False

theorem after_prefix {lo hi floor past cap : ℤ} (v : Fin 6 → ℤ) (six : PositiveSix v)
    (prior : lo<v 3) (ordinary : floor≤v 0+v 1+v 2+v 3)
    (clear : Clear lo hi floor past) (within : cap≤hi) (endpoints : 4*cap-5≤past) :
    cap<v 3 := by
  by_contra! bounded
  exact clear v six prior (bounded.trans within) ordinary ((sum_cap v six bounded).trans_le endpoints)

end PairwiseSquares.ThirdBand
