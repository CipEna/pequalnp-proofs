import PEqualNP.Defs
namespace Cached8101.Cross
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000
/-- Three pure groups, with one possible owner group. A pure label held
by two fringe vertices needs distinct backup partners for every one of its
backup clients if at most one fringe-fringe incidence is available. -/
theorem spareArithmetic {a b c e h i j v w y t r s: Nat}
    ( A: a ≤ 3) ( B: b ≤ 3) ( C: c ≤ 3) ( E: e ≤ 3) ( S: a+b+c+e=8)
    ( ha: a ≤ h) ( hb: b ≤ i) ( hc: c ≤ j) ( sumH: 8 ≤ h+i+j) ( sumV: 2 ≤ v+w+y)
    ( sumT: 8 ≤ t+r+s) ( th: t ≤ h) ( ri: r ≤ i) ( sj: s ≤ j)
    ( v2: 2 ≤ v → t ≤ 2) ( w2: 2 ≤ w → r ≤ 2) ( y2: 2 ≤ y → s ≤ 2)
    ( en: a*( h-1)+b*( i-1)+c*( j-1)+e*( e-1) ≤ 12)
    ( fr: a*v+b*w+c*y ≤ 2):  False:=by
  have eq: e=8-( a+b+c):=by omega
  subst e
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num at E <;> norm_num at S <;> norm_num at en <;> norm_num at fr <;> omega
end Cached8101.Cross
#print axioms Cached8101.Cross.spareArithmetic
