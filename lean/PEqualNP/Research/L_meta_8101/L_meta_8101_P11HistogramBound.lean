import PEqualNP.Research.L_meta_8101.L_meta_8101_P11HistogramData
namespace Cached8101.Cross.Density
set_option maxHeartbeats 1100000
def histRow (n e h2 h3 h4 h5 : Nat) : Hist :=
  let h1:=e-(2*h2+3*h3+4*h4+5*h5)
  ⟨n-(h1+h2+h3+h4+h5),h1,h2,h3,h4,h5⟩
def enumerate (n e : Nat) : List Hist :=
  (List.range (e/5+1)).flatMap fun d5 =>
    (List.range ((e-5*d5)/4+1)).flatMap fun d4 =>
      (List.range ((e-5*d5-4*d4)/3+1)).flatMap fun d3 =>
        ((List.range ((e-5*d5-4*d4-3*d3)/2+1)).map fun d2 => histRow n e d2 d3 d4 d5).filter fun h => h.count=n
theorem listed {h : Hist} {n e} (count : h.count=n) (mass : h.mass=e) : h∈enumerate n e:=by
  cases h with | mk a b c d f g =>
    change a+b+c+d+f+g=n at count
    change b+2*c+3*d+4*f+5*g=e at mass
    unfold enumerate
    refine List.mem_flatMap.mpr ⟨g,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_flatMap.mpr ⟨f,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_flatMap.mpr ⟨d,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c,List.mem_range.mpr (by omega),?_⟩,decide_eq_true count⟩
    simp only [histRow]; congr 1 <;> omega
def Tested (a b e t : Nat) : Prop :=
  ((enumerate b e).all fun h => decide (h.tail≤t) ||
    (enumerate (21-b) (5*a-e)).all fun g =>
      decide (h.pairs+g.pairs≠a.choose 2 ∨ ¬AllowedWeight (h.parity a+g.parity a)))=true
instance (a b e t) : Decidable (Tested a b e t):=by unfold Tested; infer_instance
theorem tailBound {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c)) {t}
    (tested : Tested A.card B.card (edges A B) t) : excess A B 2≤t:=by
  let Y:=sameColor (!c) \ B
  have eq:=equations A B; have eq':=equations A Y
  have ep : edges A Y+edges A B=5*A.card:=(Finset.sum_sdiff bp).trans (total ap)
  have pp : pairSum A Y+pairSum A B=A.card.choose 2:=(Finset.sum_sdiff bp).trans (totalPairs ap)
  have sz : Y.card+B.card=21:=(Finset.card_sdiff_add_card_eq_card bp).trans ((by decide : ∀d,(sameColor d).card=21) _)
  have xs:=listed eq.1 eq.2.1
  have ys:=listed (eq'.1.trans (show Y.card=21-B.card by omega)) (eq'.2.1.trans (show edges A Y=5*A.card-edges A B by omega))
  have check:=(List.all_eq_true.mp tested) _ xs
  rcases Bool.or_eq_true_iff.mp check with ok|all
  · exact (realTail A B) ▸ of_decide_eq_true ok
  · have bad:=of_decide_eq_true ((List.all_eq_true.mp all) _ ys)
    rcases bad with no|no
    · exact False.elim (no (by rw [eq.2.2,eq'.2.2,Nat.add_comm,pp]))
    · exact False.elim (no (paritySplit ap bp))
end Cached8101.Cross.Density
#print axioms Cached8101.Cross.Density.tailBound
