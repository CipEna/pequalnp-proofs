import PEqualNP.Research.L_meta_8101.L_meta_8101_P7EvenCrossings
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 650000
/-- For a set of n points of this order-four plane, the number of
odd-degree lines is congruent to n modulo two interpreted as 0 or 1
modulo four. The proof uses both incidence moments. -/
theorem oddWeight {A : Finset V} {c} (ap : A⊆sameColor c) :
    ((sameColor (!c)).filter (fun y => Odd (degree A y))).card%4=A.card%2 := by
  classical
  let B:=sameColor (!c)
  let charge (d : Nat) := (2*d.choose 2+d%2-d)/4
  have ident : ∀d : Fin 6, 2*d.val.choose 2+(if Odd d.val then 1 else 0)=d.val+4*charge d.val := by decide
  have per (y : V) (_ : y∈B) := ident ⟨degree A y,Nat.lt_succ_of_le (maxDegree A y)⟩
  have sum := Finset.sum_congr rfl per
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.card_filter] at sum
  change 2*pairSum A B+(B.filter (fun y => Odd (degree A y))).card=edges A B+4*_ at sum
  have p : pairSum A B=A.card.choose 2 := totalPairs ap
  have e : edges A B=5*A.card := total ap
  have limit := Finset.card_le_card ap
  rw [show (sameColor c).card=21 from (by decide : ∀d,(sameColor d).card=21) c] at limit
  have table : ∀n : Fin 22,(2*n.val.choose 2+n.val%2)%4=(5*n.val)%4 := by decide
  have z := table ⟨A.card,by omega⟩
  change (2*A.card.choose 2+A.card%2)%4=(5*A.card)%4 at z
  change (B.filter (fun y => Odd (degree A y))).card%4=A.card%2
  rw [p,e] at sum
  omega

theorem eightEvenLines {A : Finset V} {c} (ap : A⊆sameColor c) (odd : Odd A.card) :
    (evenLines A c).card%4=0 ∧ (evenLines A c=∅ ∨ 8≤(evenLines A c).card) := by
  classical
  let B:=sameColor (!c)
  have part := Finset.card_filter_add_card_filter_not (s:=B) (fun y => Even (degree A y))
  simp only [Nat.not_even_iff_odd] at part
  change (evenLines A c).card+(B.filter (fun y => Odd (degree A y))).card=B.card at part
  have size : B.card=21 := (by decide : ∀d,(sameColor d).card=21) _
  have z := oddWeight ap
  change (B.filter (fun y => Odd (degree A y))).card%4=A.card%2 at z
  obtain ⟨m,hm⟩ := odd
  have four : (evenLines A c).card%4=0 := by omega
  refine ⟨four,?_⟩
  rcases evenLineGap ap ⟨m,hm⟩ with h|h
  · exact .inl h
  · exact .inr (by omega)

def exceptions (A : Finset V) (c : Bool) := (sameColor (!c)).filter fun y => degree A y%2≠A.card%2

/-- Uniform form. For an even-sized set its odd-degree lines are the
even-degree lines of its odd complement, because each line has five points. -/
theorem exceptionGap {A : Finset V} {c} (ap : A⊆sameColor c) :
    (exceptions A c).card%4=0 ∧ (exceptions A c=∅ ∨ 8≤(exceptions A c).card) := by
  classical
  by_cases odd : Odd A.card
  · have same : exceptions A c=evenLines A c := by
      ext y; simp only [exceptions,evenLines,Finset.mem_filter]
      have n := Nat.odd_iff.mp odd
      constructor
      · rintro ⟨ym,h⟩; exact ⟨ym,Nat.even_iff.mpr (by omega)⟩
      · rintro ⟨ym,h⟩; exact ⟨ym,by have z := Nat.even_iff.mp h; omega⟩
    rw [same]; exact eightEvenLines ap odd
  · let R:=sameColor c \ A
    have rs : R.card+A.card=21 := (Finset.card_sdiff_add_card_eq_card ap).trans ((by decide : ∀d,(sameColor d).card=21) _)
    have even := Nat.not_odd_iff_even.mp odd
    have ea := Nat.even_iff.mp even
    have ro : Odd R.card := Nat.odd_iff.mpr (by omega)
    have comp (y) (ym : y∈sameColor (!c)) : degree R y+degree A y=5 := by
      have outside : near y⊆sameColor c := by
        intro p py
        have opp := boolOpposite (colorsDiffer (near_mem.mp py))
        exact mem_sameColor.mpr (by simpa only [mem_sameColor.mp ym,Bool.not_not] using opp)
      have sub : near y ∩ A⊆near y := Finset.inter_subset_left
      have eq : near y ∩ R=near y \ (near y ∩ A) := by
        ext x; simp only [R,Finset.mem_inter,Finset.mem_sdiff]
        constructor
        · rintro ⟨xy,_,na⟩; exact ⟨xy,fun h => na h.2⟩
        · rintro ⟨xy,notBoth⟩; exact ⟨xy,outside xy,fun xa => notBoth ⟨xy,xa⟩⟩
      have h := Finset.card_sdiff_add_card_eq_card sub
      rw [←eq,intersections,intersections,nearFive] at h
      exact h
    have same : exceptions A c=evenLines R c := by
      ext y; simp only [exceptions,evenLines,Finset.mem_filter]
      constructor
      · rintro ⟨ym,h⟩; exact ⟨ym,Nat.even_iff.mpr (by have z := comp y ym; omega)⟩
      · rintro ⟨ym,h⟩; exact ⟨ym,by have z := comp y ym; have x := Nat.even_iff.mp h; omega⟩
    rw [same]; exact eightEvenLines (show R⊆sameColor c from Finset.sdiff_subset) ro
end Cached8101.Cross
#print axioms Cached8101.Cross.exceptionGap

