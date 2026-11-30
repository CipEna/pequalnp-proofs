import PEqualNP.Research.L_meta_8101.L_meta_8101_P16OccupiedDegrees
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7EvenCrossings
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7PlaneCode
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 1500000
theorem elevenDegrees {A B:Finset V} {c} (ap:A⊆sameColor c) (bp:B⊆sameColor (!c))
    (a:A.card=9) (b:B.card=11) (e:edges A B=15):
    (∀y∈B,degree A y≤3) ∧ (∀x∈A,degree B x≤3) ∧
    (depth A B 3).card≤2 ∧ (depth B A 3).card≤1 ∧
    ((∀y∈B,degree A y≤2) ∨ ((depth A B 2).card=2 ∧ ∀y∈B,degree A y=1 ∨ degree A y=3)):=by
  classical
  have cap (D J:Finset V) {d:Bool} (ds:D⊆sameColor d) (js:J⊆sameColor (!d))
      (le:∀i:Fin 6,admissibleDegree D.card J.card (edges D J) i=true → i.val≤3):
      ∀y∈J,degree D y≤3:=fun y ym=>le ⟨_,Nat.lt_succ_of_le (maxDegree D y)⟩ (selectedDegree ds js ym)
  have lc:=cap A B ap bp (by rw [a,b,e];decide)
  have rc:=cap B A bp (by simpa only [Bool.not_not] using ap) (by rw [b,a,symmetric B A,e];decide)
  have depthEq (D J:Finset V) (cap':∀q∈J,degree D q≤3):depth D J 3=J.filter (fun q=>degree D q=3):=by
    ext q;simp only [depth,Finset.mem_filter];constructor <;> rintro ⟨v,w⟩ <;> exact ⟨v,by have :=cap' q v;omega⟩
  have dl:(depth A B 3).card=frequency A B 3:=congrArg Finset.card (depthEq A B lc)
  have dr:(depth B A 3).card=frequency B A 3:=congrArg Finset.card (depthEq B A rc)
  have ls:=histEquations A B;have rs:=histEquations B A;dsimp only at ls rs
  have reserve:=(momentReserve ap bp).1
  have res':=(momentReserve bp (by simpa only [Bool.not_not] using ap)).2
  rw [b,e] at ls;rw [a,b,e] at reserve;rw [a,symmetric B A,e] at rs;rw [b,a,symmetric B A,e] at res'
  change 90+pairSum A B≤96 at reserve
  change 165+pairSum B A≤172 at res'
  refine ⟨lc,rc,by omega,by omega,?_⟩
  by_cases empty:frequency A B 3=0
  · left;intro y ym;have h:=lc y ym;by_contra! more
    have pos:0<frequency A B 3:=Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨ym,by omega⟩⟩
    omega
  right
  let U:=sameColor (!c) \ B
  have us:U.card+B.card=21:=(Finset.card_sdiff_add_card_eq_card bp).trans ((by decide : ∀d,(sameColor d).card=21) _)
  have ue:edges A U+edges A B=5*A.card:=(Finset.sum_sdiff bp).trans (total ap)
  have up:pairSum A U+pairSum A B=A.card.choose 2:=(Finset.sum_sdiff bp).trans (totalPairs ap)
  rw [b] at us;rw [e,a] at ue;rw [a] at up;change pairSum A U+pairSum A B=36 at up
  have hs:=histEquations A U;dsimp only at hs
  have par:=eightEvenLines ap (by rw [a];decide)
  have split:=evenPartition (A:=A) bp
  change evenCount A U+evenCount A B=(evenLines A c).card at split;rw [evenBuckets,evenBuckets] at split
  have zero:(evenLines A c).card=0:=by
    rcases par.2 with nil|many
    · rw [nil,Finset.card_empty]
    · omega
  have odd (y) (ym:y∈B):degree A y=1 ∨ degree A y=3:=by
    have notEven:¬Even (degree A y):=fun ev=>Finset.notMem_empty y (Finset.card_eq_zero.mp zero ▸ (show y∈evenLines A c from Finset.mem_filter.mpr ⟨bp ym,ev⟩))
    exact (by decide : ∀n:Fin 4,¬Even n.val → n.val=1 ∨ n.val=3) ⟨_,Nat.lt_succ_of_le (lc y ym)⟩ notEven
  refine ⟨?_,odd⟩
  have eq:depth A B 2=depth A B 3:=by
    ext x;simp only [depth,Finset.mem_filter];constructor <;> rintro ⟨m,h⟩ <;> exact ⟨m,by have :=odd x m;omega⟩
  have z4:frequency A B 4=0:=freqForbidden ap bp (by rw [a,b,e];decide)
  have z5:frequency A B 5=0:=freqForbidden ap bp (by rw [a,b,e];decide)
  rw [eq,dl];omega
end Cached8101.Cross
#print axioms Cached8101.Cross.elevenDegrees
