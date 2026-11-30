import PEqualNP.Research.L_meta_8101.L_meta_8101_P7AbstractWindow
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7EvenCrossings
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 750000
theorem nineEnvelope {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (a : A.card=9) (i : Fin 13) (b : B.card=9+i.val) : nineLower i≤edges A B := by
  let L:=sameColor (!c)
  let h:=frequency A L
  let k:=frequency A B
  have info := histEquations A L
  have selected := histEquations A B
  change h 0+h 1+h 2+h 3+h 4+h 5=L.card ∧ h 1+2*h 2+3*h 3+4*h 4+5*h 5=edges A L ∧ h 2+3*h 3+6*h 4+10*h 5=pairSum A L at info
  change k 0+k 1+k 2+k 3+k 4+k 5=B.card ∧ k 1+2*k 2+3*k 3+4*k 4+5*k 5=edges A B ∧ _ at selected
  have sz : L.card=21 := (by decide : ∀d,(sameColor d).card=21) _
  have e : edges A L=5*A.card := total ap
  have p : pairSum A L=A.card.choose 2 := totalPairs ap
  rw [a] at e p
  change edges A L=45 at e; change pairSum A L=36 at p
  rw [sz,e,p] at info
  have zeros := evenBuckets A L
  change (evenLines A c).card=h 0+h 2+h 4 at zeros
  have nonFour := evenLineGap ap (by rw [a]; decide)
  have sign : h 0+h 2+h 4=0 ∨ 6≤h 0+h 2+h 4 := by
    rcases nonFour with empty|large
    · rw [empty,Finset.card_empty] at zeros; exact .inl zeros.symm
    · exact .inr (zeros ▸ large)
  apply histWindow h k B.card (edges A B) i b info ⟨selected.1,selected.2.1⟩ sign
  intro d
  exact Finset.card_le_card (Finset.filter_subset_filter (fun y => degree A y=d) bp)
def ninePlaneMin (i : Fin 13) : Nat := ![9,12,15,17,19,22,24,27,30,33,35,40,45] i

theorem nineSharpLower {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (a : A.card=9) (i : Fin 13) (b : B.card=9+i.val) : ninePlaneMin i≤edges A B := by
  let R:=sameColor (!c) \ B
  have mass : edges A R+edges A B=5*A.card := (Finset.sum_sdiff bp).trans (total ap)
  have rs : R.card+B.card=21 := (Finset.card_sdiff_add_card_eq_card bp).trans ((by decide : ∀d,(sameColor d).card=21) _)
  have load := (tangents R A).2.2
  have pairsR := pairs R A
  change pairSum R A≤R.card.choose 2 at pairsR
  rw [symmetric R A] at load
  by_cases h : i.val=8
  · have q : R.card=4 := by omega
    rw [q] at pairsR; change pairSum R A≤6 at pairsR
    have ii : i=(8 : Fin 13) := Fin.ext h
    rw [ii]; change 30≤edges A B; omega
  by_cases j : i.val=9
  · have q : R.card=3 := by omega
    rw [q] at pairsR; change pairSum R A≤3 at pairsR
    have ii : i=(9 : Fin 13) := Fin.ext j
    rw [ii]; change 33≤edges A B; omega
  have other : ∀j : Fin 13,j.val≠8 → j.val≠9 → ninePlaneMin j=nineLower j := by decide
  rw [other i h j]; exact nineEnvelope ap bp a i b
end Cached8101.Cross
#print axioms Cached8101.Cross.nineSharpLower

