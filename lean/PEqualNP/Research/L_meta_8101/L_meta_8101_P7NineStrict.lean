import PEqualNP.Research.L_meta_8101.L_meta_8101_P7CleanChains
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core near vertices
set_option maxHeartbeats 650000
attribute [local irreducible] pureSigns unusedSigns
private def NecessaryCost (k p w : Nat) : Prop :=
  (p=2 → (9≤4+(9-k)+w ∨ k≤2+(9-k)+w)) ∧ (p=3 → k≤6+(9-k)+w)
private theorem costNumbers (k p q m x y : Nat) (lo : 6≤k) (hi : k≤9)
    (one : 2≤p) (two : 2≤q) (parts : m+p+q+2=k) (budget : x+y≤3*m)
    (left : NecessaryCost k p x) (right : NecessaryCost k q y) : False := by
  obtain ⟨l2,l3⟩ := left
  obtain ⟨r2,r3⟩ := right
  have casesP : p=2 ∨ p=3 ∨ 4≤p := by omega
  have casesQ : q=2 ∨ q=3 ∨ 4≤q := by omega
  rcases casesP with lp|lp|lp <;> rcases casesQ with rq|rq|rq <;> omega
private theorem necessaryCost (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (cap : PencilCaps K c) (opp : (core K.A K.B (!c)).card=9) :
    NecessaryCost (paired f).card (pureSigns K f c).card (mixCost K f c) := by
  obtain ⟨a,b⟩ := losses K ho pref cap opp
  refine ⟨?_,?_⟩
  · intro two
    rcases cleanTwo K ho pref cap two with c|t
    · exact .inl (by omega)
    · exact .inr (by omega)
  · intro three
    have s := cleanThree K ho pref cap three
    omega

theorem nineStrict (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9) :
    10≤edges (core K.A K.B c) (core K.A K.B (!c)) := by
  classical
  let A := core K.A K.B c
  let B := core K.A K.B (!c)
  have ap : A⊆sameColor c := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : B⊆sameColor (!c) := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have low := (fourBounds ap bp).2.1 a b
  change 10≤edges A B
  by_contra! short
  have e : edges A B=9 := by omega
  have e' : edges B A=9 := (symmetric _ _).trans e
  have positive {d} (sz : (core K.A K.B d).card=9) : 1≤(pureSigns K f d).card := by
    obtain ⟨p,pm⟩ := Finset.card_pos.mp (show 0<(core K.A K.B d).card by omega)
    obtain ⟨s,sm,_⟩ := corePureSign K ho pm
    exact Finset.card_pos.mpr ⟨s,sm⟩
  have pa : 2≤(pureSigns K f c).card := by
    by_contra! h
    have one : (pureSigns K f c).card=1 := by have := positive a; omega
    have no := uniqueNineStrict K ho pref (c:=!c) (by simpa only [Bool.not_not] using one) (by simpa only [Bool.not_not] using a) b
    simp only [Bool.not_not] at no
    change 10≤edges A B at no; omega
  have pb : 2≤(pureSigns K f (!c)).card := by
    by_contra! h
    have one : (pureSigns K f (!c)).card=1 := by have := positive b; omega
    have no := uniqueNineStrict K ho pref one b a
    change 10≤edges B A at no; omega
  have caps {d} (n : (core K.A K.B d).card=9) (n' : (core K.A K.B (!d)).card=9)
      (eq : edges (core K.A K.B d) (core K.A K.B (!d))=9) : PencilCaps K d := by
    have ad : core K.A K.B d⊆sameColor d := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
    have bd : core K.A K.B (!d)⊆sameColor (!d) := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
    obtain ⟨ins,outs⟩ := equalityDegrees ad bd n n' eq
    refine ⟨n,ins,fun y yc => ?_⟩
    by_cases ym : y∈core K.A K.B (!d)
    · exact (ins y ym).le.trans (by decide)
    · exact (outs y (Finset.mem_sdiff.mpr ⟨mem_sameColor.mpr yc,ym⟩)).le
  have left := caps a b e
  have aa : (core K.A K.B (!(!c))).card=9 := by simpa only [Bool.not_not] using a
  have right := caps b aa (by simpa only [Bool.not_not] using e')
  have k9 := (taggedCount ho c).symm.trans_le (Finset.card_le_card (taggedInCore ho pref c))
  have parts := Finset.card_sdiff_add_card_eq_card (pureSubsetFree (K:=K) (f:=f) (c:=c))
  change (mixed K f c).card+(pureSigns K f c).card=(freeFor K f c).card at parts
  have split := freePartition K f c
  have holes : (unusedSigns f).card+2=(paired f).card := by unfold unusedSigns; exact sharedUnusedCount ho
  exact costNumbers _ _ _ _ _ _ (allAtLeastSix K ho pref) (k9.trans_eq a) pa pb (by omega)
    (globalTrade K left right) (necessaryCost K ho pref left b) (necessaryCost K ho pref right aa)
end Cached8101.Cross
#print axioms Cached8101.Cross.nineStrict
