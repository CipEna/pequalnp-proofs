import PEqualNP.Research.L_meta_8101.L_meta_8101_P9PaletteBudget
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 900000
theorem admissibleThirteenTags {A B T : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (a : A.card=10) (b : B.card=9) (e : edges A B=13) (tb : T⊆B) (six : 6≤T.card) :
    ∃g d : Nat, (∀y,color y=(!c) → degree A y≤g) ∧ (∀y∈B,degree A y≤d) ∧ ∃m∈T,1+degree A m+g+d<10 := by
  classical
  let R:=sameColor (!c) \ B
  have re : edges A R+edges A B=5*A.card := (Finset.sum_sdiff bp).trans (total ap)
  have rp : pairSum A R+pairSum A B=A.card.choose 2 := (Finset.sum_sdiff bp).trans (totalPairs ap)
  have rs : R.card+B.card=21 := (Finset.card_sdiff_add_card_eq_card bp).trans ((by decide : ∀d,(sameColor d).card=21) _)
  have h:=histEquations A B; have v:=histEquations A R
  dsimp only at h v
  have h4:=freqForbidden (i:=4) ap bp (by rw [a,b,e]; decide)
  have h5:=freqForbidden (i:=5) ap bp (by rw [a,b,e]; decide)
  have r0 : frequency A R 0=0:=exteriorForbidden ap bp (by rw [a,b,e]; decide)
  have r1 : frequency A R 1=0:=exteriorForbidden ap bp (by rw [a,b,e]; decide)
  rw [a] at rp; change _+_=45 at rp
  have pos {D : Finset V} {y} (ym : y∈D) : 0<frequency A D (degree A y) :=
    Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨ym,rfl⟩⟩
  have ins (y) (ys : y∈B) : degree A y≤3 := by
    have z:=selectedDegree ap bp ys; rw [a,b,e] at z
    exact (by decide : ∀i : Fin 6,admissibleDegree 10 9 13 i.val=true → i.val≤3)
       ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ z
  have two (no : frequency A B 3=0) (y) (ym : y∈B) : degree A y≤2 := by
    have upper:=ins y ym
    have nz:=pos ym
    by_contra! fail
    rw [show degree A y=3 by omega,no] at nz; omega
  have four (no : frequency A R 5=0) (y) (col : color y=(!c)) : degree A y≤4 := by
    by_cases ym : y∈B
    · exact (ins y ym).trans (by decide)
    · have nz:=pos (show y∈R from Finset.mem_sdiff.mpr ⟨mem_sameColor.mpr col,ym⟩)
      have up:=maxDegree A y; by_contra! large; rw [show degree A y=5 by omega,no] at nz; omega
  have low (few : frequency A B 2+frequency A B 3≤5) : ∃m∈T,degree A m≤1 := by
    by_contra! many
    have sub : T⊆(B.filter (fun y => degree A y=2))∪B.filter (fun y => degree A y=3) := by
      intro m mt
      have mb:=tb mt; have u:=ins m mb; have n:=many m mt
      rcases (show degree A m=2 ∨ degree A m=3 by omega) with z|z
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mb,z⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mb,z⟩)
    have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    change T.card≤frequency A B 2+frequency A B 3 at le; omega
  by_cases no : frequency A B 3=0
  · by_cases max5 : frequency A R 5=0
    · have lo : ∃m∈T,degree A m≤2 := by
        by_contra! hi
        have s:=Finset.sum_le_sum (s:=T) (fun y ym => (show 3≤degree A y from hi y ym))
        rw [Finset.sum_const,smul_eq_mul] at s
        have le : edges A T≤edges A B:=edgesMono (Finset.Subset.refl _) tb
        change _≤edges A T at s; omega
      obtain ⟨m,mt,md⟩:=lo
      exact ⟨4,2,four max5,two no,m,mt,by omega⟩
    · obtain ⟨m,mt,md⟩:=low (by omega)
      exact ⟨5,2,fun y _ => maxDegree _ y,two no,m,mt,by omega⟩
  · have max5 : frequency A R 5=0:=by omega
    obtain ⟨m,mt,md⟩:=low (by omega)
    exact ⟨4,3,four max5,ins,m,mt,by omega⟩

theorem thirteenOtherUnique (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=13) (one : (pureSigns K f (!c)).card=1) :
    (liveLabels K f c).card+5≤(paired f).card := by
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  have ap : A⊆sameColor c:=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : B⊆sameColor (!c):=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have six : 6≤(tagged f c).card:=by rw [taggedCount ho]; exact allAtLeastSix K ho pref
  obtain ⟨g,d,cap,inside,m,mt,short⟩:=admissibleThirteenTags bp (by simpa only [Bool.not_not] using ap)
    b a ((symmetric B A).trans e) (taggedInCore ho pref c) six
  obtain ⟨p,pc,pm,_⟩:=tagPartner ho mt
  have pt : p∈tagged f (!c):=Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,pm ▸ (Finset.mem_filter.mp mt).2⟩
  obtain ⟨fr⟩:=NineAxes.frameOfPure K ho one
  have cut:=twoExteriorSpares K ho pref fr pt (mem_sameColor.mp (Finset.mem_filter.mp mt).1) pm.symm
    (by simpa only [Bool.not_not] using cap) inside (by simpa only [b] using short)
  have parts:=freePartition K f c
  have holes : (unusedSigns f).card+2=(paired f).card := by unfold unusedSigns; exact sharedUnusedCount ho
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.thirteenOtherUnique
