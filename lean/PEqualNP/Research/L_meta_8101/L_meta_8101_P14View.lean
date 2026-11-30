import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Hall
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14AnchoredShore
namespace Cached8101.Cross.Hall
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1400000
structure View (A B:Finset V) (E:Rel) where
  p:I→V
  l:I→V
  pi:Function.Injective p
  li:Function.Injective l
  points:Finset.univ.image p=A
  lines:Finset.univ.image l=B
  edges:∀i j,p i∈near (l j) ↔ E i j=true

def pre (v:I→V) (D:Finset V):Finset I:=Finset.univ.filter fun i=>v i∈D
@[simp] theorem inPre {v D i}:i∈pre v D ↔v i∈D:=by simp [pre]
theorem imagePre {v:I→V} {A D:Finset V} (onto:Finset.univ.image v=A) (sub:D⊆A):(pre v D).image v=D:=by
  ext x;constructor
  · intro xm;obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp xm;exact inPre.mp im
  · intro xm;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (onto ▸ sub xm)
    exact Finset.mem_image_of_mem _ (inPre.mpr xm)
theorem cardPre {v:I→V} {A D:Finset V} (inj:Function.Injective v) (onto:Finset.univ.image v=A) (sub:D⊆A):(pre v D).card=D.card:=
  (Finset.card_image_of_injective _ inj).symm.trans (congrArg Finset.card (imagePre onto sub))
theorem valIn {v:I→V} {A:Finset V} (onto:Finset.univ.image v=A) (i:I):v i∈A:=
  onto ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
theorem preComplement {v:I→V} {A:Finset V} (onto:Finset.univ.image v=A) (D:Finset V):pre v (A\D)=Finset.univ\pre v D:=by
  ext i;simp [valIn onto i]
namespace View
variable {A B E} (Vw:View A B E)
def flip:View B A (fun i j=>E j i):=⟨Vw.l,Vw.p,Vw.li,Vw.pi,Vw.lines,Vw.points,fun i j=>
  (show Vw.l i∈near (Vw.p j) ↔ Vw.p j∈near (Vw.l i) from ⟨fun h=>near_mem.mpr (near_mem.mp h).symm,fun h=>near_mem.mpr (near_mem.mp h).symm⟩).trans (Vw.edges j i)⟩
theorem visible {Y:Finset V} (yb:Y⊆B):Visible E (pre Vw.l Y)=pre Vw.p (clearOf A Y):=by
  ext q;simp only [Visible,Finset.mem_filter,Finset.mem_univ,true_and,inPre,clearOf,Finset.mem_sdiff,
    valIn Vw.points q,Finset.mem_biUnion]
  constructor
  · intro no ⟨y,ym,hit⟩
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (Vw.lines ▸ yb ym)
    exact Bool.noConfusion ((no j ym).symm.trans ((Vw.edges q j).mp hit))
  · intro no j jm;apply Bool.eq_false_iff.mpr
    intro ed;exact no ⟨Vw.l j,jm,(Vw.edges q j).mpr ed⟩
theorem preInsert {Y j}:pre Vw.l (insert (Vw.l j) Y)=insert j (pre Vw.l Y):=by
  ext y;simp [Vw.li.eq_iff]
end View

theorem actualTest {K:Candidate} {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    {E} (Vw:View (core K.A K.B c) (core K.A K.B (!c)) E)
    (two:(pureSigns K f c).card=2) {R:ProfileRoute K f c} {H:V→Finset V}
    (G:Anchored K f c R H) {T W:Finset I} (tag:T⊆pre Vw.p (tagged f c))
    (clean:∀q∈W,∀p∈T,Vw.p q∈clearOf (core K.A K.B c) (H (Vw.p p)∪fringe K f (!c))):
    Test E W (pre Vw.l (tagged f (!c))) (W∩T) T.card:=by
  classical
  obtain ⟨lab,pure,holds,route⟩:=G
  obtain ⟨s,t,ne,eq⟩:=Finset.card_eq_two.mp two
  let colors:=fun i=>decide (lab (Vw.p i)=s)
  have inPair (i):lab (Vw.p i)=s ∨ lab (Vw.p i)=t:=by
    have m:=pure (Vw.p i) (valIn Vw.points i)
    rw [eq] at m;simpa only [Finset.mem_insert,Finset.mem_singleton] using m
  have same {i j} (h:colors i=colors j):lab (Vw.p i)=lab (Vw.p j):=by
    rcases inPair i with a|a <;> rcases inPair j with b|b
    · exact a.trans b.symm
    · simp [colors,a,b,Ne.symm ne] at h
    · simp [colors,a,b,Ne.symm ne] at h
    · exact a.trans b.symm
  have ex (p:I):∃m:I,p∈T → Vw.l m=R.toPacking.mate (Vw.p p):=by
    by_cases pt:p∈T
    · have bt:=taggedInCore ho pref (!c) (R.toPacking.mates (Vw.p p) (inPre.mp (tag pt)))
      obtain ⟨i,_,im⟩:=Finset.mem_image.mp (Vw.lines.ge bt);exact ⟨i,fun _=>im⟩
    · exact ⟨0,fun h=>(pt h).elim⟩
  choose m hm using ex
  apply necessary colors m
  · intro p pt;apply inPre.mpr;rw [hm p pt];exact R.toPacking.mates _ (inPre.mp (tag pt))
  · intro p pt q qt h
    apply Vw.pi;apply R.toPacking.unique (inPre.mp (tag pt)) (inPre.mp (tag qt))
    exact (hm p pt).symm.trans ((congrArg Vw.l h).trans (hm q qt))
  · intro q qw p pt col np
    apply (Vw.edges q (m p)).mp;rw [hm p pt]
    apply route (Vw.p p) (inPre.mp (tag pt)) (Vw.p q) (clean q qw p pt)
    · exact (same col) ▸ holds (Vw.p q) (valIn Vw.points q)
    · exact fun h=>np (Vw.pi h)
end Cached8101.Cross.Hall
#print axioms Cached8101.Cross.Hall.actualTest
