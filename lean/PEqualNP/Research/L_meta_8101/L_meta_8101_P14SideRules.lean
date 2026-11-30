import PEqualNP.Research.L_meta_8101.L_meta_8101_P14View
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14MixedCaps
namespace Cached8101.Cross.Hall
open SixCore (core coreMem taggedInCore)
open BlockBudget
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1500000

structure SideRules (E:Rel) (U Y Z O:Finset I):Prop where
  anchor:∀y∈O,let W:=Visible E (insert y Y); W.card≤3 ∧ Test E W (Finset.univ\Y) (W\U) 7
  inactive:∀L:Finset I,Z⊆L → let W:=Visible E Y;let T:=(Finset.univ\U)\L;
    Test E W (Finset.univ\Y) (W∩T) T.card

theorem sideRules {K f S c D} (C:State K f S c 7 10 10 2 2 1 D) (w:0<D.w)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) {E}
    (Vw:View (core K.A K.B c) (core K.A K.B (!c)) E) {i} (one:mixed K f c={i})
    (other:(pre Vw.l (tagged f (!c)∩vertices K.A K.B i)).Nonempty):
    SideRules E (pre Vw.p (fringe K f c)) (pre Vw.l (fringe K f (!c)))
      (pre Vw.p (tagged f c∩vertices K.A K.B i)) (pre Vw.l (tagged f (!c)∩vertices K.A K.B i)):=by
  classical
  let A:=core K.A K.B c;let B:=core K.A K.B (!c)
  let X:=fringe K f c;let F:=fringe K f (!c)
  let T:=pre Vw.p (tagged f c);let M:=pre Vw.l (tagged f (!c))
  let U:=pre Vw.p X;let Y:=pre Vw.l F
  have Ucomp:Finset.univ\U=T:=by ext p;simp [U,X,fringe,T,valIn Vw.points p]
  have Ycomp:Finset.univ\Y=M:=by ext p;simp [Y,F,fringe,M,valIn Vw.lines p]
  have k:T.card=7:=(cardPre Vw.pi Vw.points (taggedInCore C.owns C.prefers c)).trans ((taggedCount C.owns c).trans C.shared)
  have fb:F⊆B:=Finset.sdiff_subset
  obtain ⟨R⟩:=getProfile K C.owns C.prefers c
  have facts (y:I) (ym:y∈pre Vw.l (tagged f (!c)∩vertices K.A K.B i)):color (Vw.l y)=(!c) ∧ Vw.l y∈vertices K.A K.B i:=by
    obtain ⟨tag,hit⟩:=Finset.mem_inter.mp (inPre.mp ym)
    exact ⟨mem_sameColor.mp (Finset.mem_filter.mp tag).1,hit⟩
  constructor
  · intro y ym
    obtain ⟨col,hit⟩:=facts y ym
    let H:Finset V:={Vw.l y}
    have hhit:∀p∈tagged f c,∀s∈mixed K f c,p∈vertices K.A K.B s → ∃z∈H,z∈vertices K.A K.B s:=by
      intro p pt s sm _;obtain rfl:=Finset.mem_singleton.mp (one ▸ sm)
      exact ⟨_,Finset.mem_singleton_self _,hit⟩
    obtain ⟨G⟩:=anchorRoute K C.owns C.prefers R (fun _=>H) (fun _ _=>Finset.singleton_subset_iff.mpr (mem_sameColor.mpr col)) hhit
    let W:=Visible E (insert y Y)
    have vis:W=pre Vw.p (clearOf A (H∪F)):=by
      have h:=Vw.visible (Finset.insert_subset (valIn Vw.lines y) fb)
      rw [Vw.preInsert] at h
      simpa only [W,Y,H,Finset.singleton_union] using h
    have qclear (q) (qm:q∈W):Vw.p q∈clearOf A (H∪F):=inPre.mp (vis ▸ qm)
    have a:=anchorCount C.owns C.prefers G C.pure C.shared C.leftSize C.rightSize e
      (fringeClearSize C.owns C.prefers C.shared C.leftSize (C.allocation ▸ w) H)
    have card:W.card=(clearOf A (H∪F)).card:=vis ▸ cardPre Vw.pi Vw.points Finset.sdiff_subset
    have test:=actualTest C.owns C.prefers Vw C.pure G (T:=T) (W:=W) (Finset.Subset.refl _) (fun q qm _ _=>qclear q qm)
    change W.card≤3 ∧ Test E W (Finset.univ\Y) (W\U) 7
    have eq:W∩T=W\U:=by rw [←Ucomp]; ext z;simp
    rw [eq,k] at test
    exact ⟨card.le.trans a,Ycomp ▸ test⟩
  · intro L zl
    obtain ⟨y,ym⟩:=other
    obtain ⟨col,hit⟩:=facts y ym
    let H (p:V):Finset V:=if p∈vertices K.A K.B i then {Vw.l y} else ∅
    have op (p) (_:p∈tagged f c):H p⊆sameColor (!c):=by unfold H;split <;> simp [mem_sameColor.mpr col]
    have hh (p) (_:p∈tagged f c) (s) (sm:s∈mixed K f c) (ps:p∈vertices K.A K.B s):∃z∈H p,z∈vertices K.A K.B s:=by
      obtain rfl:=Finset.mem_singleton.mp (one ▸ sm)
      exact ⟨_,by simp [H,ps],hit⟩
    obtain ⟨G⟩:=anchorRoute K C.owns C.prefers R H op hh
    have test:=actualTest C.owns C.prefers Vw C.pure G (T:=T\L) (W:=Visible E Y) Finset.sdiff_subset (by
      intro q qm p pm;obtain ⟨pt,pl⟩:=Finset.mem_sdiff.mp pm
      have no:Vw.p p∉vertices K.A K.B i:=fun pi=>pl (zl (inPre.mpr (Finset.mem_inter.mpr ⟨inPre.mp pt,pi⟩)))
      simp only [H,no,ite_false,Finset.empty_union]
      exact inPre.mp ((Vw.visible fb) ▸ qm))
    change Test E (Visible E Y) (Finset.univ\Y) ((Visible E Y)∩((Finset.univ\U)\L)) (((Finset.univ\U)\L).card)
    rwa [Ycomp,Ucomp]
end Cached8101.Cross.Hall
#print axioms Cached8101.Cross.Hall.sideRules
