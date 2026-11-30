import PEqualNP.Research.L_meta_8101.L_meta_8101_P6NineSigns
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6SingleDiagram
namespace Cached8101.NineOneProjection
open SixCore (core coreMem taggedInCore)
open Restricted
open PeerSix (pull pullCard pullMem)
attribute [local irreducible] core near vertices omissions secondary PeerSix.pull
set_option maxHeartbeats 1500000
private def freeIx (z : Fin 4) : A := ⟨z.val+1,by omega⟩
private def lab {K : Candidate} {f : V→OperandId 20} {c} {fr : SmallFrame K f c} (C : NineAxes.Singles K f c fr) (u : V) (i : A) :=
  if i.val=0 then f u else C.z ⟨i.val-1,by have := i.isLt; omega⟩
private theorem labFree {K : Candidate} {f : V→OperandId 20} {c} {fr : SmallFrame K f c} (C : NineAxes.Singles K f c fr) (u) (z : Fin 4) :
    lab C u (freeIx z)=C.z z := by fin_cases z <;> rfl
theorem diagram (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c} (k : (paired f).card=8)
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=8)
    (fr : SmallFrame K f c) : Nonempty (Diagram 2) := by
  classical
  obtain ⟨C⟩ := NineAxes.singles K ho pref k a b fr
  have sz : (core K.A K.B c \ tagged f c).card=1 := by rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),a,taggedCount ho,k]
  obtain ⟨u,un⟩ := Finset.card_eq_one.mp sz
  have um : u∈core K.A K.B c \ tagged f c := un ▸ Finset.mem_singleton_self _
  let label := lab C u
  let bit (v : V) (i : A) := decide (v∈vertices K.A K.B (label i))
  obtain ⟨I⟩ := NineAxes.axes K ho pref k a bit
  have eqU : I.u=u := (NineAxes.uEq I um).symm
  let Q := secondary K f c fr.j
  let O (i : A) := if label i∈Q then omissions K (!c) (label i) else ∅
  let H (m : M) := if h : m.val<9 then near (NineAxes.line I ⟨m.val,h⟩) else O 1
  let adj (m : M) := pull I.p (H m)
  let hold (i : A) := pull I.p (vertices K.A K.B (label i))
  let miss (i : A) := pull I.p (O i)
  have zero : label 0=f u := rfl
  have pnt (p) := taggedInCore ho pref (!c) (I.pt p)
  have mat (p : P) : H (mate p)=near (I.m p) := by
    change (if h : p.val<9 then near (NineAxes.line I ⟨p.val,h⟩) else _) = _
    rw [dif_pos (show p.val<9 by have := p.isLt; omega),NineAxes.lm]
  have hu : H (line 0)=near u := congrArg near eqU
  have hz : H (line 1)=O 1 := rfl
  have inj : Function.Injective label := by
    intro i j e
    dsimp only [label,lab] at e
    split at e <;> split at e
    · exact Fin.ext (by omega)
    · exact (memUnused.mp (C.unused _) u e).elim
    · exact (memUnused.mp (C.unused _) u e.symm).elim
    · have eq := congrArg (fun x : Fin 4 => x.val) (C.injZ e)
      exact Fin.ext (by simp only at eq; omega)
  have cross (m : M) (hm : m.val<8) : (O 1 ∩ H m).card≤1 := by
    let p : P := ⟨m.val,hm⟩
    have me : mate p=m := rfl
    rw [← me,mat]
    change ((if label 1∈Q then omissions K (!c) (label 1) else ∅) ∩ near (I.m p)).card≤1
    split
    · rename_i hit
      exact NineAxes.crossOmissions K ho pref tight fr hit (I.mt p)
    · simp
  refine ⟨⟨adj,hold,miss,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p
    have lim := Plane21.matchedPencilThreeSix K ho pref tight (by omega) fr.unique (by simpa only [Bool.not_not] using I.mt p)
    apply (pullCard I.injP (B:=near (I.m p) ∩ core K.A K.B (!c)) ?_).trans lim
    intro q qm
    exact Finset.mem_inter.mpr ⟨mat p ▸ pullMem.mp qm,pnt q⟩
  · intro m l ne early
    have bound : (H m ∩ H l).card≤1 := by
      by_cases ma : m.val<9
      · by_cases la : l.val<9
        · have dif : (⟨m.val,ma⟩ : Fin 9)≠⟨l.val,la⟩ := fun e => ne (Fin.ext (congrArg (fun x : Fin 9 => x.val) e))
          simpa only [H,dif_pos ma,dif_pos la] using commonSmall _ _ ((NineAxes.inj I ho).ne dif)
        · have hm : m.val<8 := early.resolve_right (by omega)
          simpa only [H,dif_pos ma,dif_neg la,Finset.inter_comm] using cross m hm
      · have hl : l.val<8 := early.resolve_left (by omega)
        have hl' : l.val<9 := by omega
        simpa only [H,dif_neg ma,dif_pos hl'] using cross l hl
    have sub : ((adj m ∩ adj l).image I.p)⊆H m ∩ H l := by
      intro v vm; obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp vm
      exact Finset.mem_inter.mpr ⟨pullMem.mp (Finset.mem_inter.mp qm).1,pullMem.mp (Finset.mem_inter.mp qm).2⟩
    simpa only [Finset.card_image_of_injective _ I.injP] using (Finset.card_le_card sub).trans bound
  · intro i high
    change (pull I.p (O i)).card≤1
    apply (pullCard I.injP (S:=O i) (B:=O i) (fun _ h => pullMem.mp h)).trans
    dsimp only [O]
    split
    · rename_i iq
      let z : Fin 4 := ⟨i.val-1,by have := i.isLt; omega⟩
      have zi : freeIx z=i := Fin.ext (by change i.val-1+1=i.val; omega)
      have eq : label i=C.z z := zi ▸ labFree C u z
      rw [eq] at iq ⊢
      exact C.wide z (fun e => by have t := congrArg Fin.val e; change i.val-1=0 at t; omega) iq
    · simp
  · intro p
    let X := (Finset.univ : Finset A).filter fun i => p∈hold i
    let J := ((positions K.A K.B (I.p p)).erase (f (I.p p))).erase fr.j
    have sub : X.image label⊆J := by
      intro s sm; obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp sm
      have right : label i≠fr.j ∧ label i≠f (I.p p) := by
        dsimp only [label,lab]
        split
        · exact ⟨memUnused.mp (Finset.mem_sdiff.mp fr.dest).1 u,NineAxes.otherOwner um (I.pt p)⟩
        · exact ⟨C.distinct _,(memUnused.mp (C.unused _) _).symm⟩
      exact Finset.mem_erase.mpr ⟨right.1,Finset.mem_erase.mpr ⟨right.2,mem_positions.mpr (pullMem.mp (Finset.mem_filter.mp im).2)⟩⟩
    have cap : J.card≤2 := twoSpares K (mem_positions.mpr (ho _).1) (mem_positions.mpr (fr.big (pnt p))) (memUnused.mp (Finset.mem_sdiff.mp fr.dest).1 _)
    simpa only [Finset.card_image_of_injective _ inj] using (Finset.card_le_card sub).trans cap
  · apply NineAxes.lex I hold
    intro p i
    simp only [bit,decide_eq_true_eq,hold,pullMem]
  · intro p q ne
    have mc := mem_sameColor.mp (Finset.mem_filter.mp (I.mt p)).1
    rcases frameDeletion K ho pref fr (coreMem.mp (pnt p)).1 mc (I.same p ▸ (ho _).1) (pnt q) (I.injP.ne ne.symm) with yes|⟨v,vm,ph,qh,y⟩|⟨s,sq,ph,qh,om⟩
    · exact .inl (pullMem.mpr (mat p ▸ yes))
    · have eq : v=u := Finset.mem_singleton.mp (un ▸ vm)
      subst v
      exact .inr ⟨0,pullMem.mpr (zero ▸ ph),fun h => qh (zero ▸ pullMem.mp h),pullMem.mpr (hu ▸ y)⟩
    · obtain ⟨z,ze⟩ := C.allZ s sq
      have id : label (freeIx z)=s := (labFree C u z).trans ze
      have mem : I.p q∈O (freeIx z) := by simpa only [O,id,if_pos (show s∈Q from sq)] using om
      refine .inr ⟨freeIx z,pullMem.mpr (id ▸ ph),fun h => qh (id ▸ pullMem.mp h),?_⟩
      split
      · rename_i lt
        have eq : freeIx z=1 := Fin.ext (by change z.val+1<2 at lt; change z.val+1=1; omega)
        exact pullMem.mpr (eq ▸ hz ▸ eq ▸ mem)
      · exact pullMem.mpr mem
end Cached8101.NineOneProjection
#print axioms Cached8101.NineOneProjection.diagram
